"""Check declared total predicates against collected batch decisions for every arm."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from difftest.harness.run import gate_record, report
from difftest.harness.worker import ROOT, execute


class TotalityGateTests(unittest.TestCase):
    """Use passing pilot evidence to isolate the total-precondition gate requirement."""

    def setUp(self):
        """Load the committed passing pilot and its complete action evidence."""
        self.data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())

    def latest(self, key):
        """Find the most recent recorded action for a named shard."""
        return [item for item in self.data["evidence"] if item["item"] == key][-1]

    def gate(self):
        """Recompute the gate from the fixture's cases, attempts and comparison summary."""
        return gate_record(self.data["cases"], self.data["evidence"], self.data)

    def test_each_declared_arm_fails_on_a_batch_pre_rejection(self):
        """Lean, SPARK and control declarations each forbid an observed rejecting verdict."""
        for arm in ("lean", "spark", "control"):
            with self.subTest(arm=arm):
                result = self.latest(arm + "-0")["result"]
                result["total_precondition_arms"] = [arm]
                record = next(v for v in result["verdicts"] if v.get("pre") is True)
                record.update(pre=False, post=None)
                gate = self.gate()
                self.assertFalse(gate["passed"])
                self.assertIn("declared total precondition rejected batch cases in " + arm + "-0: " + record["id"],
                              gate["failures"])
                record.update(pre=True, post=True)
                del result["total_precondition_arms"]

    def test_other_arms_can_reject_and_bounds_are_not_rejections(self):
        """A Lean declaration permits SPARK rejection and all arms' machine-bound exclusions."""
        result = self.latest("spark-0")["result"]
        result["total_precondition_arms"] = ["lean"]
        next(v for v in result["verdicts"] if v.get("pre") is True).update(pre=False, post=None)
        self.assertTrue(self.gate()["passed"])
        result["total_precondition_arms"] = ["lean", "control"]
        self.assertTrue(self.gate()["passed"])

    def test_partial_retry_keeps_a_completed_rejection_visible(self):
        """A latest partial result cannot conceal a retained rejecting case in the same arm."""
        attempt = self.latest("control-0")
        result = attempt["result"]
        result["total_precondition_arms"] = ["control"]
        rejected, retained = [v for v in result["verdicts"] if v.get("pre") is True][:2]
        rejected.update(pre=False, post=None)
        retry = copy.deepcopy(attempt)
        retry.update(full_population=False, attempt=attempt["attempt"] + 1)
        retry["result"]["verdicts"] = [copy.deepcopy(retained)]
        self.data["evidence"].append(retry)
        self.assertFalse(self.gate()["passed"])
        self.assertTrue(any(rejected["id"] in failure for failure in self.gate()["failures"]))

    def test_control_declaration_is_enforced_after_worker_collection(self):
        """The driver's control batch path carries totality evidence that the gate enforces."""
        case = {"id": "control-reject", "input_index": 0}
        module = SimpleNamespace(TOTAL_PRECONDITION_ARMS={"control"}, generate=lambda seed: [case])
        with patch("difftest.harness.worker.adapter", return_value=module), \
             patch("difftest.harness.worker.spark", return_value={"verdicts": [
                 {"id": case["id"], "pre": False, "post": None}]}) as judge:
            result = execute("fixture", "control", 0, 239)
        self.assertEqual(result["total_precondition_arms"], ["control"])
        self.assertEqual(judge.call_args.args, ("fixture", [case], True, False))
        self.latest("control-0")["result"].update(result)
        self.assertFalse(self.gate()["passed"])
        self.assertTrue(any(case["id"] in failure for failure in self.gate()["failures"]))

    def test_report_fails_for_a_declared_total_spark_pre_rejection(self):
        """Portable replay fails the gate while preserving the rejected verdict and its reason."""
        result = self.latest("spark-0")["result"]
        result["total_precondition_arms"] = ["spark"]
        record = next(v for v in result["verdicts"] if v.get("pre") is True)
        record.update(pre=False, post=None)
        next(v for v in self.data["verdicts"]["spark"] if v["id"] == record["id"]).update(pre=False, post=None)
        self.data.pop("baseline")
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(self.data, sort_keys=True))
            self.assertEqual(report(Namespace(results=source, output=output)), 1)
            replayed = json.loads(source.read_text())
            self.assertFalse(replayed["gate"]["passed"])
            self.assertTrue(any("declared total precondition" in failure for failure in replayed["gate"]["failures"]))
            self.assertIn("declared total precondition", (output / "results.md").read_text())
            self.assertIn(record, replayed["verdicts"]["spark"])


if __name__ == "__main__":
    unittest.main()
