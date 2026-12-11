"""Check same-head recovery retains failed attempts without permanently blocking the gate."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import tempfile
import unittest

from difftest.harness.run import gate_record, report
from difftest.harness.worker import ROOT


class LostAttemptGateTests(unittest.TestCase):
    """Distinguish recovered unknown timings from unresolved losses and measured misses."""

    def setUp(self):
        """Provide all required successful actions at one clean head."""
        self.evidence = [{"item": key, "attempt": 1, "result": {
            "status": "pass", "head_sha": "h", "clean_worktree": True,
            "action_wall_seconds": 1, "action_deadline_seconds": 300,
            "non_contract_exception_check": {"passed": True}}}
            for key in ("lean-0", "spark-0", "control-0", "smoke-lean", "smoke-spark", "tests")]

    def add_lost_attempt(self, key):
        """Insert a head-bearing lost attempt immediately before its successful retry."""
        index = next(i for i, item in enumerate(self.evidence) if item["item"] == key)
        lost = copy.deepcopy(self.evidence[index])
        lost["result"].update(status="operation_lost", action_wall_seconds=None)
        self.evidence[index]["attempt"] = 2
        self.evidence.insert(index, lost)
        return lost

    def gate(self):
        """Compute the gate for the fixture's complete one-shard population."""
        return gate_record([{"input_index": 0}], self.evidence, {"control_caught": True, "case_errors": []})

    def test_same_head_lost_batch_smoke_and_tests_can_recover(self):
        """A passing same-head retry recovers each item kind while retaining its unknown failed attempt."""
        for key in ("lean-0", "smoke-lean", "tests"):
            with self.subTest(key=key):
                lost = self.add_lost_attempt(key)
                gate = self.gate()
                self.assertTrue(gate["passed"], gate["failures"])
                self.assertEqual(len(gate["attempt_deadlines"]), len(self.evidence))
                unknown = gate["unknown_attempt_deadlines"][-1]
                self.assertTrue(unknown["current_head"])
                self.assertTrue(unknown["recovered_operation_lost"])
                self.assertIsNone(unknown["wall_seconds"])
                self.assertEqual(lost["result"]["status"], "operation_lost")

    def test_latest_lost_batch_or_smoke_still_fails(self):
        """Unknown timings are not excused before the corresponding item actually passes."""
        for key in ("lean-0", "smoke-lean"):
            with self.subTest(key=key):
                item = next(item for item in self.evidence if item["item"] == key)
                item["result"].update(status="operation_lost", action_wall_seconds=None)
                gate = self.gate()
                self.assertFalse(gate["passed"])
                self.assertIn("missing attempt deadline measurement: " + key, gate["failures"])

    def test_other_unknown_failures_and_measured_misses_still_fail(self):
        """A later pass cannot conceal a different missing measurement or an observed timeout."""
        lost = self.add_lost_attempt("lean-0")
        lost["result"]["status"] = "action_error"
        self.assertIn("missing attempt deadline measurement: lean-0", self.gate()["failures"])
        lost["result"].update(status="operation_lost", action_wall_seconds=301, reapi_status_code=4)
        gate = self.gate()
        self.assertFalse(gate["passed"])
        self.assertEqual(len(gate["current_deadline_misses"]), 1)

    def test_retry_at_another_head_does_not_excuse_a_current_loss(self):
        """A mismatched-head smoke cannot satisfy either recovery or the required smoke check."""
        self.add_lost_attempt("smoke-lean")
        self.evidence[4]["result"]["head_sha"] = "other"
        gate = self.gate()
        self.assertFalse(gate["passed"])
        self.assertIn("missing attempt deadline measurement: smoke-lean", gate["failures"])

    def test_replay_preserves_and_explains_recovered_unknown_timing(self):
        """The report passes after recovery without erasing the lost status or inventing its wall time."""
        data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        index = next(i for i, item in enumerate(data["evidence"]) if item["item"] == "lean-0"
                     and item["result"]["head_sha"] == data["gate"]["head_sha"])
        lost = copy.deepcopy(data["evidence"][index])
        lost["result"].update(status="operation_lost", action_wall_seconds=None)
        data["evidence"].insert(index, lost)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data, sort_keys=True))
            self.assertEqual(report(Namespace(results=source, output=output)), 0)
            replayed = json.loads(source.read_text())
            unknown = replayed["gate"]["unknown_attempt_deadlines"][-1]
            self.assertTrue(unknown["recovered_operation_lost"])
            self.assertIsNone(unknown["wall_seconds"])
            self.assertEqual(replayed["evidence"][index]["result"]["status"], "operation_lost")
            self.assertIn("Lost operations retried successfully at this head", (output / "results.md").read_text())


if __name__ == "__main__":
    unittest.main()
