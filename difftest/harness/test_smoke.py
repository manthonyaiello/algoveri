"""Check per-arm total-precondition declarations preserve the other smoke controls."""

import copy
from argparse import Namespace
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from difftest.harness.run import report
from difftest.harness.worker import ROOT, adapter, execute


class SmokeTests(unittest.TestCase):
    """Exercise worker smoke validation with independently supplied judge decisions."""

    def setUp(self):
        """Supply the pilot fixtures and a judge that rejects both contract controls."""
        pilot = adapter("binary_search")
        self.module = SimpleNamespace(smoke_cases=pilot.smoke_cases, generate=pilot.generate)
        self.records = {
            "smoke-accept": {"pre": True, "post": True},
            "smoke-post": {"pre": True, "post": False},
            "smoke-pre": {"pre": False, "post": None},
            "smoke-malformed": {"pre": None, "post": None, "error": "decode_error"},
            "smoke-after-malformed": {"pre": True, "post": True},
            "smoke-ambient": {"pre": True, "post": True},
        }
        self.boundary = {"passed": True, "handler": "fixture"}

    def judge(self, problem, cases, *args):
        """Return fixture decisions only for the cases the worker actually submitted."""
        return {"verdicts": [{"id": case["id"], **copy.deepcopy(self.records[case["id"]])}
                             for case in cases],
                "non_contract_exception_check": self.boundary}

    def smoke(self, arm):
        """Run smoke selection and validation while substituting only the language judges."""
        with patch("difftest.harness.worker.adapter", return_value=self.module), \
             patch("difftest.harness.worker.lean", side_effect=self.judge), \
             patch("difftest.harness.worker.spark", side_effect=self.judge):
            return execute("fixture", arm, 0, 239, smoke=True)

    def test_default_and_empty_declarations_keep_pre_rejection(self):
        """Undeclared and empty-set adapters require the same six smoke decisions."""
        for declared in (False, True):
            if declared:
                self.module.TOTAL_PRECONDITION_ARMS = set()
            for arm in ("lean", "spark", "control"):
                with self.subTest(declared=declared, arm=arm):
                    result = self.smoke(arm)
                    self.assertEqual(result["status"], "pass")
                    self.assertEqual(len(result["verdicts"]), 6)
                    self.assertIn({"id": "smoke-pre", "pre": False, "post": None}, result["verdicts"])
                    self.assertNotIn("total_precondition_arms", result)
                    self.assertNotIn("precondition_rejection_skipped", result)

    def test_default_rejects_an_accepted_pre_control(self):
        """An adapter without a declaration cannot silently skip the rejecting input."""
        self.records["smoke-pre"] = {"pre": True, "post": True}
        for arm in ("lean", "spark", "control"):
            with self.subTest(arm=arm), self.assertRaisesRegex(RuntimeError, "contract controls"):
                self.smoke(arm)

    def test_declaration_is_per_arm(self):
        """A total Lean predicate leaves SPARK and control precondition checks intact."""
        self.module.TOTAL_PRECONDITION_ARMS = {"lean"}
        for arm in ("lean", "spark", "control"):
            with self.subTest(arm=arm):
                result = self.smoke(arm)
                self.assertEqual(result["total_precondition_arms"], ["lean"])
                self.assertEqual(result.get("precondition_rejection_skipped", False), arm == "lean")
                self.assertEqual("smoke-pre" in {v["id"] for v in result["verdicts"]}, arm != "lean")
        self.records["smoke-pre"] = {"pre": True, "post": True}
        self.assertEqual(self.smoke("lean")["status"], "pass")
        for arm in ("spark", "control"):
            with self.subTest(arm=arm), self.assertRaisesRegex(RuntimeError, "contract controls"):
                self.smoke(arm)

    def test_all_total_arms_can_omit_pre_fixture(self):
        """A fully total adapter needs only the five remaining production smoke cases."""
        self.module.TOTAL_PRECONDITION_ARMS = frozenset({"lean", "spark", "control"})
        cases = [c for c in self.module.smoke_cases() if c["id"] != "smoke-pre"]
        self.module.smoke_cases = lambda: cases
        for arm in ("lean", "spark", "control"):
            with self.subTest(arm=arm):
                result = self.smoke(arm)
                self.assertTrue(result["precondition_rejection_skipped"])
                self.assertEqual(result["total_precondition_arms"], ["control", "lean", "spark"])
                self.assertEqual(len(result["verdicts"]), 5)
        self.module.TOTAL_PRECONDITION_ARMS = {"lean"}
        with self.assertRaisesRegex(RuntimeError, "contract controls"):
            self.smoke("spark")

    def test_other_smoke_controls_stay_mandatory(self):
        """Every remaining decision is checked for total and default predicates on each arm."""
        original = copy.deepcopy(self.records)
        for total in (False, True):
            self.module.TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"} if total else set()
            for arm in ("lean", "spark", "control"):
                for name in ("smoke-accept", "smoke-post", "smoke-malformed",
                             "smoke-after-malformed", "smoke-ambient"):
                    with self.subTest(total=total, arm=arm, name=name):
                        self.records = copy.deepcopy(original)
                        self.records[name] = {"pre": True, "post": not original[name]["post"]}
                        with self.assertRaisesRegex(RuntimeError, "contract controls"):
                            self.smoke(arm)
                        self.records = copy.deepcopy(original)
                        cases = [c for c in adapter("binary_search").smoke_cases() if c["id"] != name]
                        self.module.smoke_cases = lambda: cases
                        with self.assertRaisesRegex(RuntimeError, "contract controls"):
                            self.smoke(arm)
                        self.module.smoke_cases = adapter("binary_search").smoke_cases

    def test_exception_checks_stay_mandatory(self):
        """Declaring totality cannot bypass either environment's executed exception check."""
        for total in (False, True):
            self.module.TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"} if total else set()
            for arm in ("lean", "spark", "control"):
                for boundary in (None, {"passed": False}):
                    self.boundary = boundary
                    with self.subTest(total=total, arm=arm, boundary=boundary), \
                         self.assertRaisesRegex(RuntimeError, "exception check"):
                        self.smoke(arm)

    def test_invalid_declarations_fail_before_execution(self):
        """Misspelled arms and non-set declarations fail closed before invoking a judge."""
        for declaration in ({"Lean"}, {"unknown"}, {True}, "lean", ["lean"], {"lean": True}, None):
            self.module.TOTAL_PRECONDITION_ARMS = declaration
            with self.subTest(declaration=declaration), \
                 patch("difftest.harness.worker.adapter", return_value=self.module), \
                 patch("difftest.harness.worker.lean") as judge:
                with self.assertRaisesRegex(ValueError, "TOTAL_PRECONDITION_ARMS"):
                    execute("fixture", "lean", 0, 239, smoke=True)
                judge.assert_not_called()

    def test_batch_retains_population_and_declares_totality(self):
        """Totality affects only smoke selection, with declarations retained in batch evidence."""
        self.module.TOTAL_PRECONDITION_ARMS = {"lean"}
        cases = list(self.module.generate(157))
        with patch("difftest.harness.worker.adapter", return_value=self.module), \
             patch("difftest.harness.worker.lean", return_value={"verdicts": []}) as judge:
            result = execute("fixture", "lean", 0, 157)
        self.assertEqual(judge.call_args.args[1], [c for c in cases if c["input_index"] < 16])
        self.assertEqual(result["total_precondition_arms"], ["lean"])
        self.assertNotIn("precondition_rejection_skipped", result)

    def test_report_retains_declaration_and_skip(self):
        """Portable replay retains the declaration in action evidence and both smoke summaries."""
        self.module.TOTAL_PRECONDITION_ARMS = {"lean"}
        smoke = self.smoke("lean")
        data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        for item in data["evidence"]:
            if item["item"] == "smoke-lean":
                item["result"].update(smoke)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data))
            self.assertEqual(report(Namespace(results=source, output=output)), 0)
            replayed = json.loads(source.read_text())
            summary = next(s for s in replayed["gate"]["smokes"] if s["item"] == "smoke-lean")
            self.assertEqual(summary["total_precondition_arms"], ["lean"])
            self.assertTrue(summary["precondition_rejection_skipped"])
            self.assertEqual(summary["pre_rejected"], 0)
            self.assertIn("Precondition-rejection smoke skipped for this arm", (output / "results.md").read_text())
            evidence = next(e for e in replayed["evidence"] if e["item"] == "smoke-lean")
            self.assertTrue(evidence["result"]["precondition_rejection_skipped"])

    def test_undeclared_pilot_reports_replay_byte_identically(self):
        """Existing pilot JSON and Markdown retain their exact serialized format on replay."""
        for problem in ("binary_search", "bst_insert"):
            with self.subTest(problem=problem), tempfile.TemporaryDirectory() as directory:
                source = ROOT / "difftest/results" / problem
                output = Path(directory)
                self.assertEqual(report(Namespace(results=source / "results.json", output=output)), 0)
                for name in ("results.json", "results.md"):
                    self.assertEqual((source / name).read_bytes(), (output / name).read_bytes())

    def test_report_distinguishes_adapter_declarations_from_each_smoke_arm(self):
        """A Lean-only declaration cannot imply that the SPARK smoke skipped its Pre control."""
        for declared in ({"lean"}, {"spark"}, {"lean", "spark"}):
            self.module.TOTAL_PRECONDITION_ARMS = declared
            data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
            for item in data["evidence"]:
                if item["item"] in {"smoke-lean", "smoke-spark"}:
                    item["result"].update(self.smoke(item["arm"]))
            with self.subTest(declared=declared), tempfile.TemporaryDirectory() as directory:
                output = Path(directory)
                source = output / "results.json"
                source.write_text(json.dumps(data))
                self.assertEqual(report(Namespace(results=source, output=output)), 0)
                text = (output / "results.md").read_text().split("## Smoke results\n", 1)[1]
                sections = text.split("\n- smoke-")[1:]
                for section in sections:
                    arm = section.split(":", 1)[0]
                    section = section.split("\n## ", 1)[0]
                    self.assertIn("Problem adapter declares total preconditions for: " +
                                  ", ".join(sorted(declared)), section)
                    self.assertEqual("Precondition-rejection smoke skipped for this arm" in section, arm in declared)
                    self.assertEqual("retains the precondition-rejection smoke" in section, arm not in declared)


if __name__ == "__main__":
    unittest.main()
