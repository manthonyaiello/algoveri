"""Check near-miss inputs expose precondition differences without postcondition oracles."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import tempfile
import unittest

from difftest.harness.run import compare, report
from difftest.harness.worker import ROOT


class PreconditionTests(unittest.TestCase):
    """Compare accepted candidates alongside several candidates for rejected inputs."""

    def setUp(self):
        """Provide two rejected inputs and a separate distinguishing wrong-output control."""
        self.cases = [{"id": "good", "input_index": 0, "candidate": "0", "correct": "0"},
                      {"id": "wrong", "input_index": 0, "candidate": "1", "correct": "0"},
                      {"id": "near-a", "input_index": 1, "expected_pre": False},
                      {"id": "near-b", "input_index": 1, "expected_pre": False},
                      {"id": "near-c", "input_index": 2, "expected_pre": False}]
        records = [{"id": "good", "pre": True, "post": True},
                   {"id": "wrong", "pre": True, "post": False},
                   *[{"id": name, "pre": False, "post": None}
                     for name in ("near-a", "near-b", "near-c")]]
        self.arms = {arm: copy.deepcopy(records) for arm in ("lean", "spark", "control")}
        self.arms["control"][1]["post"] = True

    def test_matching_pre_rejections_agree_and_count_distinct_inputs(self):
        """Multiple rejected candidates count once per input and preserve the verdict records."""
        original = copy.deepcopy(self.arms)
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["lean_pre_rejected_inputs"], 2)
        self.assertEqual(result["lean_pre_rejected_cases"], 3)
        self.assertEqual(result["representable_inputs_rejected_by_spark_pre"], 0)
        self.assertEqual(result["representable_inputs_tested"], 1)
        self.assertTrue(result["control_caught"])
        self.assertEqual(self.arms, original)

    def test_weaker_spark_pre_is_only_a_precondition_disagreement(self):
        """Either SPARK Post verdict after accepting a Lean-rejected input has the same classification."""
        for post in (False, True):
            with self.subTest(post=post):
                self.arms["spark"][2].update(pre=True, post=post)
                result = compare(self.cases, self.arms)
                self.assertEqual(len(result["disagreements"]), 1)
                disagreement = result["disagreements"][0]
                self.assertEqual(disagreement["id"], "near-a")
                self.assertEqual(disagreement["predicate"], "pre")
                self.assertIsNone(disagreement["lean"]["post"])
                self.assertEqual(disagreement["spark"]["post"], post)

    def test_postcondition_oracle_is_skipped_for_rejected_inputs(self):
        """Rejected inputs need neither a correct candidate nor a Boolean Post oracle."""
        for case in self.cases[2:]:
            case["expected_post"] = "unevaluated"
        self.assertEqual(compare(self.cases, self.arms)["disagreements"], [])

    def test_only_spark_rejections_of_lean_accepted_inputs_count_as_stricter_pre(self):
        """Matching near-miss rejections stay separate from a genuine stricter SPARK predicate."""
        self.arms["spark"][0].update(pre=False, post=None)
        result = compare(self.cases, self.arms)
        self.assertEqual(result["representable_inputs_rejected_by_spark_pre"], 1)
        self.assertEqual(result["representable_inputs_tested"], 1)
        self.assertEqual(result["lean_pre_rejected_inputs"], 2)
        self.assertEqual([item["id"] for item in result["disagreements"]], ["good"])

    def test_precondition_oracle_defaults_true_and_checks_declared_booleans(self):
        """Unexpected Lean rejection, unexpected acceptance and malformed oracle values fail closed."""
        del self.cases[2]["expected_pre"]
        with self.assertRaisesRegex(ValueError, "precondition oracle"):
            compare(self.cases, self.arms)
        for expected in (True, None, "false", 0, 1):
            self.cases[2]["expected_pre"] = expected
            with self.subTest(expected=expected), self.assertRaisesRegex(ValueError, "precondition oracle"):
                compare(self.cases, self.arms)
        self.cases[2]["expected_pre"] = False
        self.arms["lean"][2].update(pre=True, post=True)
        with self.assertRaisesRegex(ValueError, "precondition oracle"):
            compare(self.cases, self.arms)

    def test_accepted_cases_keep_their_postcondition_oracle(self):
        """Explicit true Pre oracles preserve the existing result and still validate Post."""
        cases = self.cases[:2]
        arms = {arm: records[:2] for arm, records in self.arms.items()}
        original = compare(cases, arms)
        self.assertNotIn("lean_pre_rejected_inputs", original)
        self.assertNotIn("lean_pre_rejected_cases", original)
        for case in cases:
            case["expected_pre"] = True
        self.assertEqual(compare(cases, arms), original)
        cases[0]["expected_post"] = None
        with self.assertRaisesRegex(ValueError, "oracle disagrees"):
            compare(cases, arms)

    def test_bounds_and_errors_stay_separate_from_precondition_differences(self):
        """SPARK representation exclusions and case errors never masquerade as accepted Pre verdicts."""
        self.arms["spark"][2].update(pre=None, post=None, bounds=[{"field": "input"}])
        self.arms["spark"][3].update(pre=None, post=None, error="unexpected_exception")
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["machine_bounds"], [{"id": "near-a", "bounds": [{"field": "input"}]}])
        self.assertEqual(result["case_errors"][0]["id"], "near-b")
        self.assertEqual(result["lean_pre_rejected_inputs"], 2)
        self.assertEqual(result["lean_pre_rejected_cases"], 3)

    def test_lean_case_errors_do_not_count_as_pre_rejections(self):
        """Only completed Lean decisions contribute to the rejection counts."""
        self.arms["lean"][4].update(pre=None, post=None, error="unexpected_exception")
        result = compare(self.cases, self.arms)
        self.assertEqual(result["lean_pre_rejected_inputs"], 1)
        self.assertEqual(result["lean_pre_rejected_cases"], 2)
        self.assertEqual(result["case_errors"][0]["arm"], "lean")

    def test_precondition_difference_cannot_satisfy_wrong_output_control(self):
        """A control accepting Lean-rejected inputs exposes only its weaker Pre predicate."""
        self.arms["control"] = copy.deepcopy(self.arms["lean"])
        self.arms["control"][2].update(pre=True, post=True)
        result = compare(self.cases, self.arms)
        self.assertFalse(result["control_caught"])
        self.assertEqual(len(result["control_disagreements"]), 1)
        self.assertEqual(result["control_disagreements"][0]["predicate"], "pre")

    def test_report_replays_pre_rejections_and_precondition_disagreements(self):
        """JSON-only replay recomputes rejected-input counts and publishes the weaker Pre."""
        self.arms["spark"][2].update(pre=True, post=False)
        data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        data.update(problem="fixture", cases=self.cases, verdicts=self.arms,
                    lean_pre_rejected_inputs=999, lean_pre_rejected_cases=999)
        data.pop("baseline")
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data, sort_keys=True))
            args = Namespace(results=source, output=output)
            self.assertEqual(report(args), 0)
            replayed = json.loads(source.read_text())
            self.assertEqual(replayed["lean_pre_rejected_inputs"], 2)
            self.assertEqual(replayed["lean_pre_rejected_cases"], 3)
            self.assertEqual(replayed["verdicts"], {arm: sorted(records, key=lambda v: v["id"])
                                                   for arm, records in self.arms.items()})
            self.assertEqual(replayed["disagreements"][0]["predicate"], "pre")
            self.assertIn("Lean Pre rejected: **2** distinct inputs; **3** candidate cases.",
                          (output / "results.md").read_text())
            self.assertIn("Representable Lean-accepted inputs rejected by SPARK Pre: **0** of **1**",
                          (output / "results.md").read_text())
            first = source.read_bytes(), (output / "results.md").read_bytes()
            self.assertEqual(report(args), 0)
            self.assertEqual(first, (source.read_bytes(), (output / "results.md").read_bytes()))

    def test_report_discards_stale_rejection_counts_for_valid_inputs(self):
        """Cached rejection counts cannot add rejections absent from the supplied decisions."""
        original = ROOT / "difftest/results/binary_search"
        data = json.loads((original / "results.json").read_text())
        data.update(lean_pre_rejected_inputs=999, lean_pre_rejected_cases=999)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data, sort_keys=True))
            self.assertEqual(report(Namespace(results=source, output=output)), 0)
            for name in ("results.json", "results.md"):
                self.assertEqual((output / name).read_bytes(), (original / name).read_bytes())


if __name__ == "__main__":
    unittest.main()
