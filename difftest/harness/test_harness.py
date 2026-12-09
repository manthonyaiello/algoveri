"""Regression checks for coverage, protocol failures and disagreement accounting."""

import copy
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from difftest.harness.run import ada_code, compare, merged_records, report, sources_match
from difftest.harness.worker import ROOT, adapter, case_results, spark_record, verify_ids


class GeneratorTests(unittest.TestCase):
    """Check the generator retains the cases needed to expose contract differences."""

    def setUp(self):
        """Load the pilot adapter and deterministic default population."""
        self.module = adapter("binary_search")
        self.cases = list(self.module.generate())

    def test_seed_reproduction(self):
        """The same seed reproduces cases, while another seed changes random inputs."""
        self.assertEqual(self.cases, list(self.module.generate(157)))
        self.assertNotEqual(self.cases, list(self.module.generate(158)))

    def test_input_and_candidate_coverage(self):
        """Every sorted input has its unique correct boundary and nearby wrong candidates."""
        inputs = {}
        for case in self.cases:
            inputs.setdefault(case["input_index"], []).append(case)
            seq = list(map(int, case["input"]["seq"]))
            target = int(case["input"]["target"])
            self.assertEqual(seq, sorted(seq))
            correct = sum(x < target for x in seq)
            self.assertEqual(correct, int(case["correct"]))
        self.assertEqual(len(inputs), 80)
        for cases in inputs.values():
            candidates = [int(case["candidate"]) for case in cases]
            correct = int(cases[0]["correct"])
            self.assertEqual(candidates.count(correct), 1)
            self.assertIn(correct + 1, candidates)
            self.assertIn(0, candidates)
            self.assertIn(len(cases[0]["input"]["seq"]), candidates)
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))

    def test_machine_bounds_are_retained(self):
        """Out-of-range sequences, targets and results remain in the generated population."""
        bounds = {"Int32": [-(2**31), 2**31 - 1], "Natural": [0, 2**31 - 1]}
        fields = {entry["field"].split("[")[0] for case in self.cases
                  for entry in self.module.machine_bounds(case, bounds)}
        self.assertEqual(fields, {"input.seq", "input.target", "candidate"})
        self.assertTrue(any(not c["input"]["seq"] for c in self.cases))
        self.assertTrue(any(len(set(c["input"]["seq"])) < len(c["input"]["seq"])
                            for c in self.cases))

    def test_wire_preserves_values_and_empty_sequences(self):
        """The line protocol retains IDs, signed values and empty sequences."""
        wire = self.module.encode_spark(self.module.smoke_cases())
        self.assertEqual(wire.splitlines()[:5], ["smoke-accept", "0", "0", "1", "0"])
        case = {"id": "empty", "candidate": "0", "input": {"target": "-1", "seq": []}}
        self.assertEqual(self.module.encode_spark([case]), "empty\n0\n-1\n0\n")


class ComparisonTests(unittest.TestCase):
    """Check genuine predicate changes and controls cannot be hidden by bookkeeping."""

    def setUp(self):
        """Create a minimal valid input with a correct and an incorrect candidate."""
        self.cases = [{"id": "correct", "candidate": "0", "correct": "0"},
                      {"id": "wrong", "candidate": "1", "correct": "0"}]
        self.arms = {arm: [{"id": "correct", "pre": True, "post": True},
                           {"id": "wrong", "pre": True, "post": False}]
                     for arm in ("lean", "spark", "control")}
        self.arms["control"][1]["post"] = True

    def test_control_is_detected(self):
        """A bounds-only judge accepting a wrong candidate is caught."""
        result = compare(self.cases, self.arms)
        self.assertTrue(result["control_caught"])
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["control_disagreements"][0]["id"], "wrong")

    def test_precondition_disagreement(self):
        """An added representable-input precondition is reported as a disagreement."""
        self.arms["spark"][0].update(pre=False, post=None)
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"][0]["id"], "correct")

    def test_all_postcondition_disagreements(self):
        """Both false rejection and false acceptance appear in the report."""
        self.arms["spark"][0]["post"] = False
        self.arms["spark"][1]["post"] = True
        result = compare(self.cases, self.arms)
        self.assertEqual([v["id"] for v in result["disagreements"]], ["correct", "wrong"])

    def test_machine_bounds_are_separate(self):
        """A documented machine-type exclusion cannot become a spec disagreement."""
        self.arms["spark"][1].update(pre=None, post=None, bounds=[{"field": "candidate"}])
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["machine_bounds"][0]["id"], "wrong")

    def test_missing_duplicate_and_unexpected_ids_fail(self):
        """Every arm must cover each case exactly once."""
        for records in (self.arms["spark"][:1], self.arms["spark"] * 2,
                        [{"id": "unexpected", "pre": True, "post": True}]):
            with self.subTest(records=records), self.assertRaises(ValueError):
                verify_ids(self.cases, records)

    def test_invalid_predicate_protocol_fails(self):
        """Missing decisions and evaluating a postcondition after rejection fail closed."""
        for pre, post in ((True, None), (False, True), ("true", True), (True, "false")):
            records = copy.deepcopy(self.arms["spark"])
            records[0].update(pre=pre, post=post)
            with self.subTest(pre=pre, post=post), self.assertRaises(ValueError):
                verify_ids(self.cases, records)

    def test_oracle_and_generator_errors_fail(self):
        """An invalid generated input or incorrect oracle cannot be reported as agreement."""
        for pre, post in ((False, None), (True, False)):
            arms = copy.deepcopy(self.arms)
            arms["lean"][0].update(pre=pre, post=post)
            with self.subTest(pre=pre, post=post), self.assertRaises(ValueError):
                compare(self.cases, arms)

    def test_surviving_control_is_visible(self):
        """The comparison identifies when the seeded control has no distinguishing case."""
        self.arms["control"] = copy.deepcopy(self.arms["lean"])
        self.assertFalse(compare(self.cases, self.arms)["control_caught"])

    def test_control_precondition_change_does_not_count_as_weakening(self):
        """A rejected input cannot stand in for acceptance of an incorrect boundary."""
        self.arms["control"] = copy.deepcopy(self.arms["lean"])
        self.arms["control"][0].update(pre=False, post=None)
        result = compare(self.cases, self.arms)
        self.assertEqual(len(result["control_disagreements"]), 1)
        self.assertFalse(result["control_caught"])


class ProvenanceTests(unittest.TestCase):
    """Check stale executable sources fail without discarding comment-only work."""

    def test_changed_judge_source_fails(self):
        """A saved result cannot silently judge a changed Lean restatement."""
        attempt = {"arm": "lean", "smoke": False, "sources": {"judge.lean": "old"}}
        with patch("difftest.harness.run.sources", return_value={"judge.lean": "new"}):
            self.assertFalse(sources_match(attempt, "binary_search"))

    def test_ada_documentation_preserves_code_comparison(self):
        """Full-line documentation is ignored, while code and string literals remain significant."""
        before = b'procedure P;\n'
        after = b'procedure P;\n--  Describe P.\n\n'
        self.assertEqual(ada_code(before), ada_code(after))
        self.assertNotEqual(ada_code(before), ada_code(b'procedure Q;\n'))
        self.assertNotEqual(ada_code(b'Put_Line ("-- first");'),
                            ada_code(b'Put_Line ("-- second");'))


class RecoveryTests(unittest.TestCase):
    """Check errors remain local to their case and retries preserve good records."""

    def test_exception_preserves_neighbors(self):
        """An unexpected exception between good cases produces three independent records."""
        cases = [{"id": name} for name in ("before", "broken", "after")]
        def judge(case):
            """Simulate one crashed judge invocation among successful invocations."""
            if case["id"] == "broken":
                raise RuntimeError("process crashed")
            return {"id": case["id"], "pre": True, "post": True}
        records = case_results(cases, judge)
        self.assertEqual([record["id"] for record in records], ["before", "broken", "after"])
        self.assertEqual(records[1]["error"], "RuntimeError")
        self.assertTrue(records[0]["post"] and records[2]["post"])
        verify_ids(cases, records)

    def test_malformed_verdict_preserves_neighbors(self):
        """A malformed protocol record is a case error rather than a shard failure."""
        cases = [{"id": name} for name in ("before", "broken", "after")]
        records = case_results(cases, lambda c: {"id": c["id"], "pre": True,
                              "post": None if c["id"] == "broken" else True})
        self.assertEqual(records[1]["error"], "ValueError")
        self.assertTrue(records[2]["post"])

    def test_error_retry_retains_good_records(self):
        """Retrying a failed case merges its repaired verdict with previous good work."""
        good = {"id": "good", "pre": True, "post": True}
        error = {"id": "broken", "pre": None, "post": None, "error": "RuntimeError"}
        repaired = {"id": "broken", "pre": True, "post": False}
        attempts = [{"result": {"verdicts": [good, error]}}, {"result": {"verdicts": [repaired]}}]
        self.assertEqual(merged_records(attempts), [good, repaired])
        attempts.append({"result": {"verdicts": [{**good, "post": False}]}})
        with self.assertRaises(ValueError):
            merged_records(attempts)

    def test_ada_error_is_not_a_precondition_failure(self):
        """An unrelated Ada exception remains separate from a rejected contract."""
        record = spark_record("BOUNDS -1 1 0 1\nVERDICT broken error PROGRAM_ERROR\n")
        self.assertIsNone(record["pre"])
        self.assertEqual(record["error"], "PROGRAM_ERROR")

    def test_comparison_preserves_cases_around_errors(self):
        """A case error remains visible without hiding a different case's disagreement."""
        cases = [{"id": name, "candidate": "0", "correct": "0"} for name in ("broken", "other")]
        normal = [{"id": c["id"], "pre": True, "post": True} for c in cases]
        arms = {arm: copy.deepcopy(normal) for arm in ("lean", "spark", "control")}
        arms["spark"][0].update(pre=None, post=None, error="RuntimeError")
        arms["spark"][1].update(post=False)
        result = compare(cases, arms)
        self.assertEqual(result["case_errors"][0]["id"], "broken")
        self.assertEqual(result["disagreements"][0]["id"], "other")

    def test_precondition_input_count_deduplicates_candidates(self):
        """Precondition counts measure distinct inputs rather than their candidate outputs."""
        cases = [{"id": name, "input_index": 0, "candidate": "0", "correct": "0"}
                 for name in ("first", "second")]
        records = [{"id": c["id"], "pre": True, "post": True} for c in cases]
        rejected = [{"id": c["id"], "pre": False, "post": None} for c in cases]
        result = compare(cases, {"lean": records, "spark": rejected, "control": records})
        self.assertEqual(result["representable_inputs_tested"], 1)
        self.assertEqual(result["representable_inputs_rejected_by_spark_pre"], 1)

    def test_report_replays_only_committed_evidence(self):
        """Portable JSON alone regenerates both files without scratch state or repository queries."""
        data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        data["spec_comparison"] = {"base": "baseline", "compared_head": "checked-head",
            "before_sha256": "before", "after_sha256": "after", "identical": False}
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data))
            args = Namespace(results=source, output=output)
            with patch("difftest.harness.run.command", side_effect=AssertionError("external command")), \
                 patch("difftest.harness.run.adapter", side_effect=AssertionError("generator")):
                self.assertEqual(report(args), 0)
                first = (source.read_bytes(), (output / "results.md").read_bytes())
                self.assertEqual(report(args), 0)
                self.assertEqual(first, (source.read_bytes(), (output / "results.md").read_bytes()))
            text = (output / "results.md").read_text()
            self.assertNotIn("77/77", text)
            self.assertNotIn("before/after SPARK spec source is identical", text)
            self.assertIn("identical = `False`", text)
            self.assertIn("Representable inputs rejected by SPARK Pre: **0**", text)


if __name__ == "__main__":
    unittest.main()
