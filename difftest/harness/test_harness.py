"""Regression checks for coverage, protocol failures and disagreement accounting."""

import copy
import unittest
from unittest.mock import patch

from difftest.harness.run import ada_code, compare, sources_match
from difftest.harness.worker import adapter, verify_ids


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


if __name__ == "__main__":
    unittest.main()
