"""Check generator coverage and execute null-spine contract regressions."""

import unittest

from difftest.harness.run import compare
from difftest.harness.worker import adapter, spark


class GeneratorTests(unittest.TestCase):
    """Exercise deterministic coverage and contract-specific near-misses."""

    def setUp(self):
        """Load the gated population and its adapter."""
        self.module = adapter("bst_zigzig")
        self.cases = list(self.module.generate(211))

    def test_population_and_shards(self):
        """Retain rejected inputs in the default six-shard population."""
        self.assertEqual(self.cases, list(self.module.generate(211)))
        self.assertNotEqual(self.cases, list(self.module.generate(212)))
        self.assertEqual({c["input_index"] for c in self.cases}, set(range(90)))
        self.assertEqual({c["input_index"] // 16 for c in self.cases}, set(range(6)))
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))
        rejected = {c["input_index"] for c in self.cases if not c["expected_pre"]}
        self.assertEqual(rejected, set(range(80, 90)))
        self.assertEqual(len(list(self.module.generate(211, include_near_misses=False))),
                         sum(c["expected_pre"] for c in self.cases))
        self.assertTrue(any(c["expected_post"] and c["candidate"] != c["correct"]
                            for c in self.cases))

    def test_input_ordering_classes(self):
        """Cover each ordering direction, equality, local depth and ancestor bounds."""
        inputs = {tag: c["input"]["tree"] for c in self.cases for tag in c["tags"]
                  if not c["expected_pre"]}
        for tag in ("input-left-ordering", "input-right-ordering", "input-left-equal",
                    "input-right-equal", "input-deep-left", "input-deep-right",
                    "input-ancestor-ordering"):
            with self.subTest(tag=tag):
                tree = inputs[tag]
                self.assertIsNotNone(tree[1][1])
                self.assertFalse(self.module.ordered(tree))
        ancestor = inputs["input-ancestor-ordering"]
        self.assertTrue(self.module.ordered(ancestor[1]))
        self.assertFalse(self.module.ordered(ancestor))

    def test_duplicate_output_breaks_only_ordering(self):
        """Preserve root and membership while violating strictness with an equal key."""
        cases = [c for c in self.cases if "duplicate-value" in c["tags"]]
        self.assertEqual(len(cases), 80)
        for case in cases:
            tree, candidate = case["input"]["tree"], case["candidate"]
            self.assertEqual(candidate[0], tree[1][1][0])
            self.assertEqual(set(self.module.members(candidate)), set(self.module.members(tree)))
            self.assertFalse(self.module.ordered(candidate))
            self.assertFalse(case["expected_post"])

    def test_bounds_and_wire(self):
        """Retain full U64 bounds and duplicate nodes across the native wire format."""
        entries = [e for c in self.cases for e in
                   self.module.machine_bounds(c, {"U64": [0, 2**64 - 1]})]
        for prefix in ("input.tree", "candidate"):
            self.assertTrue(any(e["field"].startswith(prefix) and int(e["value"]) < 0
                                for e in entries))
            self.assertTrue(any(e["field"].startswith(prefix) and int(e["value"]) >= 2**64
                                for e in entries))
        case = {"id": "duplicate", "input": {"tree": None},
                "candidate": ["1", None, ["1", None, None]]}
        self.assertEqual(self.module.encode_spark([case]).splitlines(),
                         ["duplicate", "E", "N", "1", "E", "N", "1", "E", "E"])


class NativeTests(unittest.TestCase):
    """Execute the original and weakened contracts on structural near-misses."""

    def test_null_spines_reject_pre_before_old_evaluation(self):
        """Require attributed Pre rejection for each nullable prefix of the old path."""
        module = adapter("bst_zigzig")
        cases = [c for c in module.generate(211) if c["input_index"] in (80, 81, 82)]
        fixture = next(c for c in module.smoke_cases() if c["id"] == "smoke-pre")
        cases.append({**fixture, "expected_pre": False, "input_index": 82})
        arms = {"lean": [{"id": c["id"], "pre": False, "post": None} for c in cases]}
        for arm in ("spark", "control"):
            result = spark("bst_zigzig", cases, control=arm == "control")
            arms[arm] = result["verdicts"]
            for record in result["verdicts"]:
                with self.subTest(arm=arm, case=record["id"]):
                    self.assertEqual(record, {"id": record["id"], "pre": False, "post": None})
        summary = compare(cases, arms)
        self.assertEqual(summary["case_errors"], [])
        self.assertEqual(summary["disagreements"], [])
        self.assertEqual(summary["lean_pre_rejected_inputs"], 3)


if __name__ == "__main__":
    unittest.main()
