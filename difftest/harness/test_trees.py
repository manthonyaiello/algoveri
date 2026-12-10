"""Check tree coverage, multiple valid outputs and recursive scalar exclusions."""

import copy
import unittest

from difftest.harness.run import compare
from difftest.harness.worker import adapter, scalar_bounds


class TreeTests(unittest.TestCase):
    """Exercise the representation and oracle extensions required by recursive cases."""

    def setUp(self):
        """Load the deterministic tree population."""
        self.module = adapter("bst_insert")
        self.cases = list(self.module.generate(158))

    def test_population_and_shapes(self):
        """Retain all requested input and output classes with several accepted shapes."""
        self.assertEqual(self.cases, list(self.module.generate(158)))
        self.assertNotEqual(self.cases, list(self.module.generate(159)))
        self.assertEqual(len({c["input_index"] for c in self.cases}), 80)
        self.assertLessEqual(len(self.cases), 720)
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))
        self.assertTrue(all(self.module.ordered(c["input"]["tree"]) for c in self.cases))
        tags = {tag for case in self.cases for tag in case["tags"]}
        self.assertTrue({"left", "right", "missing-v", "lost-element", "extra-element",
                         "ordering-violation", "empty", "duplicate-v"} <= tags)
        self.assertTrue(any(c["input"]["tree"] is None for c in self.cases))
        self.assertTrue(any(int(c["input"]["v"]) in set(self.module.members(c["input"]["tree"]))
                            for c in self.cases))
        self.assertTrue(any(c["expected_post"] and c["candidate"] != c["correct"] for c in self.cases))
        for category in ("missing-v", "lost-element", "extra-element", "ordering-violation", "empty", "duplicate-v"):
            self.assertTrue(all(not c["expected_post"] for c in self.cases if category in c["tags"]))

    def test_machine_ranges_and_paths(self):
        """Negative values and U64 overflow remain explicit exclusions at every tree location."""
        bounds = {"U64": [0, 2**64 - 1]}
        entries = [entry for c in self.cases for entry in self.module.machine_bounds(c, bounds)]
        self.assertTrue(any(int(e["value"]) < 0 for e in entries))
        self.assertTrue(any(int(e["value"]) > 2**64 - 1 for e in entries))
        self.assertTrue(any(e["field"].startswith("input.tree[") for e in entries))
        self.assertTrue(any(e["field"].startswith("candidate[") for e in entries))
        self.assertTrue(any(e["field"] == "input.v" for e in entries))
        self.assertFalse(self.module.machine_bounds({"input": {"tree": None, "v": str(2**64 - 1)},
                                                    "candidate": ["0", None, None]}, bounds))

    def test_wire_retains_duplicates_and_empty_children(self):
        """The native wire representation preserves a non-BST duplicate candidate exactly."""
        case = {"id": "duplicate", "input": {"tree": None, "v": "1"},
                "candidate": ["1", None, ["1", None, None]]}
        self.assertEqual(self.module.encode_spark([case]).splitlines(),
                         ["duplicate", "1", "E", "N", "1", "E", "N", "1", "E", "E"])

    def test_multiple_valid_outputs_are_not_equality_to_one_shape(self):
        """Comparison accepts a second valid shape while still catching wrong outputs."""
        cases = [{"id": "valid", "input_index": 0, "candidate": ["1", None, ["2", None, None]],
                  "correct": ["2", ["1", None, None], None], "expected_post": True},
                 {"id": "wrong", "input_index": 0, "candidate": None,
                  "correct": ["2", ["1", None, None], None], "expected_post": False}]
        verdicts = [{"id": "valid", "pre": True, "post": True},
                    {"id": "wrong", "pre": True, "post": False}]
        arms = {arm: copy.deepcopy(verdicts) for arm in ("lean", "spark", "control")}
        arms["control"][1]["post"] = True
        self.assertTrue(compare(cases, arms)["control_caught"])
        cases[0]["expected_post"] = "true"
        with self.assertRaises(ValueError):
            compare(cases, arms)

    def test_bounds_protocol_is_extensible_and_preserves_binary_search(self):
        """Named U64 ranges retain full precision alongside the legacy protocol."""
        self.assertEqual(scalar_bounds("BOUNDS -2147483648 2147483647 0 2147483647"),
                         {"Int32": [-2147483648, 2147483647], "Natural": [0, 2147483647]})
        self.assertEqual(scalar_bounds("BOUNDS U64 0 18446744073709551615"),
                         {"U64": [0, 2**64 - 1]})
        for invalid in ("", "BOUNDS", "BOUNDS U64 0", "BOUNDS U64 1 0", "BOUNDS U64 0 1 U64 0 1"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                scalar_bounds(invalid)
