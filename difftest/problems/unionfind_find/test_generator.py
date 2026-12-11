"""Check forest candidate coverage, isolated contract failures and scalar bounds."""

import copy
import unittest

from difftest.problems.unionfind_find import generator


def decoded(value):
    """Convert decimal-string case fields to arbitrary-precision natural numbers."""
    return {key: [int(item) for item in field] if isinstance(field, list) else int(field)
            for key, field in value.items()}


def post_clauses(case):
    """Evaluate each original output clause independently for isolation checks."""
    uf, output = decoded(case["input"]), decoded(case["candidate"])
    return (generator.valid(output),
            output["root"] == generator.representative(uf, uf["i"]),
            all(generator.representative(output, j) == generator.representative(uf, j)
                for j in range(len(uf["parent"]))),
            len(output["parent"]) == len(uf["parent"]), output["rank"] == uf["rank"])


class GeneratorTests(unittest.TestCase):
    """Retain rejected inputs, targeted output clauses and exact wire values."""

    def setUp(self):
        """Generate the gated population from the recorded seed."""
        self.cases = list(generator.generate(202))

    def test_population_and_precondition_near_misses(self):
        """Cover every input conjunct deterministically in the gated population."""
        self.assertEqual(self.cases, list(generator.generate(202)))
        self.assertNotEqual(self.cases, list(generator.generate(203)))
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))
        indices = {c["input_index"] for c in self.cases}
        self.assertEqual(indices, set(range(len(indices))))
        self.assertLessEqual(len(self.cases), 1000)
        rejected = [c for c in self.cases if not c["expected_pre"]]
        tags = {tag for c in rejected for tag in c["tags"]}
        self.assertTrue({"empty-query", "rank-length", "extra-rank-length", "parent-bound",
                         "rank-bound", "rank-monotonicity", "query-bound",
                         "parent-machine-bound", "rank-machine-bound", "query-machine-bound"} <= tags)
        self.assertTrue(rejected)
        for case in self.cases:
            uf = decoded(case["input"])
            accepted = generator.valid(uf) and uf["i"] < len(uf["parent"])
            self.assertEqual(case["expected_pre"], accepted)
            if accepted:
                self.assertEqual(case["expected_post"], all(post_clauses(case)))
        valid_only = list(generator.generate(202, include_pre_misses=False))
        self.assertEqual(valid_only, [c for c in self.cases if c["expected_pre"]])
        self.assertTrue(any(c["expected_post"] and c["candidate"] != c["correct"]
                            for c in valid_only))

    def test_isolated_rank_preservation_and_monotonicity(self):
        """Changing rank alone or an ignored nonincreasing edge targets its own clause."""
        changed = [c for c in self.cases if "changed-rank" in c["tags"]]
        monotonic = [c for c in self.cases if "invalid-rank-monotonicity" in c["tags"]]
        self.assertTrue(changed)
        self.assertTrue(monotonic)
        for case in changed:
            self.assertEqual(post_clauses(case), (True, True, True, True, False))
        for case in monotonic:
            uf = decoded(case["candidate"])
            n = len(uf["parent"])
            self.assertEqual(len(uf["rank"]), n)
            self.assertTrue(all(p < n for p in uf["parent"]))
            self.assertTrue(all(rank < n for rank in uf["rank"]))
            self.assertEqual(post_clauses(case), (False, True, True, True, True))
        self.assertTrue(any(c["input"]["parent"] == ["2", "2", "2"]
                            and c["input"]["rank"] == ["0", "0", "2"] for c in changed))

    def test_length_mismatches_and_single_node_outputs(self):
        """Single-node forests retain constructible invalid candidates and unequal lengths."""
        for tag in ("output-rank-length", "output-parent-length"):
            cases = [c for c in self.cases if tag in c["tags"]]
            self.assertTrue(cases)
            for case in cases:
                self.assertNotEqual(len(case["candidate"]["parent"]), len(case["candidate"]["rank"]))
                self.assertFalse(case["expected_post"])
        singleton = [c for c in self.cases if c["expected_pre"] and len(c["input"]["parent"]) == 1]
        tags = {tag for c in singleton for tag in c["tags"]}
        self.assertTrue({"wrong-root", "root-machine-bound", "invalid-parent", "invalid-rank",
                         "rank-machine-bound", "output-rank-length", "output-parent-length",
                         "empty-output", "changed-length"} <= tags)

    def test_machine_bounds_locations_and_endpoints(self):
        """Every query, root, stored value and length uses the recorded range precisely."""
        high = 2**64 - 1
        bounds = {"Usize": [0, high], "Length": [0, high]}
        entries = [e for c in self.cases for e in generator.machine_bounds(c, bounds)]
        fields = {e["field"] for e in entries}
        self.assertTrue({"input.i", "input.parent[0]", "input.rank[0]", "candidate.root"} <= fields)
        self.assertTrue(any(field.startswith("candidate.rank[") for field in fields))
        case = {"input": {"parent": [str(high)], "rank": [str(high)], "i": str(high)},
                "candidate": {"parent": [str(high)], "rank": [str(high)], "root": str(high)}}
        self.assertEqual(generator.machine_bounds(case, bounds), [])
        for label, key in (("input", "i"), ("candidate", "root")):
            probe = copy.deepcopy(case)
            probe[label][key] = str(high + 1)
            self.assertEqual([e["field"] for e in generator.machine_bounds(probe, bounds)],
                             [f"{label}.{key}"])
        for label in ("input", "candidate"):
            for key in ("parent", "rank"):
                probe = copy.deepcopy(case)
                probe[label][key][0] = str(high + 1)
                self.assertEqual([e["field"] for e in generator.machine_bounds(probe, bounds)],
                                 [f"{label}.{key}[0]"])
        short = {**bounds, "Length": [0, 0]}
        self.assertEqual({e["field"] for e in generator.machine_bounds(case, short)},
                         {"input.parent.length", "input.rank.length",
                          "candidate.parent.length", "candidate.rank.length"})

    def test_wire_preserves_vector_lengths_and_root(self):
        """Input and output vectors retain independent sizes and arbitrary scalar values."""
        case = {"id": "wire", "input": {"parent": ["0"], "rank": [], "i": "0"},
                "candidate": {"parent": ["0", "1"], "rank": ["0"], "root": str(2**64)}}
        self.assertEqual(generator.encode_spark([case]).splitlines(),
                         ["wire", "0", "1", "0", "0", str(2**64), "2", "0", "1", "1", "0"])
        self.assertEqual(generator.encode_spark([]), "")
