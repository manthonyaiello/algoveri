"""Check rod-cutting population coverage, contract oracles and wire witnesses."""

import copy
import unittest

from difftest.harness.run import compare
from difftest.harness.worker import adapter


def attainable_revenues(n, prices):
    """Compute reachable revenues by rod length independently of composition enumeration."""
    reachable = [{0}]
    for length in range(1, n + 1):
        reachable.append({value + prices[piece - 1]
                          for piece in range(1, length + 1)
                          for value in reachable[length - piece]})
    return reachable[n]


class RodCuttingTests(unittest.TestCase):
    """Exercise finite enumeration and the adapter's required coverage classes."""

    def setUp(self):
        """Load the default seeded population with precondition near-misses enabled."""
        self.module = adapter("rod_cutting")
        self.cases = list(self.module.generate(176))

    def test_compositions(self):
        """Enumerate each positive ordered composition exactly once, including zero."""
        for n in range(9):
            with self.subTest(n=n):
                cuts = list(self.module.compositions(n))
                self.assertEqual(len(cuts), 1 if n == 0 else 2**(n - 1))
                self.assertEqual(len(cuts), len({tuple(xs) for xs in cuts}))
                self.assertTrue(all(sum(xs) == n and all(x > 0 for x in xs) for xs in cuts))
        self.assertEqual(list(self.module.compositions(0)), [[]])

    def test_population_and_tags(self):
        """Reproduce the batch and distinguish suboptimal attainment from unattainable values."""
        self.assertEqual(self.cases, list(self.module.generate(176)))
        self.assertNotEqual(self.cases, list(self.module.generate(177)))
        self.assertEqual(len({c["input_index"] for c in self.cases}), 85)
        self.assertLess(len(self.cases), 600)
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))
        observed = set()
        for case in self.cases:
            if not case.get("expected_pre", True):
                continue
            n = int(case["input"]["n"])
            prices = list(map(int, case["input"]["prices"]))
            candidate = int(case["candidate"])
            attainable = attainable_revenues(n, prices)
            self.assertEqual(int(case["correct"]), max(attainable))
            tags = set(case["tags"])
            self.assertEqual("upper-bound" in tags, candidate < max(attainable))
            self.assertEqual("attainment" in tags, candidate not in attainable)
            self.assertEqual("unattainable" in tags, candidate not in attainable)
            self.assertEqual("attainable-but-suboptimal" in tags,
                             candidate in attainable and candidate < max(attainable))
            observed.update(tags)
        self.assertTrue({"upper-bound", "attainment", "attainable-but-suboptimal",
                         "unattainable", "correct"} <= observed)

    def test_precondition_near_misses(self):
        """Reject one conjunct per fixture and cover prices beyond the rod length."""
        rejected = [case for case in self.cases if case.get("expected_pre") is False]
        self.assertEqual(len(rejected), 5)
        for case in rejected:
            n = int(case["input"]["n"])
            prices = list(map(int, case["input"]["prices"]))
            conjuncts = [len(prices) >= n, n <= 1000, all(p <= 10000 for p in prices)]
            self.assertEqual(conjuncts.count(False), 1)
        self.assertTrue(any(case["input"] == {"n": "1", "prices": ["0", "10001"]}
                            for case in rejected))
        self.assertTrue(any(case["input"] == {"n": "0", "prices": ["10001"]}
                            for case in rejected))
        historical = list(self.module.generate(176, include_pre_near_misses=False))
        self.assertEqual(historical, [c for c in self.cases if c.get("expected_pre", True)])

    def test_wire_witnesses(self):
        """Frame exact equality witnesses for attainable candidates and every price entry."""
        for case in self.cases:
            fields = iter(self.module.encode_spark([case]).splitlines())
            self.assertEqual(next(fields), case["id"])
            self.assertEqual(next(fields), case["candidate"])
            n = int(next(fields))
            prices = [int(next(fields)) for _ in range(int(next(fields)))]
            witness = [int(next(fields)) for _ in range(int(next(fields)))]
            self.assertEqual(prices, list(map(int, case["input"]["prices"])))
            self.assertEqual(list(fields), [])
            if case.get("expected_pre", True):
                candidate = int(case["candidate"])
                if candidate in attainable_revenues(n, prices):
                    self.assertEqual(sum(witness), n)
                    self.assertEqual(self.module.revenue(witness, prices), candidate)
                else:
                    self.assertEqual(witness, [])

    def test_machine_bounds(self):
        """Retain overflow candidates and identify every U64 scalar field precisely."""
        high = 2**64 - 1
        bounds = {"U64": [0, high]}
        excluded = [case for case in self.cases if self.module.machine_bounds(case, bounds)]
        self.assertEqual(len(excluded), 80)
        self.assertTrue(all(case["candidate"] == str(high + 1) for case in excluded))
        case = {"input": {"n": str(high + 1), "prices": [str(high + 1)]},
                "candidate": str(high + 1)}
        self.assertEqual({entry["field"] for entry in self.module.machine_bounds(case, bounds)},
                         {"input.n", "input.prices[0]", "candidate"})

    def test_comparison_and_control(self):
        """Count matching input rejections separately and catch suboptimal attainable outputs."""
        original, control = [], []
        for case in self.cases:
            pre = case.get("expected_pre", True)
            post = case["candidate"] == case["correct"] if pre else None
            original.append({"id": case["id"], "pre": pre, "post": post})
            weak_post = None
            if pre:
                attainable = attainable_revenues(int(case["input"]["n"]),
                                                list(map(int, case["input"]["prices"])))
                weak_post = int(case["candidate"]) in attainable
            control.append({"id": case["id"], "pre": pre, "post": weak_post})
        arms = {"lean": original, "spark": copy.deepcopy(original), "control": control}
        result = compare(self.cases, arms)
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["lean_pre_rejected_inputs"], 5)
        self.assertEqual(result["lean_pre_rejected_cases"], 5)
        self.assertEqual(result["representable_inputs_tested"], 80)
        self.assertTrue(result["control_caught"])
        near = next(i for i, case in enumerate(self.cases) if case.get("expected_pre") is False)
        arms["spark"][near].update(pre=True, post=True)
        self.assertEqual(compare(self.cases, arms)["disagreements"][0]["predicate"], "pre")
