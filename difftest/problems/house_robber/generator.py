"""Generate bounded robbery inputs and candidate amounts for both contract judges."""

import random


TOTAL_PRECONDITION_ARMS = set()


DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for each house value and the candidate loot. "
                      "Candidates above U64'Last are listed as machine-bound exclusions. "
                      "Zero-based house indices map to one-based SPARKlib storage. "
                      "Accepted inputs have at most eight houses. Precondition probes "
                      "include a house value of 10001 and a list of length 101; each "
                      "declares expected_pre false. Both judges guard plan enumeration "
                      "with the input predicate. Tagged attainable suboptimal candidates "
                      "carry candidate_plan. The generator asserts increasing indices, "
                      "gaps of at least two, in-range indices and loot equal to the candidate.",
    "control": "The weakened control checks the original input predicate and every "
               "original upper-bound lemma contract. Excessive loot exposes it.",
}


def optimum(nums):
    """Compute an independent linear-time oracle for nonadjacent house values."""
    skip, take = 0, 0
    for value in nums:
        skip, take = max(skip, take), skip + value
    return max(skip, take)


def suboptimal_plan(nums, maximum):
    """Choose a singleton of positive suboptimal loot, or the empty plan."""
    return next(([index] for index, value in enumerate(nums) if 0 < value < maximum), [])


def check_candidate_plan(nums, plan, candidate):
    """Assert that the supplied plan is valid and attains the candidate loot."""
    assert all(0 <= index < len(nums) for index in plan)
    assert all(left < right for left, right in zip(plan, plan[1:]))
    assert all(right - left >= 2 for left, right in zip(plan, plan[1:]))
    assert sum(nums[index] for index in plan) == candidate


def smoke_cases():
    """Exercise acceptance, both rejection stages, malformed input and recovery."""
    valid = {"nums": ["2", "7", "9", "3", "1"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": "12"},
            {"id": "smoke-post", "input": valid, "candidate": "11"},
            {"id": "smoke-pre", "input": {"nums": ["10001"]}, "candidate": "10001"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "12"},
            {"id": "smoke-ambient", "input": valid, "candidate": "12"}]


def generate(seed=174):
    """Yield valid inputs, Pre-boundary probes and deduplicated candidate amounts."""
    fixtures = [[], [0], [1], [10000], [0, 0], [1, 1], [2, 7, 9, 3, 1],
                [10000, 10000], [10000, 0, 10000], [1, 10000, 1],
                [0] * 8, [10000] * 8, [1] * 8, [9, 1, 1, 9],
                [0, 7, 0, 7, 0, 7, 0, 7], [8, 0, 8, 0, 8, 0, 8, 0]]
    rng = random.Random(seed)
    inputs = [(nums, "fixture") for nums in fixtures]
    for _ in range(64):
        nums = [rng.choice([0, 1, 10000, rng.randrange(10001)])
                for _ in range(rng.randrange(9))]
        inputs.append((nums, "generated"))
    inputs.extend([([10001], "value-precondition-probe"),
                   ([0] * 101, "length-precondition-probe")])
    for index, (nums, origin) in enumerate(inputs):
        accepted = len(nums) <= 100 and all(value <= 10000 for value in nums)
        if not accepted:
            for number, candidate in enumerate((0, 1)):
                yield {"schema": 1, "problem": "house_robber", "id": f"i{index:03d}-c{number}",
                       "input_index": index, "seed": seed,
                       "input": {"nums": [str(value) for value in nums]},
                       "candidate": str(candidate), "correct": None, "expected_pre": False,
                       "tags": [origin, "pre-rejected"]}
            continue
        correct = optimum(nums)
        plan = suboptimal_plan(nums, correct)
        plan_loot = sum(nums[index] for index in plan)
        candidates = [(correct, "correct")]
        candidates.extend((candidate, tag) for candidate, tag in
                          [(max(0, correct - 1), "upper-bound-miss"),
                           (correct + 1, "attainability-miss"), (0, "zero"),
                           (sum(nums), "adjacent-sum"), (2**64 - 1, "u64-last"),
                           (2**64, "above-u64")] if candidate != correct)
        if plan_loot < correct:
            candidates.append((plan_loot, "attainable-non-optimal"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            if "attainable-non-optimal" in tags:
                check_candidate_plan(nums, plan, candidate)
                assert candidate < correct
            yield {"schema": 1, "problem": "house_robber", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"nums": [str(value) for value in nums]},
                   "candidate": str(candidate), "correct": str(correct), "expected_pre": True,
                   **({"candidate_plan": [str(i) for i in plan]}
                      if "attainable-non-optimal" in tags else {}),
                   "tags": [origin, *tags, "accepted" if candidate == correct else "wrong"]}


def machine_bounds(case, bounds):
    """List values excluded by compiler-observed unsigned machine bounds."""
    fields = [(f"input.nums[{i}]", int(value))
              for i, value in enumerate(case["input"]["nums"])]
    fields.append(("candidate", int(case["candidate"])))
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= value <= last]


def encode_spark(cases):
    """Frame each candidate followed by its input length and house values."""
    lines = []
    for case in cases:
        nums = case["input"]["nums"]
        lines.extend([case["id"], case["candidate"], str(len(nums)), *nums])
    return "\n".join(lines) + ("\n" if lines else "")
