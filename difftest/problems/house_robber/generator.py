"""Generate bounded robbery inputs and candidate amounts for both contract judges."""

import random


DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for each house value and the candidate loot. "
                      "Candidates above U64'Last are listed as machine-bound exclusions. "
                      "Zero-based house indices map to one-based SPARKlib storage. "
                      "All population inputs satisfy Lean's length and value bounds; "
                      "enumerated instances have at most eight houses. Lean permits "
                      "no input value outside U64: its values are natural and at most 10000.",
    "control": "The weakened control executes all original upper-bound lemma contracts "
               "but omits the attainability witness contract. Excessive loot exposes it.",
}


def optimum(nums):
    """Compute an independent linear-time oracle for nonadjacent house values."""
    skip, take = 0, 0
    for value in nums:
        skip, take = max(skip, take), skip + value
    return max(skip, take)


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
    """Yield eighty Lean-valid inputs and deduplicated near-miss candidate amounts."""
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
    for index, (nums, origin) in enumerate(inputs):
        correct = optimum(nums)
        candidates = [(correct, "correct"), (max(0, correct - 1), "upper-bound-miss"),
                      (correct + 1, "attainability-miss"), (0, "zero"),
                      (sum(nums), "adjacent-sum"), (2**64 - 1, "u64-last"),
                      (2**64, "above-u64")]
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "house_robber", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"nums": [str(value) for value in nums]},
                   "candidate": str(candidate), "correct": str(correct),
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
