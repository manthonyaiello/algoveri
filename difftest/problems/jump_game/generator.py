"""Generate bounded jump games with both Boolean candidates."""

import random


DESCRIPTION = {
    "representation": "Lean Nat elements map to U64, following Verus. Both originals "
    "require 1..10000 elements, each at most 10000, so every Lean-valid input "
    "is representable. The run enumerates increasing subsequences of indices "
    "at accepted lengths at most eight; Boolean candidates have no machine exclusions. "
    "Precondition near-misses independently violate nonemptiness (empty vector), "
    "length (10001 zero elements), and the element bound (10001). "
    "Their postconditions are skipped by both judges. The SPARK adapter checks "
    "true candidates through an enumerated witness and false candidates through "
    "every valid increasing path. The Boolean result is varied; witness-path "
    "fields are selected from that enumeration rather than independently mutated.",
    "control": "The weakened control keeps Can_Jump's original Pre but omits "
    "the Witness_Path and Lemma_Reachable contract checks.",
}


def reachable(nums):
    """Compute the independent forward-reachability oracle."""
    reached = {0}
    for index, jump in enumerate(nums):
        if index in reached:
            reached.update(range(index + 1, min(len(nums), index + jump + 1)))
    return bool(nums) and len(nums) - 1 in reached


def smoke_cases():
    """Cover acceptance, Pre/Post rejection, malformed input and recovery."""
    return [
        {"id": "smoke-accept", "input": {"nums": ["0"]}, "candidate": True},
        {"id": "smoke-post", "input": {"nums": ["0", "0"]}, "candidate": True},
        {"id": "smoke-pre", "input": {"nums": []}, "candidate": False},
        {"id": "smoke-malformed", "input": {"nums": ["0"]}, "candidate": "invalid"},
        {"id": "smoke-after-malformed", "input": {"nums": ["0"]}, "candidate": True},
        {"id": "smoke-ambient", "input": {"nums": ["0"]}, "candidate": True},
    ]


def generate(seed=175):
    """Yield 320 valid-input cases and both outputs for three Pre near-misses."""
    fixtures = [[0], [1], [10000], [0, 0], [1, 0], [10000, 0],
                [2, 0, 0], [1, 0, 1], [1, 1, 0], [0, 10000],
                [2, 3, 1, 1, 4], [3, 2, 1, 0, 4],
                [1] * 8, [0] * 8, [7] + [0] * 7, [6] + [0] * 7]
    rng = random.Random(seed)
    inputs = list(fixtures)
    for _ in range(144):
        size = rng.randrange(1, 9)
        inputs.append([rng.choice([0, 1, 2, 10000, rng.randrange(size + 1)])
                       for _ in range(size)])
    for index, nums in enumerate(inputs):
        correct = reachable(nums)
        for candidate in (False, True):
            yield {"schema": 1, "problem": "jump_game",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"nums": list(map(str, nums))},
                   "candidate": candidate, "correct": correct,
                   "tags": ["fixture" if index < len(fixtures) else "generated",
                            "correct" if candidate == correct else
                            ("false-positive" if candidate else "false-negative")]}
    for index, (tag, nums) in enumerate([
            ("pre-nonempty", []), ("pre-length", [0] * 10001),
            ("pre-element", [10001])], start=len(inputs)):
        for candidate in (False, True):
            yield {"schema": 1, "problem": "jump_game",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"nums": list(map(str, nums))},
                   "candidate": candidate, "correct": False, "expected_pre": False,
                   "tags": ["pre-near-miss", tag]}


def machine_bounds(case, bounds):
    """List each input element outside the compiler-observed U64 range."""
    first, last = bounds["U64"]
    return [{"field": f"input.nums[{i}]", "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for i, raw in enumerate(case["input"]["nums"])
            for value in [int(raw)] if not first <= value <= last]


def encode_spark(cases):
    """Encode each candidate Boolean, vector length and vector values."""
    lines = []
    for case in cases:
        candidate = case["candidate"]
        token = str(candidate).lower() if isinstance(candidate, bool) else candidate
        nums = case["input"]["nums"]
        lines.extend([case["id"], token, str(len(nums)), *nums])
    return "\n".join(lines) + ("\n" if lines else "")
