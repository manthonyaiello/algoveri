"""Generate ordered stack candidates and preserve every element in the wire format."""

import json
import random


DESCRIPTION = {
    "representation": "Stacks are bottom-to-top lists of decimal integer strings. "
                      "Lean Int maps to Interfaces.Integer_32, whose Element bounds are "
                      "reported by the native judge. Out-of-range elements are representation exclusions. "
                      "The input predicate is total.",
    "control": "The weakened control requires only the appended output length, "
               "allowing changed stored values and a changed top element.",
}


def smoke_cases():
    """Exercise candidate acceptance, rejection, decoding errors and recovery."""
    valid = {"stack": ["1", "2"], "v": "3"}
    correct = ["1", "2", "3"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["1", "2", "4"]},
            {"id": "smoke-pre", "input": valid, "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=195):
    """Yield eighty total-precondition inputs and distinct equality near misses."""
    fixtures = [([], 0), ([], -1), ([0], 0), ([1], 2), ([1, 1], 1),
                ([1, 2, 3], 4), ([3, 2, 1], 0), ([-1, 0, 1], -2),
                ([-2**31, 2**31 - 1], 0), ([], -2**31 - 1),
                ([], 2**31), ([2**31], 1), ([-2**31 - 1], 0),
                ([0, 2**64 - 1], 2**64 - 1), ([], 2**64), ([2**64], -1)]
    rng = random.Random(seed)
    inputs = [(values, value, "fixture") for values, value in fixtures]
    for _ in range(64):
        values = [rng.randrange(-8, 9) for _ in range(rng.randrange(17))]
        inputs.append((values, rng.randrange(-8, 9), "generated"))
    for index, (values, value, origin) in enumerate(inputs):
        initial = [str(x) for x in values]
        top = str(value)
        correct = [*initial, top]
        candidates = [(correct, "correct"), (initial, "missing-top"),
                      ([*initial, str(value + 1)], "changed-top"),
                      ([*correct, top], "extra-top"), ([], "empty")]
        if initial:
            candidates.extend([([str(values[0] + 1), *initial[1:], top], "changed-prefix"),
                               ([*initial[1:], top], "lost-prefix"),
                               ([top, *initial], "prepended-value"),
                               ([*reversed(initial), top], "reversed-prefix")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "stack_push", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"stack": initial, "v": top}, "candidate": candidate,
                   "correct": correct, "expected_post": candidate == correct,
                   "tags": [origin, *tags]}


def machine_bounds(case, bounds):
    """List every input and output element excluded by the native instantiation."""
    fields = [("input.v", case["input"]["v"])]
    fields.extend((f"input.stack[{i}]", value)
                  for i, value in enumerate(case["input"]["stack"]))
    fields.extend((f"candidate[{i}]", value) for i, value in enumerate(case["candidate"]))
    low, high = bounds["Element"]
    return [{"field": field, "value": str(value), "type": "Element",
             "first": str(low), "last": str(high)}
            for field, value in fields if not low <= int(value) <= high]


def encode_spark(cases):
    """Encode each stack and candidate with a separate length prefix."""
    lines = []
    for case in cases:
        initial = case["input"]["stack"]
        candidate = case["candidate"]
        lines.extend([case["id"], case["input"]["v"], str(len(initial)), *initial,
                      str(len(candidate)), *candidate])
    return "\n".join(lines) + ("\n" if lines else "")
