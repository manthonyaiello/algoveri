"""Generate integer stack-pop candidates and adapt them to the native judge."""

import json
import random


DESCRIPTION = {
    "representation": "Both originals are generic. The SPARK judge instantiates "
                      "Element_Type with Interfaces.Integer_32, while Lean uses Int. "
                      "The instance's signed 32-bit bounds are representation exclusions, "
                      "not restrictions stated by the generic Verus or SPARK contracts. "
                      "Lists store elements bottom-to-top; candidates contain value and stack.",
    "control": "The weakened control retains input nonemptiness and exact remaining-stack "
               "equality, dropping the returned-value equality.",
}


def candidate(values, value):
    """Encode a remaining stack and popped value as decimal strings."""
    return {"stack": list(map(str, values)), "value": str(value)}


def smoke_cases():
    """Exercise nonemptiness, both output decisions, malformed input and recovery."""
    valid = {"stack": ["1", "2"]}
    correct = candidate([1], 2)
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": candidate([1], 3)},
            {"id": "smoke-pre", "input": {"stack": []}, "candidate": candidate([], 0)},
            {"id": "smoke-malformed", "input": valid, "candidate": candidate([1], "invalid")},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=196, include_pre_misses=False):
    """Yield eighty nonempty inputs, optionally followed by the empty-input boundary."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[0], [1], [-1], [low], [high], [low - 1], [high + 1],
                [0, 0], [1, 2], [2, 1], [low, high], [high, low],
                [low - 1, 0], [0, high + 1], [3, 1, 3, 2], list(range(24))]
    rng = random.Random(seed)
    inputs = [(values, "fixture") for values in fixtures]
    for _ in range(64):
        values = [rng.choice([low, high, 0, rng.randrange(-8, 9)])
                  for _ in range(rng.randrange(1, 25))]
        inputs.append((values, "generated"))
    if include_pre_misses:
        inputs.append(([], "pre-nonempty"))
    for index, (values, origin) in enumerate(inputs):
        if values:
            remaining, value = values[:-1], values[-1]
            correct = candidate(remaining, value)
            wrong_value = value + 1 if value < high else value - 1
            candidates = [(correct, "correct"),
                          (candidate(remaining, wrong_value), "wrong-return-value"),
                          (candidate(values, value), "unchanged-stack"),
                          (candidate(remaining + [0], value), "extra-element"),
                          (candidate([], value), "empty-stack"),
                          (candidate(remaining, low - 1), "value-below-range"),
                          (candidate(remaining, high + 1), "value-above-range")]
            if remaining:
                changed = remaining.copy()
                changed[0] += 1 if changed[0] < high else -1
                candidates.extend([(candidate(changed, value), "changed-element"),
                                   (candidate(remaining[1:], value), "lost-element"),
                                   (candidate(remaining[::-1], value), "reordered-prefix")])
        else:
            correct = None
            candidates = [(candidate([], 0), "pre-nonempty"),
                          (candidate([0], 0), "pre-nonempty-extra")]
        unique = {}
        for output, tag in candidates:
            key = json.dumps(output, sort_keys=True)
            unique.setdefault(key, (output, []))[1].append(tag)
        for number, (output, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "stack_pop", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"stack": list(map(str, values))},
                   "candidate": output, "correct": correct,
                   "expected_post": output == correct if values else None,
                   "tags": [origin, *tags]}


def machine_bounds(case, bounds):
    """List every element or returned value outside the selected scalar instance."""
    fields = [(f"input.stack[{i}]", int(value))
              for i, value in enumerate(case["input"]["stack"])]
    fields.extend((f"candidate.stack[{i}]", int(value))
                  for i, value in enumerate(case["candidate"]["stack"]))
    fields.append(("candidate.value", int(case["candidate"]["value"])))
    first, last = bounds["Int32"]
    return [{"field": path, "value": str(value), "type": "Int32",
             "first": str(first), "last": str(last)}
            for path, value in fields if not first <= value <= last]


def encode_spark(cases):
    """Frame each stack by length, retaining the order of every stored element."""
    lines = []
    for case in cases:
        initial = case["input"]["stack"]
        result = case["candidate"]["stack"]
        lines.extend([case["id"], str(len(initial)), *initial,
                      str(len(result)), *result, case["candidate"]["value"]])
    return "\n".join(lines) + ("\n" if lines else "")
