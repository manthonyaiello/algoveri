"""Generate FIFO append candidates for the integer instantiation of both queues."""

import json
import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}


DESCRIPTION = {
    "representation": "Both originals are generic; the native judge instantiates Element_Type "
                      "with Interfaces.Integer_32 and the Lean judge uses Int. Equivalence proofs retain "
                      "arbitrary T. Element values outside the compiler-observed Integer_32 "
                      "range are listed as representation exclusions. Input validity is True.",
    "control": "The weakened control retains queue validity and output length, "
               "dropping equality with the FIFO append sequence.",
}


def smoke_cases():
    """Exercise acceptance, append rejection, total validity, decoding and recovery."""
    valid = {"queue": ["1", "2"], "v": "3"}
    correct = ["1", "2", "3"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["3", "1", "2"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=197):
    """Yield sixty-four total-precondition inputs with correct and targeted wrong lists."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [([], 0), ([], low), ([], high), ([0], 0), ([0], 1),
                ([1, 2, 3], 4), ([3, 2, 1], 0), ([1, 1, 1], 1),
                ([-1, 0, -1, 0], -1), ([low, high], high), ([high, low], low),
                ([low - 1], 0), ([high + 1], 0), ([], low - 1), ([], high + 1),
                (list(range(32)), 32)]
    rng = random.Random(seed)
    inputs = [(values, value, "fixture") for values, value in fixtures]
    for _ in range(48):
        values = [rng.choice([low, high, -1, 0, 1, rng.randrange(-100, 101)])
                  for _ in range(rng.randrange(17))]
        value = rng.choice([low, high, -1, 0, 1, rng.randrange(-100, 101)])
        inputs.append((values, value, "generated"))
    for index, (values, value, origin) in enumerate(inputs):
        correct = values + [value]
        replacement = 1 if value == 0 else 0
        candidates = [(correct, "append"), (values, "missing-append"),
                      ([value] + values, "prepend"), (correct[::-1], "reverse"),
                      (values + [replacement], "wrong-value"),
                      (values + [value, value], "extra-append"), ([], "empty"),
                      (values + [high + 1], "candidate-above-range"),
                      (values + [low - 1], "candidate-below-range")]
        if values:
            candidates.extend([(values[1:] + [value], "lost-front"),
                               ([values[0] + 1] + values[1:] + [value], "changed-prefix")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "queue_enqueue", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"queue": list(map(str, values)), "v": str(value)},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "tags": [origin, "correct"] if candidate == correct else [origin, *tags, "wrong"]}


def machine_bounds(case, bounds):
    """Identify each input and candidate element beyond the native element range."""
    fields = [("input.v", int(case["input"]["v"]), "Integer_32")]
    for path, values in [("input.queue", case["input"]["queue"]), ("candidate", case["candidate"])]:
        fields.extend((f"{path}[{index}]", int(value), "Integer_32")
                      for index, value in enumerate(values))
    return [{"field": path, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for path, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each input queue and candidate list with their separate lengths."""
    lines = []
    for case in cases:
        values, candidate = case["input"]["queue"], case["candidate"]
        lines.extend([case["id"], case["input"]["v"], str(len(values)), *values,
                      str(len(candidate)), *candidate])
    return "\n".join(lines) + ("\n" if lines else "")
