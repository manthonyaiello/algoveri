"""Generate polynomial candidates and encode vectors for the native judge."""

import random


DESCRIPTION = {
    "representation": "Lean List Int coefficients map to one-based SPARKlib I64 vectors. "
                      "I64 and Natural limits are observed from the compiler; exclusions "
                      "follow Verus and are listed separately. Output coefficients are checked "
                      "against the original postcondition's finite convolution fold. "
                      "Combined-length fixtures include 500+500 and 500+501 coefficients. "
                      "Precondition near-misses cover empty inputs, the combined-length bound, "
                      "each coefficient bound and wider input integers.",
    "control": "The weakened control checks the original precondition and output length.",
}


def convolution(a, b):
    """Compute coefficients independently using pairwise product accumulation."""
    result = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed data and recovery."""
    valid = {"a": ["2", "-1"], "b": ["3", "4"]}
    correct = ["6", "5", "-4"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["6", "6", "-4"]},
            {"id": "smoke-pre", "input": {"a": [], "b": ["1"]}, "candidate": []},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=187, include_pre_misses=True):
    """Yield valid polynomial inputs and switchable precondition near-misses."""
    limit = 1_000_000
    inputs = [([0], [0], "zero"), ([1], [1], "unit"), ([-1], [1], "negative"),
              ([2, -1], [3, 4], "mixed"), ([limit], [limit], "upper-bound"),
              ([-limit], [-limit], "lower-bound"), ([limit], [-limit], "signed-bound"),
              ([limit, -limit], [limit, limit], "cancellation"),
              ([0, 0, 1], [0, 0, 1], "leading-zero"),
              ([1, 0, 0], [1, 0, 0], "trailing-zero"),
              ([1], [1, 2, 3, 4], "left-singleton"),
              ([1, 2, 3, 4], [1], "right-singleton"),
              ([0] * 999, [0], "length-bound"),
              ([limit] * 8, [limit] * 8, "accumulation-upper"),
              ([-limit] * 8, [limit] * 8, "accumulation-lower"),
              ([1, -1] * 4, [1, -1] * 4, "alternating")]
    rng = random.Random(seed)
    for _ in range(64):
        inputs.append(([rng.choice([-limit, limit, -1, 0, 1, rng.randint(-limit, limit)])
                        for _ in range(rng.randint(1, 8))],
                       [rng.choice([-limit, limit, -1, 0, 1, rng.randint(-limit, limit)])
                        for _ in range(rng.randint(1, 8))], "generated"))
    if include_pre_misses:
        inputs.extend([([], [1], "pre-a-empty"), ([1], [], "pre-b-empty"),
                       ([0] * 1000, [0], "pre-length")])
        for side in ("a", "b"):
            for value in (-limit - 1, limit + 1, -(2**63) - 1, 2**63):
                inputs.append(([value] if side == "a" else [1],
                               [value] if side == "b" else [1], "pre-" + side + "-coefficient"))
    inputs.append(([0] * 500, [0] * 500, "balanced-length-bound"))
    if include_pre_misses:
        inputs.append(([0] * 500, [0] * 501, "pre-balanced-length"))
    for index, (a, b, origin) in enumerate(inputs):
        correct = convolution(a, b)
        candidates = [(correct, "correct"), (correct[:-1], "length-short"),
                      (correct + [0], "length-long")]
        for position in sorted({0, len(correct) // 2, len(correct) - 1}):
            if position >= 0 and correct:
                wrong = correct.copy()
                wrong[position] += 1
                candidates.append((wrong, "coefficient-" + str(position)))
        for value in (-(2**63) - 1, 2**63):
            wrong = correct.copy() or [0]
            wrong[0] = value
            candidates.append((wrong, "candidate-outside-i64"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(tuple(candidate), []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "polymul_naive", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "expected_pre": not origin.startswith("pre-"),
                   "input": {"a": list(map(str, a)), "b": list(map(str, b))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "tags": [origin, *tags]}


def machine_bounds(case, bounds):
    """List excluded coefficient values and vector lengths at their JSON paths."""
    vectors = [("input.a", case["input"]["a"]), ("input.b", case["input"]["b"]),
               ("candidate", case["candidate"])]
    fields = []
    for path, values in vectors:
        fields.append((path + ".length", len(values), "Natural"))
        fields.extend((f"{path}[{i}]", int(value), "I64") for i, value in enumerate(values))
    return [{"field": path, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for path, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each case as its ID followed by three length-prefixed vectors."""
    lines = []
    for case in cases:
        lines.append(case["id"])
        for values in (case["input"]["a"], case["input"]["b"], case["candidate"]):
            lines.extend([str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
