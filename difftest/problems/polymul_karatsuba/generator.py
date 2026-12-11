"""Generate deterministic polynomial candidates and frame the native judge input."""

import random


DESCRIPTION = {
    "representation": "Lean List Int coefficients map to one-based vectors of I64, "
                      "following Verus i64. Candidate coefficients outside I64 are "
                      "listed separately. Valid input coefficients are already bounded "
                      "by one million. Lengths use Natural. Accepted length pairs include "
                      "256+256; rejected pairs include 512+512, 500+500 and 500+501. "
                      "Precondition near-misses cover empty inputs, the combined-length bound, "
                      "both power constraints, equal lengths, each coefficient bound and "
                      "wider input integers.",
    "control": "The weakened control checks the original precondition and output length.",
}


def convolution(a, b):
    """Compute ascending-degree integer product coefficients."""
    result = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def smoke_cases():
    """Exercise both contracts, malformed input, recovery and ambient isolation."""
    cases = []
    for name, a, b, candidate in [
        ("accept", [2], [3], [6]), ("post", [2], [3], [7]),
        ("pre", [], [3], []), ("malformed", [2], [3], ["invalid"]),
        ("after-malformed", [2], [3], [6]), ("ambient", [2], [3], [6]),
    ]:
        cases.append({"id": "smoke-" + name,
                      "input": {"a": list(map(str, a)), "b": list(map(str, b))},
                      "candidate": list(map(str, candidate))})
    return cases


def near_misses():
    """Cover every input conjunct, including redundant positivity constraints."""
    return [([], [0], "a-empty"), ([0], [], "b-empty"),
            ([0] * 512, [0] * 512, "length-sum"),
            ([0] * 3, [0] * 3, "a-and-b-power"),
            ([0] * 3, [0] * 4, "a-power"),
            ([0] * 4, [0] * 3, "b-power"),
            ([0], [0, 0], "equal-length"),
            ([-1000001], [0], "a-lower"), ([1000001], [0], "a-upper"),
            ([0], [-1000001], "b-lower"), ([0], [1000001], "b-upper"),
            ([-2**63 - 1], [0], "a-outside-i64"),
            ([0], [2**63], "b-outside-i64"),
            ([2**63], [0], "a-above-i64"),
            ([0], [-2**63 - 1], "b-below-i64"),
            ([0] * 500, [0] * 500, "balanced-nonpower"),
            ([0] * 500, [0] * 501, "balanced-length-sum")]


def generate(seed=188, include_near_misses=True):
    """Yield polynomial inputs and switchable precondition near-misses."""
    fixtures = [([0], [0]), ([1], [1]), ([-1], [1]), ([2], [3]),
                ([1000000], [1000000]), ([-1000000], [1000000]),
                ([-1000000], [-1000000]), ([1, 0], [0, 1]),
                ([1, 1], [1, -1]), ([0, 0], [0, 0]),
                ([1000000] * 4, [-1000000] * 4),
                ([1, -1] * 4, [-1, 1] * 4),
                ([0] * 8, [1] * 8), ([1] * 16, [1] * 16),
                ([0] * 256, [0] * 256), ([1] + [0] * 31, [0] * 31 + [1])]
    inputs = [(a, b, "fixture", True) for a, b in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        size = rng.choice([1, 2, 4, 8])
        a, b = [[rng.choice([-1000000, 1000000, -1, 0, 1, rng.randint(-100, 100)])
                 for _ in range(size)] for _ in range(2)]
        inputs.append((a, b, "generated", True))
    if include_near_misses:
        inputs.extend((a, b, tag, False) for a, b, tag in near_misses())
    inputs.append(([1000000] * 256, [-1000000] * 256, "balanced-max-size", True))
    for index, (a, b, tag, valid) in enumerate(inputs):
        correct = convolution(a, b)
        candidates = [(correct, "correct"), ([], "empty"),
                      (correct[:-1], "short"), (correct + [0], "long")]
        if valid:
            for position, label in [(0, "first"), (len(correct) // 2, "middle"),
                                    (len(correct) - 1, "last")]:
                changed = correct.copy()
                changed[position] += 1
                candidates.append((changed, label + "-coefficient"))
            for value in [-2**63, 2**63 - 1, -2**63 - 1, 2**63]:
                candidates.append(([value] + correct[1:], "coefficient-bound"))
        unique = {}
        for candidate, label in candidates:
            unique.setdefault(tuple(candidate), []).append(label)
        for ordinal, (candidate, labels) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "polymul_karatsuba",
                   "id": f"i{index:03d}-c{ordinal:02d}", "input_index": index,
                   "seed": seed, "input": {"a": list(map(str, a)), "b": list(map(str, b))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_pre": valid, "expected_post": list(candidate) == correct,
                   "tags": [tag, *labels]}


def machine_bounds(case, bounds):
    """List each coefficient or length outside the compiler-observed type range."""
    fields = []
    for name, values in [("input.a", case["input"]["a"]),
                         ("input.b", case["input"]["b"]), ("candidate", case["candidate"])]:
        fields.append((name + ".length", len(values), "Natural"))
        fields.extend((f"{name}[{i}]", int(value), "I64") for i, value in enumerate(values))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each vector with its length, preserving ascending coefficient order."""
    lines = []
    for case in cases:
        lines.append(case["id"])
        for values in [case["input"]["a"], case["input"]["b"], case["candidate"]]:
            lines.extend([str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
