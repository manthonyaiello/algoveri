"""Generate natural powers and encode candidates for the unsigned contract judge."""

import random


TOTAL_PRECONDITION_ARMS = {"lean"}

DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for the base, exponent and candidate. "
                      "Only scalar values outside the observed U64 range are machine bounds. "
                      "A power above U64'Last with representable fields is a Pre difference: "
                      "SPARK follows Verus by requiring the mathematical power to fit U64. "
                      "Lean's input predicate is True for every natural input. "
                      "Exponents range from zero through 65.",
    "control": "The weakened control retains the original power-fit Pre and the "
               "zeroth-power Post, allowing arbitrary candidates for positive exponents.",
}


def smoke_cases():
    """Exercise power acceptance, both contract failures, malformed data and recovery."""
    valid = {"b": "2", "e": "3"}
    return [{"id": "smoke-accept", "input": valid, "candidate": "8"},
            {"id": "smoke-post", "input": valid, "candidate": "7"},
            {"id": "smoke-pre", "input": {"b": "2", "e": "64"}, "candidate": "0"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "8"},
            {"id": "smoke-ambient", "input": valid, "candidate": "8"}]


def generate(seed=167):
    """Yield eighty natural inputs with exact powers and nearby incorrect outputs."""
    high = 2**64 - 1
    fixtures = [(0, 0), (0, 1), (0, 64), (1, 0), (1, 64),
                (2, 63), (2, 64), (2, 65), (high, 0), (high, 1), (high, 2),
                (2**32 - 1, 2), (2**32, 2),
                (high + 1, 0), (high + 1, 1), (high + 1, 2)]
    inputs = [(b, e, "fixture") for b, e in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        b = rng.choice([0, 1, 2, 3, 10, 2**16, 2**32 - 1, 2**32,
                        high - 1, high, high + 1, rng.randrange(256)])
        e = rng.choice([0, 1, 2, 3, 63, 64, 65, rng.randrange(66)])
        inputs.append((b, e, "generated"))
    for index, (b, e, origin) in enumerate(inputs):
        correct = b**e
        candidates = [(correct, "exact-power"), (max(0, correct - 1), "one-below"),
                      (correct + 1, "one-above"), (0, "zero"), (1, "one"),
                      (high, "u64-last"), (high + 1, "above-u64")]
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "integer_exponential",
                   "id": f"i{index:03d}-c{number}", "input_index": index, "seed": seed,
                   "input": {"b": str(b), "e": str(e)}, "candidate": str(candidate),
                   "correct": str(correct), "expected_pre": True,
                   "tags": [origin, "power-overflow" if correct > high else "power-fits",
                            *tags, "correct" if candidate == correct else "wrong"]}


def machine_bounds(case, bounds):
    """List scalar representation exclusions using the compiler's observed U64 range."""
    first, last = bounds["U64"]
    fields = [("input.b", case["input"]["b"]), ("input.e", case["input"]["e"]),
              ("candidate", case["candidate"])]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= int(value) <= last]


def encode_spark(cases):
    """Frame each case as its identifier, base, exponent and candidate."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["b"], case["input"]["e"], case["candidate"]])
    return "\n".join(lines) + ("\n" if lines else "")
