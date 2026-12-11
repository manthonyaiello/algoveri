"""Generate bounded unsigned powers and encode candidate results for Ada."""

import random


LAST = 2**64 - 1
"""Maximum value of the shared Lean UInt64 and SPARK U64 domain."""

DESCRIPTION = {
    "representation": "Lean UInt64 and SPARK U64 both range from 0 to 18446744073709551615, "
                      "following Verus. "
                      "The sample uses exponents 0 through 64 to bound the unchanged recursive "
                      "SPARK Spec_Pow evaluation. It includes 0^0 and U64 endpoints. "
                      "Sixteen additional input pairs exceed the power-fit bound, including "
                      "six powers equal to 2^64 and large bases squared, with three U64 "
                      "candidates each. All three arms compare their Pre decisions. "
                      "The two restatements are definitionally equal to the original contracts.",
    "control": "The weakened control preserves the power-fit precondition and accepts any U64 "
               "result, replacing exact power equality with the implied nonnegative bound.",
}
"""Portable descriptions of the sampled domain and deliberately weakened contract."""


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed input and recovery."""
    cases = []
    for name, b, e, candidate in [
            ("accept", 2, 3, "8"), ("post", 2, 3, "9"),
            ("pre", 2, 64, "0"), ("malformed", 2, 3, "invalid"),
            ("after-malformed", 2, 3, "8"), ("ambient", 2, 3, "8")]:
        cases.append({"id": "smoke-" + name, "input": {"b": str(b), "e": str(e)},
                      "candidate": candidate})
    return cases


def generate(seed=166):
    """Yield eighty valid power inputs and sixteen precondition boundary misses."""
    fixtures = [(0, 0), (0, 1), (0, 64), (1, 0), (1, 64), (LAST, 0),
                (LAST, 1), (2, 63), (2, 32), (2, 1), (3, 40), (10, 19),
                (2**32 - 1, 2), (2**32, 1), (2**63, 1), (7, 0)]
    rng = random.Random(seed)
    inputs = [(b, e, "fixture") for b, e in fixtures]
    while len(inputs) < 80:
        b = rng.choice([0, 1, 2, 3, 10, rng.randrange(2**64)])
        e = rng.randrange(65)
        if b**e <= LAST:
            inputs.append((b, e, "generated"))
    for index, (b, e, tag) in enumerate(inputs):
        correct = b**e
        candidates = sorted({correct, max(0, correct - 1), min(LAST, correct + 1),
                             0, 1, LAST})
        for candidate in candidates:
            yield {"schema": 1, "problem": "fast_exponential",
                   "id": f"i{index:03d}-r{candidate}", "input_index": index, "seed": seed,
                   "input": {"b": str(b), "e": str(e)}, "candidate": str(candidate),
                   "correct": str(correct),
                   "tags": [tag, "exact-power" if candidate == correct else "wrong-power"]}

    near_misses = [(2, 64), (4, 32), (16, 16), (256, 8), (65536, 4),
                   (2**32, 2), (2**32 + 1, 2), (LAST, 2), (LAST - 1, 2),
                   (2**63, 2), (3, 41), (10, 20), (4, 33), (16, 17),
                   (256, 9), (65536, 5)]
    for index, (b, e) in enumerate(near_misses, start=len(inputs)):
        for candidate in (0, 1, LAST):
            yield {"schema": 1, "problem": "fast_exponential",
                   "id": f"i{index:03d}-r{candidate}", "input_index": index, "seed": seed,
                   "input": {"b": str(b), "e": str(e)}, "candidate": str(candidate),
                   "expected_pre": False,
                   "tags": ["fixture", "pre-near-miss",
                            "one-past-bound" if b**e == LAST + 1 else "above-bound"]}


def machine_bounds(case, bounds):
    """List scalar exclusions against the native judge's observed U64 range."""
    fields = [("input.b", case["input"]["b"]), ("input.e", case["input"]["e"]),
              ("candidate", case["candidate"])]
    first, last = bounds["U64"]
    return [{"field": field, "value": value, "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= int(value) <= last]


def encode_spark(cases):
    """Frame each candidate, base and exponent as decimal lines after its ID."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["candidate"], case["input"]["b"], case["input"]["e"]])
    return "\n".join(lines) + ("\n" if lines else "")
