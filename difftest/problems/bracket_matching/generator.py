"""Generate byte sequences and Boolean candidates for parenthesis contracts."""

import random


DESCRIPTION = {
    "representation": "Lean UInt8 and SPARK U8 both range from 0 through 255, following "
                      "Verus u8; every Lean byte has a SPARK representation. Boolean candidates "
                      "share the same two values. Explicit bytes "
                      "are followed by zeros neutral bytes; both judges expand the full sequence. "
                      "The shared length precondition is at most 1000000 bytes. The accepted "
                      "length endpoint has one opening parenthesis and a neutral suffix, "
                      "giving nonzero final balance and short-circuiting prefix enumeration.",
    "control": "The weakened control retains the length precondition and compares the "
               "candidate with zero final balance, dropping nonnegative prefix balances.",
}


def matched(values):
    """Compute matching independently by a running balance over explicit bytes."""
    balance = 0
    nonnegative = True
    for value in values:
        balance += (value == 40) - (value == 41)
        nonnegative = nonnegative and balance >= 0
    return balance == 0 and nonnegative


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed values and recovery."""
    valid = {"bytes": ["40", "41"], "zeros": "0"}
    return [{"id": "smoke-accept", "input": valid, "candidate": True},
            {"id": "smoke-post", "input": valid, "candidate": False},
            {"id": "smoke-pre", "input": {"bytes": [], "zeros": "1000001"},
             "candidate": True},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": True},
            {"id": "smoke-ambient", "input": valid, "candidate": True}]


def generate(seed=185):
    """Yield 128 deterministic inputs with both Boolean candidates and length near misses."""
    fixtures = [([], 0), ([40], 0), ([41], 0), ([40, 41], 0), ([41, 40], 0),
                ([40, 40, 41, 41], 0), ([40, 41, 40, 41], 0),
                ([40, 41, 41, 40], 0), ([41, 40, 40, 41], 0),
                ([40, 40, 41], 0), ([40, 41, 41], 0),
                ([0, 255, 39, 42, 91, 93, 123, 125], 0),
                ([0, 40, 255, 41, 0], 0), ([255, 41, 0, 40], 0),
                (list(range(256)), 0), (list(reversed(range(256))), 0),
                ([40] * 16 + [41] * 16, 0), ([41] * 16 + [40] * 16, 0),
                ([40, 41] * 16, 0), ([41, 40] * 16, 0),
                ([], 1), ([40, 41], 32), ([41, 40], 32), ([40], 999999),
                ([], 1000001), ([], 1000002)]
    rng = random.Random(seed)
    inputs = [(values, zeros, "fixture") for values, zeros in fixtures]
    while len(inputs) < 128:
        size = rng.randrange(33)
        mode = len(inputs) % 4
        if mode == 0:
            values = [40, 41] * (size // 2)
        elif mode == 1:
            pairs = size // 2
            values = [40] * pairs + [41] * pairs
        else:
            values = [rng.choice([40, 41, rng.randrange(256)]) for _ in range(size)]
        inputs.append((values, rng.randrange(5), "generated"))
    for index, (values, zeros, origin) in enumerate(inputs):
        valid = len(values) + zeros <= 1000000
        correct = matched(values)
        balance = sum((value == 40) - (value == 41) for value in values)
        category = "matched" if correct else "prefix" if balance == 0 else "final-balance"
        for candidate in (False, True):
            yield {"schema": 1, "problem": "bracket_matching",
                   "id": f"i{index:03d}-b{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"bytes": list(map(str, values)), "zeros": str(zeros)},
                   "candidate": candidate, "correct": correct, "expected_pre": valid,
                   "expected_post": candidate == correct,
                   "tags": [origin, category, "valid-pre" if valid else "length-near-miss",
                            "correct" if candidate == correct else "wrong"]}


def machine_bounds(case, bounds):
    """List byte or sequence-index values beyond the compiler's observed ranges."""
    values = case["input"]["bytes"]
    fields = [(f"input.bytes[{i}]", int(value), "U8") for i, value in enumerate(values)]
    fields.append(("input.length", len(values) + int(case["input"]["zeros"]), "Natural"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame candidate, explicit byte count, neutral suffix length and explicit bytes."""
    lines = []
    for case in cases:
        values = case["input"]["bytes"]
        candidate = case["candidate"]
        lines.extend([case["id"], str(candidate), str(len(values)),
                      case["input"]["zeros"], *values])
    return "\n".join(lines) + ("\n" if lines else "")
