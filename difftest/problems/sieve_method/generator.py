"""Generate bounded sieve intervals and candidate primality flags."""

import random


DESCRIPTION = {
    "representation": "Lean index i maps to SPARKlib vector index i + 1. "
                      "Lean Nat n maps to Usize (Verus usize); Boolean flags map directly. "
                      "Every Lean-valid n is at most 100000 and fits Usize. "
                      "Seed 171 samples 80 intervals with n at most 128, then probes 99999, 100000, "
                      "100001, 100002 and the Usize upper boundary. Boundary probes have at most one flag, "
                      "so Pre rejection or the leading length check keeps decisions small.",
    "control": "The weakened control checks n <= 100000 and exact result length.",
}


def flags(n):
    """Compute the unique output using composite marking by a sieve."""
    result = [True] * n
    for i in range(min(2, n)):
        result[i] = False
    for divisor in range(2, n):
        if result[divisor]:
            for multiple in range(divisor * divisor, n, divisor):
                result[multiple] = False
    return result


def smoke_cases():
    """Exercise both contract phases, malformed flags and subsequent recovery."""
    valid = {"input": {"n": "4"}, "candidate": [False, False, True, True]}
    return [{"id": "smoke-accept", **valid},
            {"id": "smoke-post", "input": {"n": "4"}, "candidate": [False] * 4},
            {"id": "smoke-pre", "input": {"n": "100001"}, "candidate": []},
            {"id": "smoke-malformed", "input": {"n": "4"}, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", **valid},
            {"id": "smoke-ambient", **valid}]


def generate(seed=171):
    """Yield small valid intervals plus cheap contract and representation boundary probes."""
    rng = random.Random(seed)
    fixtures = [0, 1, 2, 3, 4, 5, 6, 9, 10, 16, 25, 32, 49, 64, 121, 128]
    inputs = fixtures + [rng.randrange(129) for _ in range(64)]
    for index, n in enumerate(inputs):
        correct = flags(n)
        candidates = {}

        def add(candidate, tag):
            """Combine coverage tags for identical Boolean vectors."""
            candidates.setdefault(tuple(candidate), []).append(tag)

        add(correct, "correct")
        add(correct + [False], "length-long")
        if n:
            add(correct[:-1], "length-short")
        for kind, positions in [
                ("zero-flag", [0] if n > 0 else []),
                ("one-flag", [1] if n > 1 else []),
                ("prime-flag", [i for i in range(n) if correct[i]]),
                ("composite-flag", [i for i in range(2, n) if not correct[i]])]:
            if positions:
                candidate = correct.copy()
                position = rng.choice(positions)
                candidate[position] = not candidate[position]
                add(candidate, kind)
        add([False] * n, "all-false")
        add([True] * n, "all-true")
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "sieve_method", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"n": str(n)},
                   "candidate": list(candidate), "correct": correct,
                   "tags": ["fixture" if index < len(fixtures) else "generated", *tags]}
    boundaries = [99999, 100000, 100001, 100002, 2**64 - 1, 2**64, 2**64 + 1]
    for index, n in enumerate(boundaries, start=len(inputs)):
        tags = ["fixture", "boundary",
                "length-short" if n <= 100000 else "pre-reject"]
        if n >= 2**64:
            tags.append("machine-bound")
        for number, candidate in enumerate([[], [False]]):
            yield {"schema": 1, "problem": "sieve_method", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"n": str(n)},
                   "candidate": candidate, "correct": None,
                   "expected_pre": n <= 100000,
                   "expected_post": False if n <= 100000 else None,
                   "tags": tags.copy()}


def machine_bounds(case, bounds):
    """List interval and vector-length values outside observed scalar ranges."""
    fields = [("input.n", int(case["input"]["n"]), "Usize"),
              ("candidate.length", len(case["candidate"]), "Natural")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Encode each case as ID, interval bound, length and Boolean lines."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["n"], str(len(case["candidate"]))])
        lines.extend("TRUE" if value is True else "FALSE" if value is False else str(value)
                     for value in case["candidate"])
    return "\n".join(lines) + ("\n" if lines else "")
