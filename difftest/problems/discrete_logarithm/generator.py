"""Generate least-exponent candidates with bounded finite decisions."""

import random


TOTAL_PRECONDITION_ARMS = set()


DESCRIPTION = {
    "representation": "Lean inputs and present outputs already use UInt64, matching Verus u64 "
                      "and SPARK U64 (0 through 18446744073709551615). None is JSON null; "
                      "Some x is a decimal string. Moduli through 31 support exhaustive "
                      "absence checks and candidates at and above the exponent bound. "
                      "Fixtures include U64 endpoints for G and H and rejected moduli 0 and 1.",
    "control": "The weakened control keeps P > 1, the modular equation, the exponent bound "
               "and the None branch, dropping only the Some branch's least-exponent clause.",
}


def smoke_cases():
    """Exercise both rejection paths, malformed candidates, recovery and ambient isolation."""
    valid = {"g": "2", "h": "2", "p": "5"}
    return [{"id": "smoke-accept", "input": valid, "candidate": "1"},
            {"id": "smoke-post", "input": valid, "candidate": "0"},
            {"id": "smoke-pre", "input": {"g": "2", "h": "2", "p": "1"},
             "candidate": "0"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "1"},
            {"id": "smoke-ambient", "input": valid, "candidate": "1"}]


def generate(seed=168):
    """Yield eighty inputs covering both Pre verdicts and each Post conjunct."""
    high = 2**64 - 1
    fixtures = [(0, 0, 2), (0, 1, 2), (1, 1, 2), (1, 0, 2),
                (2, 3, 4), (2, 4, 5), (2, 3, 5), (2, 1, 5),
                (5, 0, 5), (5, 6, 5), (high, high, 17), (high, 1, 16),
                (0, high, 7), (high, 0, 2), (2, 2, 19), (1, 1, 31),
                (1, 0, 19), (0, 2, 31), (2, 2, 0), (2, 2, 1)]
    rng = random.Random(seed)
    inputs = [(g, h, p, "fixture") for g, h, p in fixtures]
    for _ in range(60):
        p = rng.randrange(2, 18)
        g = rng.choice([0, 1, p, p - 1, high, rng.randrange(64)])
        h = rng.choice([0, 1, p, high, rng.randrange(64), pow(g, rng.randrange(p), p)])
        inputs.append((g, h, p, "generated"))
    for index, (g, h, p, origin) in enumerate(inputs):
        accepted_pre = p > 1
        roots = [x for x in range(p) if pow(g, x, p) == h % p] if accepted_pre else []
        correct = str(roots[0]) if roots else None
        if accepted_pre:
            exponents = {0, 1, p - 1, p, p + 1}
            if roots:
                exponents.update([max(0, roots[0] - 1), roots[0], roots[0] + 1, roots[-1]])
            candidates = [None, *map(str, sorted(exponents))]
        else:
            candidates = [None, "0", "1"]
        for number, candidate in enumerate(candidates):
            tags = [origin]
            if not accepted_pre:
                tags.append("precondition-modulus-failure")
            elif candidate is None:
                tags.append("absence" if correct is None else "false-absence")
            else:
                x = int(candidate)
                if pow(g, x, p) != h % p:
                    tags.append("equation-failure")
                if x >= p:
                    tags.append("exponent-bound-failure")
                if roots and x > roots[0] and x < p and pow(g, x, p) == h % p:
                    tags.append("minimality-only-failure")
            if accepted_pre:
                tags.append("correct" if candidate == correct else "wrong")
                if p > 17:
                    tags.append("large-modulus")
            yield {"schema": 1, "problem": "discrete_logarithm", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"g": str(g), "h": str(h), "p": str(p)},
                   "candidate": candidate, "correct": correct, "expected_pre": accepted_pre,
                   "tags": tags}


def machine_bounds(case, bounds):
    """List scalar representation exclusions using compiler-observed limits."""
    fields = [("input." + name, int(case["input"][name])) for name in ("g", "h", "p")]
    if case["candidate"] is not None:
        fields.append(("candidate", int(case["candidate"])))
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= value <= last]


def encode_spark(cases):
    """Frame scalar inputs followed by an optional candidate for each native invocation."""
    lines = []
    for case in cases:
        candidate = case["candidate"]
        lines.extend([case["id"], *(case["input"][name] for name in ("g", "h", "p")),
                      "False" if candidate is None else "True"])
        if candidate is not None:
            lines.append(candidate)
    return "\n".join(lines) + ("\n" if lines else "")
