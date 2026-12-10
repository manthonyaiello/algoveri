"""Generate unsigned gcd candidates and encode exact-divisibility probes."""

import math
import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean UInt64 and SPARK U64 both range from 0 through 18446744073709551615. "
                      "Raw decimal inputs and candidates outside that range are listed as machine bounds. "
                      "The Lean wire decoder interprets every decimal modulo 2^64; bounds cases retain "
                      "that Lean decision and are excluded from contract comparisons. "
                      "All three input predicates are total on their unsigned domains.",
    "control": "Both arms execute Compute_Gcd and the two Witness_Factor contracts. "
               "The original arm additionally executes Lemma_Greatest with D equal to the "
               "Python gcd oracle and exact nonnegative input quotients. "
               "Common divisibility bounds the candidate above by D, so this single greatest-divisor "
               "probe suffices for the universal contract. The weakened control keeps common "
               "divisibility and the zero/positive result clause, dropping the greatest-divisor check.",
}


def smoke_cases():
    """Exercise acceptance, rejected outputs, malformed values, recovery and ambient isolation."""
    valid = {"a": "12", "b": "18"}
    return [{"id": "smoke-accept", "input": valid, "candidate": "6"},
            {"id": "smoke-post", "input": valid, "candidate": "5"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "6"},
            {"id": "smoke-ambient", "input": valid, "candidate": "6"}]


def generate(seed=165):
    """Yield eighty deterministic inputs with correct, near-miss and range-boundary candidates."""
    modulus = 2**64
    high = modulus - 1
    fixtures = [(0, 0), (0, 12), (12, 0), (12, 18), (17, 19), (8, 8),
                (high, high), (high, 0), (high, high - 1), (high, 3),
                (2**63, 2**62), (1, high), (-1, 12), (12, -1),
                (modulus, 12), (12, modulus)]
    rng = random.Random(seed)
    inputs = [(a, b, "fixture") for a, b in fixtures]
    for index in range(64):
        factor = rng.randrange(1, 65)
        if index % 4 == 0:
            a, b = rng.getrandbits(64), rng.getrandbits(64)
        else:
            a, b = factor * rng.randrange(65), factor * rng.randrange(65)
        inputs.append((a, b, "generated"))
    for index, (a, b, origin) in enumerate(inputs):
        correct = math.gcd(a % modulus, b % modulus)
        candidates = [(correct, "correct"), (0, "zero"), (1, "unit-divisor"),
                      (max(0, correct - 1), "predecessor"), (correct + 1, "successor"),
                      (a, "first-input"), (b, "second-input"),
                      (-1, "below-u64"), (modulus, "above-u64")]
        for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
            if correct % prime == 0 and correct // prime > 1:
                candidates.append((correct // prime, "proper-divisor"))
                break
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            accepted = candidate % modulus == correct
            yield {"schema": 1, "problem": "gcd", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"a": str(a), "b": str(b)},
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": True, "expected_post": accepted,
                   "tags": [origin, *tags, "accepted" if accepted else "rejected"]}


def machine_bounds(case, bounds):
    """List raw fields outside the native compiler's observed unsigned range."""
    fields = [("input.a", case["input"]["a"]), ("input.b", case["input"]["b"]),
              ("candidate", case["candidate"])]
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= int(value) <= last]


def encode_spark(cases):
    """Frame candidates, inputs and a greatest-divisor probe with exact quotients."""
    lines = []
    for case in cases:
        a, b = int(case["input"]["a"]), int(case["input"]["b"])
        divisor = math.gcd(a, b)
        lines.extend([case["id"], case["candidate"], str(a), str(b), str(divisor),
                      str(a // divisor if divisor else 0),
                      str(b // divisor if divisor else 0)])
    return "\n".join(lines) + ("\n" if lines else "")
