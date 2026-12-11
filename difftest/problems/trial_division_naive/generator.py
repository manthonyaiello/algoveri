"""Generate natural-number inputs and Boolean primality candidates."""

from math import isqrt
import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean Nat maps to U64 and the Boolean result maps directly to Ada Boolean. "
                      "U64 bounds follow Verus and are listed separately. "
                      "All three input predicates are total on their domains. "
                      "The Lean decision checks divisors two and three before the finite divisor range.",
    "control": "The weakened control requires only that a true candidate has n > 1. "
               "It accepts composite true candidates and prime false candidates.",
}


def is_prime(n):
    """Compute the generation oracle by trial division through the integer square root."""
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def smoke_cases():
    """Exercise acceptance, Post rejection, malformed input, recovery and ambient isolation."""
    return [
        {"id": "smoke-accept", "input": {"n": "7"}, "candidate": True},
        {"id": "smoke-post", "input": {"n": "9"}, "candidate": True},
        {"id": "smoke-malformed", "input": {"n": "invalid"}, "candidate": True},
        {"id": "smoke-after-malformed", "input": {"n": "0"}, "candidate": False},
        {"id": "smoke-ambient", "input": {"n": "2"}, "candidate": True},
    ]


def generate(seed=169):
    """Pair each deterministic Lean-valid input with both possible Boolean outputs."""
    last = 2**64 - 1
    fixtures = list(range(20)) + [25, 49, 121, 169, 221, 341, 561, 997,
                                 last - 1, last, last + 1, last + 3]
    rng = random.Random(seed)
    inputs = [(n, "fixture") for n in fixtures]
    inputs.extend((n, "generated") for n in rng.sample(range(20, 2049), 96))
    for index, (n, source) in enumerate(inputs):
        correct = is_prime(n)
        for candidate in (False, True):
            tags = [source, "prime" if correct else "composite-or-small",
                    "correct" if candidate == correct else "wrong",
                    "true-candidate" if candidate else "false-candidate"]
            if n < 2:
                tags.append("below-prime-threshold")
            if n > 3 and n % 2 and n % 3:
                tags.append("full-divisor-check")
            yield {"schema": 1, "problem": "trial_division_naive",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"n": str(n)}, "candidate": candidate,
                   "correct": correct, "expected_pre": True, "tags": tags}


def machine_bounds(case, bounds):
    """List natural-number inputs outside the compiler-observed unsigned range."""
    value = int(case["input"]["n"])
    first, last = bounds["U64"]
    return ([] if first <= value <= last else
            [{"field": "input.n", "value": str(value), "type": "U64",
              "first": str(first), "last": str(last)}])


def encode_spark(cases):
    """Frame each case as its identifier, Boolean candidate and decimal input."""
    lines = []
    for case in cases:
        lines.extend([case["id"], str(case["candidate"]).lower(), case["input"]["n"]])
    return "\n".join(lines) + ("\n" if lines else "")
