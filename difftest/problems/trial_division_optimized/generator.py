"""Generate natural inputs and Boolean candidates for primality contracts."""

import math
import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean accepts every natural-number input. SPARK represents N as U64 "
                      "and the candidate as Boolean. U64 bounds follow Verus and are listed "
                      "as representation exclusions. Both Boolean candidates accompany every "
                      "input. Small-divisor guards precede the equivalent finite Lean range check.",
    "control": "The weakened control requires N > 1 only when its candidate is true, "
               "retaining the lower primality bound while allowing either Boolean for N > 1.",
}


def is_prime(n):
    """Compute the unique correct Boolean by trial division through the integer square root."""
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def smoke_cases():
    """Exercise acceptance, Post rejection, malformed decoding, recovery and ambient isolation."""
    return [{"id": "smoke-accept", "input": {"n": "7"}, "candidate": True},
            {"id": "smoke-post", "input": {"n": "49"}, "candidate": True},
            {"id": "smoke-malformed", "input": {"n": "7"}, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": {"n": "0"}, "candidate": False},
            {"id": "smoke-ambient", "input": {"n": "2"}, "candidate": True}]


def generate(seed=170):
    """Yield deterministic total-domain inputs with correct and flipped Boolean outputs."""
    last = 2**64 - 1
    fixtures = [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 25, 29, 49, 97, 121,
                169, 289, 361, 529, 561, 997, 1024, 2047, 4093, 4096,
                last - 1, last, last + 1, last + 3, 2**128, 2**256]
    rng = random.Random(seed)
    inputs = fixtures + [rng.randrange(4097) for _ in range(96)]
    for index, n in enumerate(inputs):
        correct = is_prime(n)
        for candidate in (False, True):
            tags = ["fixture" if index < len(fixtures) else "generated",
                    "correct" if candidate == correct else "flipped-boolean"]
            if n < 2:
                tags.append("lower-bound")
            elif n <= 4096 and math.isqrt(n)**2 == n:
                tags.append("square")
            elif not correct:
                tags.append("proper-divisor")
            if n > last:
                tags.append("above-u64")
            yield {"schema": 1, "problem": "trial_division_optimized",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"n": str(n)}, "candidate": candidate,
                   "correct": correct, "tags": tags}


def machine_bounds(case, bounds):
    """List input naturals outside the compiler-observed unsigned range."""
    value = int(case["input"]["n"])
    first, last = bounds["U64"]
    return ([] if first <= value <= last else
            [{"field": "input.n", "value": str(value), "type": "U64",
              "first": str(first), "last": str(last)}])


def encode_spark(cases):
    """Encode each candidate as an Ada Boolean followed by the input natural."""
    return "".join(case["id"] + "\n" + str(case["candidate"]).lower() + "\n" +
                   case["input"]["n"] + "\n" for case in cases)
