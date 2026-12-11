"""Generate finite cutting populations and encode candidate contract checks."""

import random


DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for rod length, prices and revenue; "
                      "price positions map from zero-based lists to one-based vectors. "
                      "Candidates above U64'Last exercise machine exclusions. "
                      "Precondition fixtures probe the price count, rod bound and "
                      "price bound, including price positions beyond the rod length. "
                      "Upper-bound checks enumerate positive compositions of the rod length.",
    "control": "The weakened control retains attainment and the original input "
               "predicate, dropping the upper-bound lemma over all strategies.",
}


def compositions(n):
    """Enumerate every positive ordered composition, including the empty strategy."""
    if n == 0:
        yield []
    else:
        for head in range(1, n + 1):
            for tail in compositions(n - head):
                yield [head, *tail]


def revenue(cuts, prices):
    """Evaluate the original price lookup for a valid positive composition."""
    return sum(prices[piece - 1] for piece in cuts)


def near_miss_inputs():
    """Violate each original precondition conjunct independently."""
    return [(1, [], "pre-price-count"),
            (1001, [0] * 1001, "pre-rod-bound"),
            (1, [10001], "pre-price-bound"),
            (1, [0, 10001], "pre-price-bound-extra"),
            (0, [10001], "pre-price-bound-zero-rod")]


def smoke_cases():
    """Exercise acceptance, both contract failures, decoding and recovery."""
    valid = {"n": "2", "prices": ["1", "3"]}
    return [{"id": name, "input": inp, "candidate": candidate}
            for name, inp, candidate in [
                ("smoke-accept", valid, "3"),
                ("smoke-post", valid, "2"),
                ("smoke-pre", {"n": "1", "prices": []}, "0"),
                ("smoke-malformed", valid, "invalid"),
                ("smoke-after-malformed", valid, "3"),
                ("smoke-ambient", valid, "3")]]


def generate(seed=176, include_pre_near_misses=True):
    """Yield eighty valid inputs and five independent precondition near-misses."""
    high = 2**64 - 1
    fixtures = [(0, []), (0, [10000]), (1, [0]), (1, [10000]),
                (2, [1, 3]), (2, [3, 1]), (3, [2, 4, 6]),
                (4, [1, 5, 8, 9]), (4, [0, 0, 0, 0]),
                (5, [2, 5, 7, 8, 10]), (6, [1, 0, 0, 0, 0, 10000]),
                (7, [10000] * 7), (8, [0] * 8),
                (8, [1, 5, 8, 9, 10, 17, 17, 20]),
                (1, [1, 10000]), (3, [0, 1, 0, 10000])]
    inputs = [(n, prices, "fixture") for n, prices in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        n = rng.randrange(9)
        prices = [rng.choice([0, 1, 10000, rng.randrange(101)])
                  for _ in range(n + rng.randrange(3))]
        inputs.append((n, prices, "generated"))
    for index, (n, prices, tag) in enumerate(inputs):
        attainable = {revenue(cuts, prices) for cuts in compositions(n)}
        correct = max(attainable)
        candidates = {correct, max(0, correct - 1), correct + 1,
                      min(attainable), 0, high, high + 1}
        for number, candidate in enumerate(sorted(candidates)):
            tags = [tag]
            if candidate == correct:
                tags.append("correct")
            else:
                if candidate < correct:
                    tags.append("upper-bound")
                if candidate in attainable:
                    tags.append("attainable-but-suboptimal")
                else:
                    tags.extend(["attainment", "unattainable"])
            yield {"schema": 1, "problem": "rod_cutting", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"n": str(n), "prices": list(map(str, prices))},
                   "candidate": str(candidate), "correct": str(correct), "tags": tags}
    if include_pre_near_misses:
        for index, (n, prices, tag) in enumerate(near_miss_inputs(), len(inputs)):
            yield {"schema": 1, "problem": "rod_cutting", "id": f"i{index:03d}-pre",
                   "input_index": index, "seed": seed,
                   "input": {"n": str(n), "prices": list(map(str, prices))},
                   "candidate": "0", "correct": "0", "expected_pre": False,
                   "tags": [tag, "pre-rejected"]}


def machine_bounds(case, bounds):
    """List every excluded scalar using the native compiler's observed bounds."""
    fields = [("input.n", int(case["input"]["n"])),
              ("candidate", int(case["candidate"]))]
    fields.extend((f"input.prices[{i}]", int(value))
                  for i, value in enumerate(case["input"]["prices"]))
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(bounds["U64"][0]), "last": str(bounds["U64"][1])}
            for field, value in fields if not bounds["U64"][0] <= value <= bounds["U64"][1]]


def encode_spark(cases):
    """Frame inputs and an equality witness for the original existential contract."""
    lines = []
    for case in cases:
        n = int(case["input"]["n"])
        prices = case["input"]["prices"]
        witness = []
        if n <= 8 and len(prices) >= n and case["candidate"].isdecimal():
            values = list(map(int, prices))
            witness = next((cuts for cuts in compositions(n)
                            if revenue(cuts, values) == int(case["candidate"])), [])
        lines.extend([case["id"], case["candidate"], str(n), str(len(prices)), *prices,
                      str(len(witness)), *map(str, witness)])
    return "\n".join(lines) + ("\n" if lines else "")
