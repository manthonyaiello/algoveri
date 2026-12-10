"""Generate bounded change problems, candidate counts and precondition near-misses."""

import random


DESCRIPTION = {
    "representation": "Lean coin/amount Nat maps to U64 and result Int maps to I64, following Verus. "
                      "List positions map to one-based SPARKlib vectors. Counts range from zero to amount. "
                      "The SPARK adapter enumerates those vectors, executes every applicable lower-bound "
                      "lemma contract, and supplies an exact-count witness to Witness_Counts. "
                      "generate(include_near_misses=True) enables Lean-invalid boundary inputs; "
                      "they are disabled pending the shared comparator update.",
    "control": "The weakened control retains witness attainment and impossibility, "
               "dropping only the lower bound on the reported number of coins.",
}


def minimum(coins, amount):
    """Compute an independent dynamic-programming oracle for valid inputs."""
    best = [0] + [amount + 1] * amount
    for value in range(1, amount + 1):
        best[value] = min((best[value - coin] + 1 for coin in coins if coin <= value),
                          default=amount + 1)
    return best[amount] if best[amount] <= amount else -1


def smoke_cases():
    """Exercise acceptance, each contract stage, malformed input and recovery."""
    cases = []
    for name, coins, amount, candidate in [
        ("accept", [1, 2], 2, "1"),
        ("post", [1, 2], 2, "2"),
        ("pre", [0], 0, "0"),
        ("malformed", [1], 0, "invalid"),
        ("after-malformed", [1], 0, "0"),
        ("ambient", [1], 0, "0"),
    ]:
        cases.append({"id": "smoke-" + name,
                      "input": {"coins": list(map(str, coins)), "amount": str(amount)},
                      "candidate": candidate})
    return cases


def generate(seed=177, include_near_misses=False):
    """Yield deterministic valid inputs and optionally each rejected boundary class."""
    fixtures = [([1], 0), ([1], 1), ([2], 1), ([2], 2), ([1, 2], 2),
                ([1, 2, 5], 7), ([2, 4], 7), ([2, 4], 8), ([3, 3], 6),
                ([1, 1, 1], 3), ([2, 3], 6), ([3, 4], 6), ([5, 7], 1),
                ([10000], 0), ([10000], 10000), ([1], 10000),
                ([1] * 100, 0), ([10000] * 100, 0),
                ([9999], 1), ([10000, 1], 2), ([3, 2, 1], 4),
                ([4, 6], 0), ([6, 4], 8), ([2, 2, 3], 5),
                ([1, 3, 4], 6), ([7], 8), ([8], 8), ([9], 8),
                ([4, 3], 8), ([2, 5], 7), ([5, 2], 7), ([3], 7)]
    inputs = [(coins, amount, "fixture", True) for coins, amount in fixtures]
    rng = random.Random(seed)
    for _ in range(48):
        coins = [rng.randint(1, 10) for _ in range(rng.randint(1, 3))]
        inputs.append((coins, rng.randrange(9), "generated", True))
    if include_near_misses:
        inputs.extend([
            ([], 0, "pre-empty", False),
            ([1] * 101, 0, "pre-length-101", False),
            ([1], 10001, "pre-amount-10001", False),
            ([0], 0, "pre-coin-zero", False),
            ([10001], 0, "pre-coin-10001", False),
            ([2**64], 0, "pre-coin-above-U64", False),
            ([1], 2**64, "pre-amount-above-U64", False),
        ])
    for index, (coins, amount, tag, accepted) in enumerate(inputs):
        correct = minimum(coins, amount) if accepted else 0
        candidates = sorted({correct, correct - 1, correct + 1, -2, -1, 0,
                             amount + 1, -(2**63), 2**63 - 1,
                             -(2**63) - 1, 2**63}) if accepted else [0]
        for candidate in candidates:
            tags = [tag]
            if accepted:
                tags.append("correct" if candidate == correct else "wrong")
                if candidate == -1:
                    tags.append("impossibility")
                elif candidate < correct:
                    tags.append("unattained-or-too-small")
                elif candidate > correct:
                    tags.append("nonminimal-or-unattained")
                if not -(2**63) <= candidate < 2**63:
                    tags.append("machine-bound-result")
            yield {"schema": 1, "problem": "coin_change",
                   "id": f"i{index:03d}-r{candidate}", "input_index": index,
                   "seed": seed,
                   "input": {"coins": list(map(str, coins)), "amount": str(amount)},
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": accepted, "tags": tags}


def machine_bounds(case, bounds):
    """List scalar representation exclusions using compiler-observed limits."""
    fields = [("input.amount", int(case["input"]["amount"]), "U64"),
              ("candidate", int(case["candidate"]), "I64")]
    fields.extend((f"input.coins[{i}]", int(value), "U64")
                  for i, value in enumerate(case["input"]["coins"]))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each case as ID, result, amount, vector length and denominations."""
    lines = []
    for case in cases:
        coins = case["input"]["coins"]
        lines.extend([case["id"], case["candidate"], case["input"]["amount"],
                      str(len(coins)), *coins])
    return "\n".join(lines) + ("\n" if lines else "")
