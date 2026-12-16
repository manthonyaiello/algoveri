"""Generate bounded change problems, candidate counts and precondition near-misses."""

import random


DESCRIPTION = {
    "representation": "Lean coin/amount Nat maps to U64 and result Int maps to I64, following Verus. "
                      "List positions map to one-based SPARKlib vectors. Counts range from zero to amount. "
                      "The SPARK adapter enumerates those vectors, executes every applicable lower-bound "
                      "lemma contract, and supplies an exact-count witness to Witness_Counts. "
                      "The population includes Lean-invalid inputs at each precondition boundary "
                      "with expected_pre false, plus out-of-U64 scalar near-misses.",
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


def scalar_cases(seed=177, include_near_misses=True):
    """Yield deterministic candidates and precondition boundary inputs."""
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


def scalar_wire(cases):
    """Frame each case as ID, result, amount, vector length and denominations."""
    lines = []
    for case in cases:
        coins = case["input"]["coins"]
        lines.extend([case["id"], case["candidate"], case["input"]["amount"],
                      str(len(coins)), *coins])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_THEOREMS = ("DiffTest.certificate_equiv",)
"""Additional original-predicate equivalence root checked by the Lean auditor."""

DESCRIPTION["representation"] += (
    " Supplied-certificate modes additionally instantiate the original witness or competitor "
    "predicate, independently of the scalar existential. The README records conjunct dependencies."
)
DESCRIPTION["control"] += (
    " Supplied-certificate controls omit one named independent conjunct; "
    "each control_target must be caught separately."
)


def generate(seed=177, include_near_misses=True):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed, include_near_misses):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"coins": ["1", "2"], "amount": "2"}, 1, ["0", "1"], "witness", None),
        ({"coins": ["1", "2"], "amount": "2"}, 0, ["-2", "2"], "witness", "nonnegative"),
        ({"coins": ["1", "2"], "amount": "2"}, 0, ["0", "0"], "witness", "amount"),
        ({"coins": ["1", "2"], "amount": "2"}, 2, ["0", "1"], "witness", "attainment"),
        ({"coins": ["1"], "amount": "0"}, 0, [], "witness", None),
        ({"coins": ["1", "2"], "amount": "2"}, -1, ["0", "1"], "lemma", "feasibility"),
        ({"coins": ["1", "2"], "amount": "2"}, 2, ["0", "1"], "lemma", "lower_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        counts = list(map(int, values))
        checks = {"length": len(counts) == len(data["coins"]),
                  "nonnegative": all(c >= 0 for c in counts),
                  "amount": sum(c * int(w) for c, w in zip(counts, data["coins"])) == int(data["amount"])}
        checks.update({"feasibility": candidate != -1, "lower_bound": sum(counts) >= candidate}
                      if kind == "lemma" else {"attainment": sum(counts) == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "coin_change",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "coin_change." + target} if target else {}),
               "tags": ["supplied-certificate", kind, target or "diagnostic"]}


def encode_spark(cases):
    """Frame scalar cases separately from supplied-certificate comparisons."""
    lines = []
    for case in cases:
        if "certificate" not in case:
            framed = scalar_wire([case]).splitlines()
            lines.extend([framed[0], "scalar", *framed[1:]])
        else:
            data = case["input"]
            values = case["certificate"]
            lines.extend([case["id"], case.get("control_target", "certificate"),
                          case["certificate_kind"], case["candidate"]])
            lines.extend([data["amount"], str(len(data["coins"])), *data["coins"],
                          str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 87
"""First input index included in certificate and boundary smokes."""
