"""Generate bounded knapsack decisions, scalar exclusions and input-contract differences."""

import random


DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for weights, values, capacity and result; "
                      "list positions map to one-based SPARKlib vectors. U64 representation "
                      "exclusions follow Verus and are listed separately. SPARK's explicit "
                      "100-item and 1000-value/capacity restrictions follow Verus and Dafny; "
                      "Lean requires only equal list lengths. These extra SPARK preconditions "
                      "are reported as disagreements. Unequal-length near-misses exercise "
                      "Lean's input clause in both length directions with expected_pre=false. "
                      "The native adapter deduplicates cached mathematical weight/value pairs "
                      "in an Ada vector of representative selections; each insertion checks "
                      "its cached sums against the original functions.",
    "control": "The weakened control calls the original Solve and Witness_Selection contracts, "
               "retaining input validity and attainability as its contracts. "
               "The control headline counts Pre and Post differences separately. "
               "Regenerate this report with python3 -m difftest.problems.knapsack_01.report.",
}


def smoke_cases():
    """Exercise both output clauses, unequal lengths, decoding errors and recovery."""
    base = {"weights": ["1"], "values": ["2"], "capacity": "1"}
    return [
        {"id": "smoke-accept", "input": base, "candidate": "2"},
        {"id": "smoke-post", "input": base, "candidate": "0"},
        {"id": "smoke-pre", "input": {**base, "values": []}, "candidate": "0"},
        {"id": "smoke-malformed", "input": base, "candidate": "invalid"},
        {"id": "smoke-after-malformed", "input": base, "candidate": "2"},
        {"id": "smoke-ambient", "input": base, "candidate": "2"},
    ]


def attainable(weights, values):
    """Compute attainable mathematical weight/value pairs with duplicate states merged."""
    states = {(0, 0)}
    for weight, value in zip(weights, values):
        states |= {(w + weight, v + value) for w, v in states}
    return states


def scalar_cases(seed=178, include_near_misses=True):
    """Yield deterministic valid inputs and unequal-length precondition near-misses."""
    last = 2**64 - 1
    fixtures = [
        ([], [], 0, "empty"), ([], [], 1000, "empty-capacity"),
        ([0], [0], 0, "zero-item"), ([0], [7], 0, "zero-weight"),
        ([1], [2], 0, "infeasible"), ([1], [2], 1, "exact-capacity"),
        ([2, 2], [3, 3], 2, "tied-selections"),
        ([1, 2, 3], [3, 4, 5], 3, "combination"),
        ([1000], [1000], 1000, "explicit-boundary"),
        ([1], [1], 1001, "capacity-pre-rejection"),
        ([1001], [1], 1, "weight-pre-rejection"),
        ([1], [1001], 1, "value-pre-rejection"),
        ([0] * 100, [0] * 100, 0, "item-count-boundary"),
        ([0] * 101, [0] * 101, 0, "item-count-pre-rejection"),
        ([last], [1], 0, "u64-weight-endpoint"),
        ([0], [last], 0, "u64-value-endpoint"),
        ([1], [1], last, "u64-capacity-endpoint"),
        ([last + 1], [1], 0, "weight-machine-exclusion"),
        ([0], [last + 1], 0, "value-machine-exclusion"),
        ([1], [1], last + 1, "capacity-machine-exclusion"),
    ]
    rng = random.Random(seed)
    inputs = list(fixtures)
    for _ in range(60):
        size = rng.randrange(7)
        weights = [rng.choice([0, 1, 2, 3, 10, 1000]) for _ in range(size)]
        values = [rng.choice([0, 1, 2, 4, 9, 1000]) for _ in range(size)]
        inputs.append((weights, values, rng.choice([0, 1, 2, 5, 10, 1000]), "generated"))
    if include_near_misses:
        inputs.extend([([1], [], 1, "length-pre-near-miss"),
                       ([], [1], 1, "length-pre-near-miss"),
                       ([1, 2], [1], 2, "length-pre-near-miss")])
    for index, (weights, values, capacity, tag) in enumerate(inputs):
        pre = len(weights) == len(values)
        feasible = {v for w, v in attainable(weights, values) if w <= capacity}
        correct = max(feasible)
        candidates = sorted({0, correct, max(0, correct - 1), correct + 1, last + 1})
        for candidate in candidates:
            tags = [tag, "correct" if pre and candidate == correct else "wrong"]
            if candidate < correct:
                tags.append("upper-bound-near-miss")
                if candidate in feasible:
                    tags.append("attainable-suboptimal-control")
            if candidate not in feasible:
                tags.append("existence-near-miss")
            yield {"schema": 1, "problem": "knapsack_01", "id": f"i{index:03d}-r{candidate}",
                   "input_index": index, "seed": seed,
                   "input": {"weights": list(map(str, weights)), "values": list(map(str, values)),
                             "capacity": str(capacity)},
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": pre, "expected_post": pre and candidate == correct, "tags": tags}


def machine_bounds(case, bounds):
    """List only scalar representation exclusions against the compiler-observed ranges."""
    fields = [("input.capacity", case["input"]["capacity"]), ("candidate", case["candidate"])]
    fields.extend((f"input.{kind}[{i}]", value) for kind in ("weights", "values")
                  for i, value in enumerate(case["input"][kind]))
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= int(value) <= last]


def scalar_wire(cases):
    """Encode a candidate followed by capacity and independently framed input lists."""
    lines = []
    for case in cases:
        data = case["input"]
        lines.extend([case["id"], case["candidate"], data["capacity"],
                      str(len(data["weights"])), *data["weights"],
                      str(len(data["values"])), *data["values"]])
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


def generate(seed=178, include_near_misses=True):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed, include_near_misses):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 5, [False, True], "witness", None),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 0, [], "witness", "length"),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 7, [True, True], "witness", "capacity"),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 4, [False, True], "witness", "attainment"),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 0, [False, True], "lemma", "upper_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        total = sum(int(v) for selected, v in zip(values, data["values"]) if selected)
        checks = {"length": len(values) == len(data["weights"]),
                  "capacity": sum(int(w) for selected, w in zip(values, data["weights"]) if selected) <= int(data["capacity"])}
        checks.update({"upper_bound": total <= candidate} if kind == "lemma"
                      else {"attainment": total == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "knapsack_01",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "knapsack_01." + target} if target else {}),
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
            lines.extend([data["capacity"], str(len(data["weights"])), *data["weights"],
                          str(len(data["values"])), *data["values"], str(len(values)),
                          *(str(value).lower() for value in values)])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 83
"""First input index included in certificate and boundary smokes."""
