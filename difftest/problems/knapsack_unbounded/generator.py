"""Generate bounded knapsack candidates and precondition near misses."""

import random


DESCRIPTION = {
    "representation": "Lean Nat weights, values, capacity and result map to U64; "
                      "list positions map to one-based vectors. Scalar bounds follow Verus. "
                      "Positive weights bound each feasible count by capacity. "
                      "Precondition near misses exercise each input clause.",
    "control": "The control retains the original input and attainment contracts, "
               "omitting calls to the universal upper-bound lemma.",
}


def optimum(weights, values, capacity):
    """Compute an independent dynamic-programming oracle for generated inputs."""
    best = [0] * (capacity + 1)
    for cap in range(1, capacity + 1):
        best[cap] = max([best[cap - 1]] +
                        [best[cap - w] + v for w, v in zip(weights, values) if w <= cap])
    return best[-1]


def smoke_cases():
    """Exercise acceptance, both rejections, malformed input and recovery."""
    valid = {"weights": ["1"], "values": ["2"], "capacity": "2"}
    return [{"id": name, "input": valid, "candidate": candidate}
            if name != "smoke-pre" else
            {"id": name, "input": {**valid, "weights": ["0"]}, "candidate": "0"}
            for name, candidate in [("smoke-accept", "4"), ("smoke-post", "3"),
                                    ("smoke-pre", "0"), ("smoke-malformed", "invalid"),
                                    ("smoke-after-malformed", "4"), ("smoke-ambient", "4")]]


def scalar_cases(seed=179, include_near_misses=True):
    """Yield eighty valid inputs followed by each input-clause near miss."""
    fixtures = [([1], [0], 0), ([1], [0], 6), ([1], [2], 2), ([2], [3], 5),
                ([7], [1000], 6), ([1], [1000], 6), ([1000], [1000], 0),
                ([1000], [1000], 1000), ([1], [1], 1000),
                ([2, 3], [3, 4], 6), ([1, 1], [2, 2], 4),
                ([2, 2], [0, 3], 5), ([3, 1], [7, 2], 6),
                ([6, 5, 4], [1, 2, 3], 3), ([1, 2, 3], [0, 0, 0], 6),
                ([2, 3, 4], [4, 6, 8], 6)]
    rng = random.Random(seed)
    inputs = [(w, v, c, "fixture", True) for w, v, c in fixtures]
    for _ in range(64):
        n = rng.randint(1, 3)
        inputs.append(([rng.randint(1, 7) for _ in range(n)],
                       [rng.choice([0, 1, 2, 5, 1000]) for _ in range(n)],
                       rng.randrange(7), "generated", True))
    if include_near_misses:
        inputs.extend([(w, v, c, tag, False) for w, v, c, tag in
                       [([1], [], 0, "length"), ([], [], 0, "nonempty"),
                        ([1], [1], 1001, "capacity"), ([0], [1], 1, "weight-positive"),
                        ([1001], [1], 1, "weight-upper"), ([1], [1001], 1, "value-upper"),
                        ([2**64], [1], 1, "weight-machine"),
                        ([1], [2**64], 1, "value-machine"),
                        ([1], [1], 2**64, "capacity-machine")]])
    for index, (weights, values, capacity, tag, accepted) in enumerate(inputs):
        correct = optimum(weights, values, capacity) if accepted else 0
        candidates = sorted({correct, max(0, correct - 1), correct + 1, 0, 2**64})
        for candidate in candidates:
            case = {"schema": 1, "problem": "knapsack_unbounded",
                   "id": f"i{index:03d}-r{candidate}", "input_index": index, "seed": seed,
                   "input": {"weights": list(map(str, weights)),
                             "values": list(map(str, values)), "capacity": str(capacity)},
                   "candidate": str(candidate), "correct": str(correct),
                   "tags": [tag, "correct" if candidate == correct else
                            ("upper-bound" if candidate < correct else "attainment")]}
            if not accepted:
                case["expected_pre"] = False
            yield case


def machine_bounds(case, bounds):
    """List every field outside the compiler-observed unsigned machine range."""
    fields = [("candidate", case["candidate"]), ("input.capacity", case["input"]["capacity"])]
    for key in ("weights", "values"):
        fields.extend((f"input.{key}[{i}]", value) for i, value in enumerate(case["input"][key]))
    low, high = bounds["U64"]
    return [{"field": key, "value": value, "type": "U64", "first": str(low), "last": str(high)}
            for key, value in fields if not low <= int(value) <= high]


def scalar_wire(cases):
    """Frame independent weight and value vectors for each native invocation."""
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


def generate(seed=179, include_near_misses=True):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed, include_near_misses):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 5, ["0", "1"], "witness", None),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 6, ["-2", "2"], "witness", "nonnegative"),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 6, ["3", "0"], "witness", "capacity"),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 4, ["0", "1"], "witness", "attainment"),
        ({"weights": ["1"], "values": ["2"], "capacity": "2"}, 0, [], "witness", None),
        ({"weights": ["1", "2"], "values": ["2", "5"], "capacity": "2"}, 0, ["0", "1"], "lemma", "upper_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        counts = list(map(int, values))
        total = sum(c * int(v) for c, v in zip(counts, data["values"]))
        checks = {"length": len(counts) == len(data["weights"]),
                  "nonnegative": all(c >= 0 for c in counts),
                  "capacity": sum(c * int(w) for c, w in zip(counts, data["weights"])) <= int(data["capacity"])}
        checks.update({"upper_bound": total <= candidate} if kind == "lemma"
                      else {"attainment": total == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "knapsack_unbounded",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "knapsack_unbounded." + target} if target else {}),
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
                          str(len(data["values"])), *data["values"], str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 89
"""First input index included in certificate and boundary smokes."""
