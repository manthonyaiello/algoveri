"""Generate small increasing-subsequence length candidates for both contracts."""

import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean Int elements map to I32, input lengths to Index, and Nat results "
                      "to U64, following Verus. Out-of-range values are machine bounds. "
                      "Both preconditions are total on representable inputs.",
    "control": "The weakened SPARK control retains all upper-bound obligations and witness "
               "validity, dropping the witness-length equality. The adapter enumerates every "
               "increasing index subset for the original Skolem witness and universal lemma.",
}


def length(values):
    """Compute an independent quadratic oracle for the maximum strict subsequence length."""
    ending = []
    for index, value in enumerate(values):
        ending.append(1 + max((ending[j] for j in range(index) if values[j] < value), default=0))
    return max(ending, default=0)


def smoke_cases():
    """Exercise acceptance, attainability failure, malformed output and recovery."""
    initial = {"seq": ["1", "1", "2"]}
    return [{"id": name, "input": initial, "candidate": candidate}
            for name, candidate in [("smoke-accept", "2"), ("smoke-post", "3"),
                                    ("smoke-malformed", "invalid"),
                                    ("smoke-after-malformed", "2"), ("smoke-ambient", "2")]]


def scalar_cases(seed=181):
    """Yield eighty total-precondition inputs with lower and unattainable upper candidates."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[], [0], [1, 1], [0, 1], [1, 0], [-2, -1, 0], [0, -1, 0, 1],
                list(range(8)), list(range(8, 0, -1)), [3] * 8,
                [3, 1, 2, 0, 4, 3, 5, 2], [low, high], [high, low],
                [low - 1, 0, high + 1], [low - 1], [high + 1]]
    rng = random.Random(seed)
    inputs = [(values, "fixture") for values in fixtures]
    inputs.extend(([rng.randrange(-5, 6) for _ in range(rng.randrange(9))], "generated")
                  for _ in range(64))
    for index, (values, origin) in enumerate(inputs):
        correct = length(values)
        candidates = [(correct, "correct"), (0, "zero"),
                      (correct + 1, "unattainable-length"),
                      (len(values) + 1, "above-input-length")]
        if correct:
            candidates.append((correct - 1, "upper-bound-violation"))
        if index in (0, 1, 11):
            candidates.extend([(2**64 - 1, "U64-last"), (2**64, "outside-U64")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "longest_increasing_subsequence",
                   "id": f"i{index:03d}-c{number}", "input_index": index, "seed": seed,
                   "input": {"seq": [str(value) for value in values]},
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": True, "expected_post": candidate == correct,
                   "tags": [origin, *tags]}


def machine_bounds(case, bounds):
    """List each value, input length and candidate outside the observed machine ranges."""
    values = case["input"]["seq"]
    fields = [(f"input.seq[{index}]", int(value), "I32") for index, value in enumerate(values)]
    fields.extend([("input.seq.length", len(values), "Index"),
                   ("candidate", int(case["candidate"]), "U64")])
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame each input vector and unsigned candidate as decimal lines."""
    lines = []
    for case in cases:
        values = case["input"]["seq"]
        lines.extend([case["id"], str(len(values)), *values, case["candidate"]])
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


def generate(seed=181):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"seq": ["1", "2"]}, 2, ["0", "1"], "witness", None),
        ({"seq": ["-2", "-1"]}, 2, ["0", "2"], "witness", None),
        ({"seq": ["2", "1"]}, 2, ["1", "0"], "witness", "index_order"),
        ({"seq": ["2", "1"]}, 2, ["0", "1"], "witness", "value_order"),
        ({"seq": ["1", "2"]}, 2, ["0"], "witness", "attainment"),
        ({"seq": ["1", "2"]}, 0, ["0", "1"], "lemma", "upper_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        indices = list(map(int, values))
        seq = list(map(int, data["seq"]))
        checks = {"bounds": all(0 <= i < len(seq) for i in indices),
                  "index_order": all(a < b for i, a in enumerate(indices) for b in indices[i+1:]),
                  "value_order": all((seq[a] if a < len(seq) else 0) < (seq[b] if b < len(seq) else 0)
                                     for i, a in enumerate(indices) for b in indices[i+1:])}
        checks.update({"upper_bound": len(indices) <= candidate} if kind == "lemma"
                      else {"attainment": len(indices) == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "longest_increasing_subsequence",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "longest_increasing_subsequence." + target} if target else {}),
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
            lines.extend([str(len(data["seq"])), *data["seq"], str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
