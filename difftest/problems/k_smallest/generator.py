"""Generate small selection inputs, scalar candidates and permutation certificates."""

import random


DESCRIPTION = {
    "representation": "Lean Int elements and candidates map to I32; Nat indices map to Usize. "
    "Indices remain zero-based, with one-based SPARKlib storage. "
    "The scalar candidate is returned with the unchanged input as Data; the output permutation "
    "is identity. Scalar cases use a stable sorted input and its index permutation. "
    "Scalar cases execute all four original contracts and enumerate all Lean input permutations; "
    "generated inputs have at most five elements. Machine bounds follow Verus. "
    "Scalar-case coverage: k < input length and selected-value equality receive accepting and rejecting "
    "cases in both arms. Data length, sorted-witness length, Is_Sorted, Is_Permutation "
    "and Is_Valid_Index_Permutation receive valid certificates in SPARK, without rejecting "
    "certificate cases. Lean checks sortedness of enumerated permutations, whose membership "
    "already enforces length and permutation. The original Lean output is an Int, with an "
    "existential sorted list; Data and index certificates are absent from that output. "
    "For v=[2,1], k=0, result=1, supplying a bad witness [2,1], a wrong-length witness [1], "
    "a duplicate index certificate [0,0], an out-of-range certificate [0,2], or Data=[] "
    "cannot falsify Lean's original postcondition: the valid witness [1,2] still exists. "
    "A finite predicate for the supplied certificate is decidable separately, but conjoining "
    "it to the scalar verdict would change the original proposition and break post_equiv. "
    "Separate supplied-certificate cases instantiate the original existential body and test "
    "ordering, permutation and selected-value equality independently. Permutation implies "
    "length equality. Additional non-permutation lists isolate source-index distinctness "
    "and element correspondence. Output Data has no original Lean counterpart; the README "
    "records dependencies of index length and bounds.",
    "control": "The weakened control retains the original precondition and Data length, "
    "but omits the sorted witness's selected-value clause. The original output-permutation "
    "contract still executes; the original Is_Sorted and Is_Permutation predicates "
    "check the sorted certificate in the weakened postcondition. "
    "Certificate cases each select one additional weakening: ordering, permutation or "
    "selected-value equality, plus source-index distinctness and element correspondence. "
    "The gate requires each named control to be caught.",
}


def smoke_cases():
    """Exercise acceptance, each contract outcome, decoding and recovery."""
    valid = {"v": ["2", "-1", "2"], "k": "1"}
    return [{"id": "smoke-accept", "input": valid, "candidate": "2"},
            {"id": "smoke-post", "input": valid, "candidate": "-1"},
            {"id": "smoke-pre", "input": {"v": ["2"], "k": "1"}, "candidate": "2"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "2"},
            {"id": "smoke-ambient", "input": valid, "candidate": "2"}]


def generate(seed=194):
    """Yield deterministic valid inputs and index near misses with targeted wrong values."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [([0], 0), ([1], 0), ([-1], 0), ([2, -1, 2], 1),
                ([3, 2, 1], 0), ([3, 2, 1], 2), ([0, 0, 0], 1),
                ([low, high], 0), ([high, low], 1), ([low - 1, 0], 0),
                ([0, high + 1], 1), ([2, 1, 2, 1, 0], 2),
                ([], 0), ([1], 1), ([2, 1], 2), ([0], 2**64)]
    rng = random.Random(seed)
    inputs = [(v, k, "fixture") for v, k in fixtures]
    for index in range(64):
        size = rng.randrange(1, 6)
        v = [rng.choice([low, high, -1, 0, 1, rng.randint(-12, 12)]) for _ in range(size)]
        k = size if index % 8 == 0 else rng.randrange(size)
        inputs.append((v, k, "generated"))
    for index, (v, k, origin) in enumerate(inputs):
        ordered = sorted(v)
        valid = k < len(v)
        correct = ordered[k] if valid else 0
        candidates = {}
        for value, tag in [(correct, "correct"), (correct - 1, "value-below"),
                           (correct + 1, "value-above"), (0, "zero"),
                           (low - 1, "below-I32"), (high + 1, "above-I32")]:
            candidates.setdefault(value, []).append(tag)
        if valid and k > 0:
            candidates.setdefault(ordered[k - 1], []).append("previous-rank")
        if valid and k + 1 < len(v):
            candidates.setdefault(ordered[k + 1], []).append("next-rank")
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "k_smallest", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"v": list(map(str, v)), "k": str(k)},
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": valid, "expected_post": candidate == correct,
                   "tags": [origin, "valid-input" if valid else "index-outside", *tags]}
    for index, k in enumerate((3, 2**64 - 1), len(inputs)):
        yield {"schema": 1, "problem": "k_smallest", "id": f"i{index:03d}-pre",
               "input_index": index, "seed": seed, "input": {"v": ["2", "1"], "k": str(k)},
               "candidate": "1", "correct": "0", "expected_pre": False,
               "tags": ["index-outside", "size-plus-one" if k == 3 else "usize-last"]}
    yield from certificate_cases(seed, len(inputs) + 2)


def certificate_cases(seed, first_index):
    """Fail one conjunct of the instantiated Lean existential body at a time."""
    probes = [(["1", "2"], "1", ["1", "0"], None),
              (["2", "1"], "2", ["0", "1"], "sorted"),
              (["1", "1"], "1", ["1", "0"], "permutation"),
              (["1", "2"], "2", ["1", "0"], "selected")]
    for index, (ordered, value, positions, target) in enumerate(probes, first_index):
        checks = {"length": len(ordered) == 2,
                  "sorted": ordered == sorted(ordered, key=int),
                  "selected": ordered[0] == value,
                  "permutation": sorted(ordered, key=int) == ["1", "2"]}
        if target and [name for name, holds in checks.items() if not holds] != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "k_smallest", "id": f"i{index:03d}-certificate",
               "input_index": index, "seed": seed, "input": {"v": ["2", "1"], "k": "0"},
               "candidate": value, "correct": "1", "expected_post": all(checks.values()),
               "certificate": {"sorted": ordered, "permutation": positions},
               "certificate_checks": checks,
               **({"control_target": "k_smallest." + target} if target else {}),
               "tags": ["supplied-certificate", target or "valid"]}
    for offset, (positions, target) in enumerate([
            (["1", "1"], "distinctness"), (["1", "0"], "element_match")], len(probes)):
        source, ordered = ["2", "1"], ["1", "1"]
        indices = list(map(int, positions))
        checks = {"length": True, "sorted": True, "selected": True,
                  "index_length": len(indices) == len(source),
                  "index_bounds": all(0 <= i < len(source) for i in indices),
                  "distinctness": len(set(indices)) == len(indices),
                  "element_match": all(source[i] == value for i, value in zip(indices, ordered))}
        if [key for key, holds in checks.items() if not holds] != [target]:
            raise ValueError("positional certificate does not isolate " + target)
        yield {"schema": 1, "problem": "k_smallest", "id": f"i{first_index + offset:03d}-positions",
               "input_index": first_index + offset, "seed": seed,
               "input": {"v": source, "k": "0"}, "candidate": "1", "correct": "1",
               "expected_post": False, "certificate": {"sorted": ordered, "permutation": positions},
               "certificate_checks": checks, "control_target": "k_smallest." + target,
               "tags": ["supplied-index-certificate", target]}


def machine_bounds(case, bounds):
    """List all scalar representation exclusions using compiler-observed ranges."""
    fields = [("input.k", int(case["input"]["k"]), "Usize"),
              ("candidate", int(case["candidate"]), "I32")]
    fields.extend((f"input.v[{i}]", int(value), "I32")
                  for i, value in enumerate(case["input"]["v"]))
    fields.extend((f"certificate.sorted[{i}]", int(value), "I32")
                  for i, value in enumerate(case.get("certificate", {}).get("sorted", [])))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each scalar candidate, input, sorted witness and index certificate."""
    lines = []
    for case in cases:
        v = case["input"]["v"]
        permutation = sorted(range(len(v)), key=lambda i: int(v[i]))
        certificate = case.get("certificate", {"sorted": [v[i] for i in permutation],
                                                "permutation": list(map(str, permutation))})
        lines.extend([case["id"], case.get("control_target", "certificate" if "certificate" in case
                                           else "scalar"),
                      case["candidate"], case["input"]["k"], str(len(v)), *v,
                      str(len(certificate["sorted"])), *certificate["sorted"],
                      str(len(certificate["permutation"])), *certificate["permutation"]])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Exercise named certificate failures in each environment smoke."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
