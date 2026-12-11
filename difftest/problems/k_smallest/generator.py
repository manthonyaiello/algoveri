"""Generate small selection inputs, scalar candidates and permutation certificates."""

import random


DESCRIPTION = {
    "representation": "Lean Int elements and candidates map to I32; Nat indices map to Usize. "
    "Indices remain zero-based, with one-based SPARKlib storage. "
    "The scalar candidate is returned with the unchanged input as Data; the output permutation "
    "is identity. A stable sorted input and its index permutation supply the two sorted witnesses. "
    "All four original function contracts execute. Lean enumerates all input permutations; "
    "generated inputs have at most five elements. Machine bounds follow Verus. "
    "Coverage: k < input length and selected-value equality receive accepting and rejecting "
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
    "Consequently these results do not establish rejection of malformed certificates or "
    "sensitivity to weakened sortedness, permutation, index-validity or length clauses. "
    "The problem README gives the clause-by-clause scope.",
    "control": "The weakened control retains the original precondition and Data length, "
    "but omits the sorted witness's selected-value clause. The original output-permutation "
    "contract still executes; the original Is_Sorted and Is_Permutation predicates "
    "check the sorted certificate in the weakened postcondition. "
    "This control covers selected-value equality only; its detection supplies no evidence "
    "that a weakened sortedness, permutation, index-validity or length clause would be caught.",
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


def machine_bounds(case, bounds):
    """List all scalar representation exclusions using compiler-observed ranges."""
    fields = [("input.k", int(case["input"]["k"]), "Usize"),
              ("candidate", int(case["candidate"]), "I32")]
    fields.extend((f"input.v[{i}]", int(value), "I32")
                  for i, value in enumerate(case["input"]["v"]))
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
        lines.extend([case["id"], case["candidate"], case["input"]["k"], str(len(v)), *v,
                      *[v[i] for i in permutation], *map(str, permutation)])
    return "\n".join(lines) + ("\n" if lines else "")
