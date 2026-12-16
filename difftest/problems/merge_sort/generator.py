"""Generate sorting candidates and frame a deterministic index-permutation certificate."""

import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

CERTIFICATE_SMOKE = True
"""Include both named certificate failures in each environment's smoke."""

DESCRIPTION = {
    "representation": "Lean List Int maps to a one-based SPARKlib vector of I32. "
                      "The original Sort contract checks sortedness and length; its ghost "
                      "Witness_Permutation contract checks the supplied index certificate. "
                      "Cases record source-index certificates, including isolated distinctness "
                      "and element-match violations for non-permutation outputs. "
                      "Machine bounds following Verus are listed separately.",
    "control": "Existing cases retain the weakened control that checks sortedness, output "
               "length, certificate length and index bounds while dropping distinctness and "
               "element matching together. Two appended copies select separate named controls "
               "that omit only distinctness or only element matching, retaining the other clause.",
}


def smoke_cases():
    """Exercise acceptance, Post rejection, malformed input, recovery and ambient isolation."""
    return [{"id": name, "input": {"v": ["1", "0"]}, "candidate": candidate,
             "certificate": positions}
            for name, candidate, positions in [
                ("smoke-accept", ["0", "1"], ["2", "1"]),
                ("smoke-post", ["0", "0"], ["2", "2"]),
                ("smoke-malformed", ["invalid"], ["2"]),
                ("smoke-after-malformed", ["0", "1"], ["2", "1"]),
                ("smoke-ambient", ["0", "1"], ["2", "1"])]]


def scalar_cases(seed=192):
    """Yield total-precondition inputs and candidates targeting ordering, length and multiplicity."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[], [0], [1, 0], [0, 1], [1, 1, 1], [-2, 0, 0, 3],
                [low, high], [high, low], [low], [high], [0, 0, 1, 1],
                [3, 2, 1, 0], [low - 1, 0], [0, high + 1],
                [low - 1], [high + 1]]
    rng = random.Random(seed)
    inputs = [(v, "fixture") for v in fixtures]
    for _ in range(64):
        v = [rng.choice([low, high, -1, 0, 1, rng.randint(-20, 20)])
             for _ in range(rng.randrange(13))]
        inputs.append((v, "generated"))
    for index, (v, tag) in enumerate(inputs):
        correct = sorted(v)
        candidates = {}

        def add(candidate, label, positions=None):
            """Deduplicate output-certificate pairs while retaining their coverage labels."""
            if positions is None:
                positions = certificate(v, candidate)
            candidates.setdefault((tuple(candidate), tuple(positions)), []).append(label)

        add(correct, "correct")
        add(list(reversed(correct)), "ordering-only")
        add(correct[:-1], "lost-element")
        add(sorted(correct + [0]), "extra-element")
        add([], "empty-output")
        if correct:
            changed = correct.copy()
            changed[0] = 0 if changed[0] != 0 else 1
            add(sorted(changed), "changed-value")
            add(sorted(changed), "certificate-element-match-only", certificate(v, correct))
            add([low - 1] + correct[1:], "candidate-below-I32")
            add(correct[:-1] + [high + 1], "candidate-above-I32")
        if len(set(correct)) > 1:
            changed = correct.copy()
            changed[-1] = changed[0]
            add(sorted(changed), "multiplicity-only")
            add(sorted(changed), "certificate-distinctness-only",
                [str(v.index(value) + 1) for value in sorted(changed)])
            swapped = correct.copy()
            swapped[0], swapped[-1] = swapped[-1], swapped[0]
            add(swapped, "transposed-permutation")
        for number, ((candidate, positions), tags) in enumerate(candidates.items()):
            checks = certificate_clauses(v, candidate, positions)
            for label, clause in [("certificate-distinctness-only", "distinct"),
                                  ("certificate-element-match-only", "element_match")]:
                if label in tags and {name for name, passed in checks.items() if not passed} != {clause}:
                    raise ValueError("certificate fixture does not isolate " + clause)
            yield {"schema": 1, "problem": "merge_sort", "id": f"i{index:03d}-c{number:02d}",
                   "input_index": index, "seed": seed, "input": {"v": list(map(str, v))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "certificate": list(positions), "certificate_checks": checks,
                   "expected_pre": True, "expected_post": list(candidate) == correct,
                   "tags": [tag, *tags]}


def generate(seed=192):
    """Retain every existing case and append two isolated named-control copies."""
    sources = {
        "i002-c10": ("merge-certificate-distinctness", "merge_sort.distinct"),
        "i001-c04": ("merge-certificate-element-match", "merge_sort.element_match"),
    }
    selected = {}
    for case in scalar_cases(seed):
        if case["id"] in sources:
            selected[case["id"]] = case
        yield case
    for source_id, (case_id, target) in sources.items():
        source = selected[source_id]
        failures = {name for name, passed in source["certificate_checks"].items() if not passed}
        if failures != {target.split(".")[-1]} or source["expected_post"]:
            raise ValueError("named control does not isolate " + target)
        yield dict(source, id=case_id, control_target=target)


def machine_bounds(case, bounds):
    """List input and output scalars or lengths outside compiler-observed ranges."""
    fields = []
    for path, values in [("input.v", case["input"]["v"]), ("candidate", case["candidate"])]:
        fields.append((path + ".length", len(values), "Natural"))
        fields.extend((f"{path}[{i}]", int(value), "I32") for i, value in enumerate(values))
    fields.append(("certificate.length", len(case["certificate"]), "Natural"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def certificate(initial, candidate):
    """Match outputs to unused one-based input positions, using zero for a missing match."""
    unused = list(enumerate(map(int, initial), start=1))
    positions = []
    for value in map(int, candidate):
        match = next((i for i, (_, stored) in enumerate(unused) if stored == value), None)
        positions.append(0 if match is None else unused.pop(match)[0])
    return list(map(str, positions))


def certificate_clauses(initial, candidate, positions):
    """Check the witness length, boundedness, distinctness and element correspondence separately."""
    indices = list(map(int, positions))
    size = len(initial)
    return {"length": len(indices) == size,
            "bounds": all(1 <= index <= size for index in indices),
            "distinct": len(set(indices)) == len(indices),
            "element_match": len(indices) == len(candidate) and all(
                1 <= index <= size and initial[index - 1] == value
                for index, value in zip(indices, candidate))}


def encode_spark(cases):
    """Frame raw values and recorded certificates for decoding by the Ada judge."""
    lines = []
    for case in cases:
        initial, candidate = case["input"]["v"], case["candidate"]
        positions = case["certificate"]
        lines.extend([case["id"], case.get("control_target", "scalar"), str(len(initial)), *initial,
                      str(len(candidate)), *candidate, str(len(positions)), *positions])
    return "\n".join(lines) + ("\n" if lines else "")
