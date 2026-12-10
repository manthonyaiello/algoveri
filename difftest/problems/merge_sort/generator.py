"""Generate sorting candidates and frame a deterministic index-permutation certificate."""

import random


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean List Int maps to a one-based SPARKlib vector of I32. "
                      "The original Sort contract checks sortedness and length; its ghost "
                      "Witness_Permutation contract checks the supplied index certificate. "
                      "The adapter matches each candidate element to an unused input position. "
                      "Machine bounds following Verus are listed separately.",
    "control": "The weakened control retains sortedness and length, dropping the permutation witness contract.",
}


def smoke_cases():
    """Exercise acceptance, Post rejection, malformed input, recovery and ambient isolation."""
    return [{"id": name, "input": {"v": ["1", "0"]}, "candidate": candidate}
            for name, candidate in [
                ("smoke-accept", ["0", "1"]),
                ("smoke-post", ["0", "0"]),
                ("smoke-malformed", ["invalid"]),
                ("smoke-after-malformed", ["0", "1"]),
                ("smoke-ambient", ["0", "1"])]]


def generate(seed=192):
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

        def add(candidate, label):
            """Deduplicate equal candidates while retaining their coverage labels."""
            candidates.setdefault(tuple(candidate), []).append(label)

        add(correct, "correct")
        add(list(reversed(correct)), "ordering-only")
        add(correct[:-1], "lost-element")
        add(sorted(correct + [0]), "extra-element")
        add([], "empty-output")
        if correct:
            changed = correct.copy()
            changed[0] = 0 if changed[0] != 0 else 1
            add(sorted(changed), "changed-value")
            add([low - 1] + correct[1:], "candidate-below-I32")
            add(correct[:-1] + [high + 1], "candidate-above-I32")
        if len(set(correct)) > 1:
            changed = correct.copy()
            changed[-1] = changed[0]
            add(sorted(changed), "multiplicity-only")
            swapped = correct.copy()
            swapped[0], swapped[-1] = swapped[-1], swapped[0]
            add(swapped, "transposed-permutation")
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "merge_sort", "id": f"i{index:03d}-c{number:02d}",
                   "input_index": index, "seed": seed, "input": {"v": list(map(str, v))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_pre": True, "expected_post": list(candidate) == correct,
                   "tags": [tag, *tags]}


def machine_bounds(case, bounds):
    """List input and output scalars or lengths outside compiler-observed ranges."""
    fields = []
    for path, values in [("input.v", case["input"]["v"]), ("candidate", case["candidate"])]:
        fields.append((path + ".length", len(values), "Natural"))
        fields.extend((f"{path}[{i}]", int(value), "I32") for i, value in enumerate(values))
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


def encode_spark(cases):
    """Frame input, output and certificate lengths followed by their decimal elements."""
    lines = []
    for case in cases:
        initial, candidate = case["input"]["v"], case["candidate"]
        positions = certificate(initial, candidate)
        lines.extend([case["id"], str(len(initial)), *initial,
                      str(len(candidate)), *candidate, str(len(positions)), *positions])
    return "\n".join(lines) + ("\n" if lines else "")
