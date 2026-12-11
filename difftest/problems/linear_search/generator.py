"""Generate lower-bound candidates and precondition probes for both judges."""

import random


DESCRIPTION = {
    "representation": "Lean position i maps to vector index i + 1; the boundary remains zero-based. "
                      "Lean Int maps to Int32; result Nat maps to the unsigned 64-bit Usize. "
                      "A repeated-array count above the length bound is decided by a proved Lean reduction; "
                      "its count is excluded by the observed Natural vector-length range. "
                      "Machine bounds following Verus are exclusions, rather than disagreements.",
    "control": "The weakened control keeps the precondition and boundary-size clause, dropping both partition clauses.",
}


def smoke_cases():
    """Exercise acceptance, contract rejection, errors, recovery and ambient isolation."""
    return [{"id": "smoke-accept", "input": {"seq": ["0"], "target": "0"},
             "candidate": "0"},
            {"id": "smoke-post", "input": {"seq": ["0"], "target": "0"},
             "candidate": "1"},
            {"id": "smoke-pre", "input": {"seq": ["1", "0"], "target": "0"},
             "candidate": "0"},
            {"id": "smoke-malformed", "input": {"seq": ["0"], "target": "0"},
             "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": {"seq": ["0"], "target": "0"},
             "candidate": "0"},
            {"id": "smoke-ambient", "input": {"seq": ["0"], "target": "0"},
             "candidate": "0"}]


def generate(seed=172, usize_last=2**64 - 1):
    """Yield deterministic candidates, adjacent inversions and an oversized repeated array."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [([], -1), ([], 0), ([], 1), ([0], 0), ([0], -1), ([0], 1),
                ([1, 1, 1], 1), ([-2, 0, 0, 3], 0), ([low, high], low),
                ([low, high], high), ([low], high), ([high], low),
                ([low - 1, 0], 0), ([0, high + 1], 0),
                ([0], low - 1), ([0], high + 1)]
    rng = random.Random(seed)
    inputs = [(seq, target, "fixture") for seq, target in fixtures]
    for sample in range(64):
        size = rng.randrange(33)
        values = [low, high, -1, 0, 1, rng.randint(low, high)]
        if sample % 4 == 0:
            values.extend([low - rng.randint(1, 100), high + rng.randint(1, 100)])
        seq = sorted(rng.choice(values) for _ in range(size))
        target = rng.choice(seq + [low, high, -1, 0, 1, rng.randint(low, high)])
        inputs.append((seq, target, "generated"))
    for index, (seq, target, tag) in enumerate(inputs):
        correct = sum(value < target for value in seq)
        candidates = sorted({correct, max(0, correct - 1), correct + 1,
                             0, len(seq), len(seq) + 1, 2**31, usize_last, usize_last + 1})
        for candidate in candidates:
            yield {"schema": 1, "problem": "linear_search", "id": f"i{index:03d}-r{candidate}",
                   "input_index": index, "seed": seed,
                   "input": {"seq": list(map(str, seq)), "target": str(target)},
                   "candidate": str(candidate), "correct": str(correct),
                   "tags": [tag, "correct" if candidate == correct else "wrong",
                            *(name for name, applies in (
                                ("result-bound", candidate > len(seq)),
                                ("left-partition", correct < candidate <= len(seq)),
                                ("right-partition", candidate < correct),
                                ("usize-endpoint", candidate == usize_last),
                                ("usize-exclusion", candidate > usize_last)) if applies)]}
    for sample in range(15):
        size = sample + 2
        start = rng.randint(-1000, 1000)
        seq = list(range(start, start + size))
        position = sample % (size - 1)
        seq[position], seq[position + 1] = seq[position + 1], seq[position]
        index = len(inputs) + sample
        yield {"schema": 1, "problem": "linear_search", "id": f"i{index:03d}-pre",
               "input_index": index, "seed": seed,
               "input": {"seq": list(map(str, seq)), "target": str(start)},
               "candidate": "0", "correct": "0", "expected_pre": False,
               "tags": ["pre-near-miss", "adjacent-inversion"]}
    index = len(inputs) + 15
    yield {"schema": 1, "problem": "linear_search", "id": f"i{index:03d}-pre",
           "input_index": index, "seed": seed,
           "input": {"seq": {"repeat": "0", "count": str(2**31)}, "target": "0"},
           "candidate": "0", "correct": "0", "expected_pre": False,
           "tags": ["pre-near-miss", "size-bound-plus-one"]}


def machine_bounds(case, bounds):
    """List every value outside the compiler's observed scalar ranges."""
    fields = [("input.target", int(case["input"]["target"]), "Int32")]
    seq = case["input"]["seq"]
    if isinstance(seq, dict):
        fields.extend([("input.seq.repeat", int(seq["repeat"]), "Int32"),
                       ("input.seq.count", int(seq["count"]), "Natural")])
    else:
        fields.extend((f"input.seq[{i}]", int(value), "Int32")
                      for i, value in enumerate(seq))
        fields.append(("input.seq.length", len(seq), "Natural"))
    fields.append(("candidate", int(case["candidate"]), "Usize"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Encode cases as lines of IDs, candidates, targets, lengths and elements."""
    lines = []
    for case in cases:
        values = case["input"]["seq"]
        if isinstance(values, dict):
            raise ValueError("repeated-array bound probe exceeds the vector representation")
        lines.extend([case["id"], case["candidate"], case["input"]["target"],
                      str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
