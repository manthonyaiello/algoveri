"""Generate sorted arrays and encode candidate boundaries for the Ada judge."""

import random


DESCRIPTION = {
    "representation": "Lean position i maps to vector index i + 1; the boundary remains zero-based. "
                      "Lean Int maps to Int32; result Nat maps to the unsigned 64-bit Usize. "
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
    """Yield deterministic valid Lean inputs paired with correct and wrong boundaries."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [([], -1), ([], 0), ([], 1), ([0], 0), ([0], -1), ([0], 1),
                ([1, 1, 1], 1), ([-2, 0, 0, 3], 0), ([low, high], low),
                ([low, high], high), ([low], high), ([high], low),
                ([low - 1, 0], 0), ([0, high + 1], 0),
                ([0], low - 1), ([0], high + 1)]
    rng = random.Random(seed)
    inputs = [(seq, target, "fixture") for seq, target in fixtures]
    for _ in range(64):
        size = rng.randrange(33)
        seq = sorted(rng.choice([low, high, -1, 0, 1, rng.randint(low, high)])
                     for _ in range(size))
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


def machine_bounds(case, bounds):
    """List every value outside the compiler's observed scalar ranges."""
    fields = [("input.target", int(case["input"]["target"]), "Int32")]
    fields.extend((f"input.seq[{i}]", int(value), "Int32")
                  for i, value in enumerate(case["input"]["seq"]))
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
        lines.extend([case["id"], case["candidate"], case["input"]["target"],
                      str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
