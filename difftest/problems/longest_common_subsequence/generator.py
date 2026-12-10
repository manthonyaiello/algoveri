"""Generate deterministic Unicode LCS cases and frame the native contract judge."""

import random


DESCRIPTION = {
    "representation": "Lean Char and SPARK Scalar both represent Unicode scalar values; "
                      "wire elements are decimal code points. Lean Nat candidates map to "
                      "Verus usize / SPARK Usize (unsigned 64-bit). Candidates beyond "
                      "Usize'Last are listed as machine-bound exclusions. Each input list "
                      "is bounded by 3000 in both original preconditions. "
                      "Batch precondition near-misses are disabled pending #239; "
                      "generate(seed, include_pre_misses=True) includes separate violations "
                      "of each length conjunct and a violation of both.",
    "control": "The weakened SPARK contract retains both length preconditions and "
               "only bounds the result by the shorter input length, dropping LCS equality.",
}


def lcs_length(s, t):
    """Compute the length oracle with a row-wise dynamic program."""
    row = [0] * (len(t) + 1)
    for x in s:
        previous = row[:]
        for j, y in enumerate(t, 1):
            row[j] = previous[j - 1] + 1 if x == y else max(previous[j], row[j - 1])
    return row[-1]


def input_value(s, t):
    """Represent lists of Unicode scalars as decimal-string code points."""
    return {"s": list(map(str, s)), "t": list(map(str, t))}


def smoke_cases():
    """Exercise acceptance, each contract boundary, decoding failure and recovery."""
    value = input_value([97, 98], [98, 97])
    return [{"id": "smoke-accept", "input": value, "candidate": "1"},
            {"id": "smoke-post", "input": value, "candidate": "0"},
            {"id": "smoke-pre", "input": input_value([97] * 3001, []), "candidate": "0"},
            {"id": "smoke-malformed", "input": value, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": value, "candidate": "1"},
            {"id": "smoke-ambient", "input": value, "candidate": "1"}]


def generate(seed=180, include_pre_misses=False):
    """Yield eighty valid inputs, optionally adding length-conjunct near misses."""
    high = 2**64 - 1
    fixtures = [([], []), ([], [97]), ([97], []), ([97], [97]), ([97], [98]),
                ([97, 98], [98, 97]), ([97, 98, 99], [97, 99]),
                ([97] * 7, [97] * 5), ([97] * 7, [98] * 7),
                ([0, 0xD7FF, 0xE000, 0x10FFFF], [0x10FFFF, 0xD7FF, 0]),
                ([0x10000, 0x1F600], [0x1F600, 0x10000]),
                ([0, 0x10FFFF], [0, 0x10FFFF]),
                ([97] * 3000, []), ([], [98] * 3000),
                ([97, 98, 97, 99], [98, 97, 98, 99]),
                ([97, 98, 99, 100], [100, 99, 98, 97])]
    inputs = [(s, t, "fixture") for s, t in fixtures]
    rng = random.Random(seed)
    alphabet = [0, 97, 98, 99, 0xD7FF, 0xE000, 0x1F600, 0x10FFFF]
    for _ in range(64):
        s = rng.choices(alphabet, k=rng.randrange(8))
        t = rng.choices(alphabet, k=rng.randrange(8))
        inputs.append((s, t, "generated"))
    if include_pre_misses:
        inputs.extend([([97] * 3001, [], "pre-s-length"),
                       ([], [98] * 3001, "pre-t-length"),
                       ([97] * 3001, [98] * 3001, "pre-both-lengths")])
    for index, (s, t, origin) in enumerate(inputs):
        valid = len(s) <= 3000 and len(t) <= 3000
        correct = lcs_length(s, t) if valid else 0
        candidates = [(correct, "correct"), (correct + 1, "equality-successor"),
                      (max(0, correct - 1), "equality-predecessor"),
                      (0, "zero"), (min(len(s), len(t)), "shorter-length"),
                      (min(len(s), len(t)) + 1, "over-length"),
                      (high, "usize-last"), (high + 1, "outside-usize")]
        unique = {}
        for value, tag in candidates:
            unique.setdefault(value, []).append(tag)
        for number, (value, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "longest_common_subsequence",
                   "id": f"i{index:03d}-c{number}", "input_index": index, "seed": seed,
                   "input": input_value(s, t), "candidate": str(value), "correct": str(correct),
                   "tags": [origin, *tags]}


def machine_bounds(case, bounds):
    """List candidate and scalar representation exclusions using observed limits."""
    fields = [("candidate", int(case["candidate"]), "Usize")]
    for name in ("s", "t"):
        fields.extend((f"input.{name}[{i}]", int(value), "Scalar")
                      for i, value in enumerate(case["input"][name]))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame one candidate and both Unicode scalar lists for each native invocation."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["candidate"], str(len(case["input"]["s"])),
                      *case["input"]["s"], str(len(case["input"]["t"])), *case["input"]["t"]])
    return "\n".join(lines) + ("\n" if lines else "")
