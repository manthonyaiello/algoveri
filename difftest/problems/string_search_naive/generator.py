"""Generate byte-search cases, length near-misses and candidate offset arrays."""

import random


DESCRIPTION = {
    "representation": "Lean UInt8 and SPARK Byte both span 0..255. Lean Nat offsets map to "
                      "unsigned 64-bit Usize; positions remain zero-based while vector storage "
                      "is one-based. Order and duplicates are unrestricted. Repeated-byte "
                      "objects decode to actual arrays/vectors for length-boundary probes. "
                      "generate(seed, include_pre_near_misses=True) adds one rejected input "
                      "per strict length bound; the default batch excludes these pending #239. "
                      "The smoke separately exercises a length-bound rejection.",
    "control": "The weakened control retains both input bounds and output soundness, "
               "dropping completeness; missing-match candidates expose it.",
}


def smoke_cases():
    """Exercise both contracts, malformed input, recovery and ambient isolation."""
    valid = {"haystack": ["0"], "needle": ["0"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": ["0"]},
            {"id": "smoke-post", "input": valid, "candidate": []},
            {"id": "smoke-pre", "input": {"haystack": [],
             "needle": {"repeat": "0", "size": "1000000"}}, "candidate": []},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": ["0"]},
            {"id": "smoke-ambient", "input": valid, "candidate": ["0"]}]


def matches(haystack, needle):
    """Enumerate every matching boundary, including empty-pattern boundaries."""
    return [i for i in range(len(haystack) - len(needle) + 1)
            if haystack[i:i + len(needle)] == needle]


def generate(seed=183, include_pre_near_misses=False):
    """Yield deterministic valid inputs and optional one-conjunct length rejections."""
    fixtures = [([], []), ([], [0]), ([0], []), ([0], [0]), ([0], [1]),
                ([0, 0, 0], [0, 0]), ([0, 1, 0, 1, 0], [0, 1, 0]),
                ([0, 255, 0, 255], [0, 255]), ([0, 255], [0, 255]),
                ([255, 0], [0]), ([0, 255], [255]), ([1], [1, 1]),
                ([255] * 8, [255]), ([0, 1, 2], []),
                ([0, 1, 2], [1, 2]), ([0, 1, 2], [0, 1])]
    rng = random.Random(seed)
    inputs = [(h, n, "fixture") for h, n in fixtures]
    for _ in range(64):
        haystack = [rng.choice([0, 1, 255, rng.randrange(256)])
                    for _ in range(rng.randrange(17))]
        if haystack and rng.choice([True, False]):
            start = rng.randrange(len(haystack) + 1)
            needle = haystack[start:start + rng.randrange(6)]
        else:
            needle = [rng.choice([0, 1, 255, rng.randrange(256)])
                      for _ in range(rng.randrange(7))]
        inputs.append((haystack, needle, "generated"))
    for index, (haystack, needle, source) in enumerate(inputs):
        correct = matches(haystack, needle)
        candidates = {}

        def add(candidate, tag):
            """Combine coverage tags for equal candidate arrays."""
            candidates.setdefault(tuple(candidate), []).append(tag)

        add(correct, "correct")
        add(list(reversed(correct)), "permuted-correct")
        add(correct + correct[:1], "duplicate-correct")
        add([], "empty")
        if correct:
            add(correct[1:], "missing-match")
        wrong = [i for i in range(len(haystack) + 1) if i not in correct]
        if wrong:
            add(correct + [wrong[0]], "nonmatching-offset")
        if needle and len(needle) <= len(haystack):
            add(correct + [len(haystack) - len(needle) + 1], "overrunning-match")
        add(correct + [len(haystack) + 1], "outside-haystack")
        add(correct + [2**64 - 1], "usize-last")
        add(correct + [2**64], "above-usize")
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "string_search_naive",
                   "id": f"i{index:03d}-c{number:02d}", "input_index": index, "seed": seed,
                   "input": {"haystack": list(map(str, haystack)), "needle": list(map(str, needle))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_post": set(candidate) == set(correct), "tags": [source, *tags]}
    if include_pre_near_misses:
        for index, field in enumerate(("haystack", "needle"), len(inputs)):
            initial = {"haystack": [], "needle": ["1"]}
            initial[field] = {"repeat": "0", "size": "1000000"}
            yield {"schema": 1, "problem": "string_search_naive", "id": f"i{index:03d}-pre",
                   "input_index": index, "seed": seed, "input": initial,
                   "candidate": [], "correct": [], "expected_post": False,
                   "tags": ["pre-near-miss", field + "-length"]}


def machine_bounds(case, bounds):
    """List scalar representation exclusions separately from contract decisions."""
    fields = [(f"candidate[{i}]", int(value), "Usize")
              for i, value in enumerate(case["candidate"])]
    for name in ("haystack", "needle"):
        values = case["input"][name]
        if isinstance(values, dict):
            fields.append((f"input.{name}.repeat", int(values["repeat"]), "Byte"))
        else:
            fields.extend((f"input.{name}[{i}]", int(value), "Byte")
                          for i, value in enumerate(values))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame offset arrays and explicit or repeated byte vectors for the Ada judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], str(len(case["candidate"])), *case["candidate"]])
        for name in ("haystack", "needle"):
            values = case["input"][name]
            if isinstance(values, dict):
                lines.extend(["R", values["size"], values["repeat"]])
            else:
                lines.extend(["V", str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
