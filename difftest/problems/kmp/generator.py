"""Generate byte-pattern candidates, preserving ordering and duplicate freedom."""

import random


DESCRIPTION = {
    "representation": "Lean UInt8 and SPARK U8 both represent bytes 0..255. "
                      "Lean result Nat maps to Usize (Unsigned_64); oversized offsets are exclusions. "
                      "Array positions map to vector index i + 1; match offsets stay zero-based. "
                      "Repeated-byte objects expand exactly in both adapters. "
                      "Size boundaries exercise acceptance at 999999 and rejection at 1000000.",
    "control": "The weakened control executes the original soundness contract but omits "
               "the completeness lemma checks. Missing matches expose the weakening.",
}


def repeated(size, value=0):
    """Represent an exact repeated-byte array without a million JSON elements."""
    return {"size": str(size), "repeat": str(value)}


def smoke_cases():
    """Exercise soundness, size rejection, malformed candidates and recovery."""
    valid = {"haystack": ["0"], "needle": ["0"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": ["0"]},
            {"id": "smoke-post", "input": valid, "candidate": ["1"]},
            {"id": "smoke-pre", "input": {"haystack": repeated(1000000), "needle": []},
             "candidate": []},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": ["0"]},
            {"id": "smoke-ambient", "input": valid, "candidate": ["0"]}]


def matches(haystack, needle):
    """Enumerate every occurrence, including the final offset for an empty needle."""
    return [i for i in range(len(haystack) + 1)
            if i + len(needle) <= len(haystack) and haystack[i:i + len(needle)] == needle]


def generate(seed=184, include_pre_near_misses=True):
    """Yield byte-pattern candidates and independent size-boundary decisions."""
    fixtures = [([], []), ([], [0]), ([0], []), ([0], [0]), ([0], [1]),
                ([0, 0, 0], [0, 0]), ([1, 2, 1, 2, 1], [1, 2, 1]),
                ([255, 0, 255], [255]), ([0, 255], [0, 255]),
                ([0], [0, 0]), ([1, 2, 3], []), ([1, 2, 3], [3]),
                ([1, 2, 3], [1]), ([1, 2, 3], [4]),
                ([0] * 16, [0]), ([255] * 16, [255] * 4)]
    rng = random.Random(seed)
    inputs = [(haystack, needle, "fixture") for haystack, needle in fixtures]
    for _ in range(64):
        haystack = [rng.choice([0, 1, 2, 255]) for _ in range(rng.randrange(17))]
        start = rng.randrange(len(haystack) + 1)
        needle = (haystack[start:start + rng.randrange(6)] if rng.choice([True, False])
                  else [rng.choice([0, 1, 2, 255]) for _ in range(rng.randrange(7))])
        inputs.append((haystack, needle, "generated"))
    for index, (haystack, needle, origin) in enumerate(inputs):
        correct = matches(haystack, needle)
        candidates = [(correct, "correct-ascending"), (correct[::-1], "correct-reversed"),
                      (correct + correct, "correct-duplicates"), ([], "empty")]
        if correct:
            candidates.append((correct[:-1], "missing-match"))
        nonmatch = next((i for i in range(len(haystack) + 1) if i not in correct), None)
        if nonmatch is not None:
            candidates.append((correct + [nonmatch], "nonmatch-offset"))
        candidates.extend([(correct + [len(haystack) + 1], "past-text"),
                           (correct + [2**64 - 1], "usize-last"),
                           (correct + [2**64], "outside-usize")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(tuple(candidate), []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            accepted = set(candidate) == set(correct)
            yield {"schema": 1, "problem": "kmp", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"haystack": list(map(str, haystack)), "needle": list(map(str, needle))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_post": accepted,
                   "tags": [origin, *tags, "correct" if accepted else "wrong"]}
    if include_pre_near_misses:
        for index, field in enumerate(("haystack", "needle"), 80):
            value = {"haystack": [], "needle": []}
            value[field] = repeated(1000000)
            yield {"schema": 1, "problem": "kmp", "id": f"i{index:03d}-pre",
                   "input_index": index, "seed": seed, "input": value,
                   "candidate": [], "correct": [], "expected_pre": False,
                   "tags": ["pre-near-miss", field + "-size"]}
    boundaries = [({"haystack": repeated(999999), "needle": ["1"]}, [], "haystack-size"),
                  ({"haystack": [], "needle": repeated(999999)}, [], "needle-size"),
                  ({"haystack": repeated(999999), "needle": repeated(999999)},
                   ["0"], "both-sizes")]
    for index, (value, candidate, tag) in enumerate(boundaries, 82 if include_pre_near_misses else 80):
        yield {"schema": 1, "problem": "kmp", "id": f"i{index:03d}-limit",
               "input_index": index, "seed": seed, "input": value,
               "candidate": candidate, "correct": candidate,
               "expected_pre": True, "expected_post": True,
               "tags": ["pre-boundary-accept", tag, "correct"]}


def machine_bounds(case, bounds):
    """List all unrepresentable result offsets against compiler-observed Usize."""
    return [{"field": f"candidate[{index}]", "value": value, "type": "Usize",
             "first": str(bounds["Usize"][0]), "last": str(bounds["Usize"][1])}
            for index, value in enumerate(case["candidate"])
            if not bounds["Usize"][0] <= int(value) <= bounds["Usize"][1]]


def wire_bytes(value):
    """Frame explicit or repeated bytes for exact native reconstruction."""
    if isinstance(value, dict):
        return ["R", value["size"], value["repeat"]]
    return ["A", str(len(value)), *value]


def encode_spark(cases):
    """Encode a single independently framed candidate and its byte arrays."""
    lines = []
    for case in cases:
        lines.extend([case["id"], str(len(case["candidate"])), *case["candidate"],
                      *wire_bytes(case["input"]["haystack"]),
                      *wire_bytes(case["input"]["needle"])])
    return "\n".join(lines) + ("\n" if lines else "")
