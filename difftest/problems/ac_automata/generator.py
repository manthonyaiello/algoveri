"""Generate deterministic byte patterns and candidate occurrence lists."""

import json
import random


DESCRIPTION = {
    "representation": "Lean UInt8 and SPARK U8 share the byte domain. Lean Nat pair fields "
                      "map to unsigned 64-bit Usize. Candidate fields above Usize'Last "
                      "are listed as machine bounds. Compact repetitions decode to actual arrays.",
    "control": "The control checks the original search function's soundness Post while "
               "omitting calls to the completeness lemma. The full judge invokes that "
               "unchanged lemma for every matching pattern and offset. Match bounds "
               "restrict those calls to offsets zero through the text length.",
}


def repeated(count, value):
    """Encode a repeated sequence without expanding its serialized representation."""
    return {"repeat": str(count), "value": value}


def occurrences(haystack, patterns):
    """Enumerate all matching pattern identifiers and offsets independently."""
    return [[str(pid), str(idx)] for pid, pattern in enumerate(patterns)
            for idx in range(len(haystack) + 1)
            if haystack[idx:idx + len(pattern)] == pattern and idx + len(pattern) <= len(haystack)]


def smoke_cases():
    """Exercise both contract clauses, input rejection and decoding recovery."""
    valid = {"haystack": ["1", "1"], "patterns": [["1"]]}
    correct = [["0", "0"], ["0", "1"]]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": correct[:1]},
            {"id": "smoke-pre", "input": {"haystack": [], "patterns": []}, "candidate": []},
            {"id": "smoke-malformed", "input": valid, "candidate": [["bad", "0"]]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=225):
    """Yield eighty inputs with sound, complete and targeted near-miss candidates."""
    fixtures = [([], [[]]), ([], [[0]]), ([0], [[]]), ([0], [[0]]),
                ([1, 1, 1], [[1], [1, 1], []]), ([0, 1, 0, 1], [[0, 1], [1, 0]]),
                ([0, 255, 0], [[0], [255], [0]]), ([255], [[255, 255]]),
                ([0, 1], [[], []]), ([0, 1, 2], [[2]]), ([0], [[1]]),
                ([255, 0, 255], [[255], [0, 255]])]
    rng = random.Random(seed)
    inputs = [(h, ps, "fixture") for h, ps in fixtures]
    for _ in range(64):
        h = [rng.choice([0, 1, 2, 255]) for _ in range(rng.randrange(9))]
        ps = [[rng.choice([0, 1, 2, 255]) for _ in range(rng.randrange(5))]
              for _ in range(rng.randrange(1, 5))]
        if h and rng.randrange(2):
            start = rng.randrange(len(h))
            ps[0] = h[start:start + rng.randrange(4)]
        inputs.append((h, ps, "generated"))
    for index, (h, ps, origin) in enumerate(inputs):
        haystack = list(map(str, h))
        patterns = [list(map(str, p)) for p in ps]
        correct = occurrences(haystack, patterns)
        candidates = [(correct, "correct"), (list(reversed(correct)), "reordered"),
                      (correct + correct[:1], "duplicate"), ([], "empty"),
                      (correct + [[str(len(ps)), "0"]], "invalid-pid"),
                      (correct + [["0", str(len(h) + 1)]], "offset-past-end"),
                      (correct + [["0", str(2**64)]], "offset-machine-bound"),
                      (correct + [[str(2**64), "0"]], "pid-machine-bound")]
        if correct:
            candidates.append((correct[1:], "missing-occurrence"))
        wrong_byte = next(([str(pid), str(idx)] for pid, p in enumerate(patterns)
                           for idx in range(len(haystack) + 1)
                           if idx + len(p) <= len(haystack)
                           and haystack[idx:idx + len(p)] != p), None)
        if wrong_byte:
            candidates.append((correct + [wrong_byte], "byte-mismatch"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = {tuple(p) for p in candidate} == {tuple(p) for p in correct}
            yield {"schema": 1, "problem": "ac_automata", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"haystack": haystack, "patterns": patterns}, "candidate": candidate,
                   "correct": correct, "expected_post": accepted, "tags": [origin, *tags]}
    invalid = [({"haystack": [], "patterns": []}, "no-patterns"),
               ({"haystack": repeated(1000000, "0"), "patterns": [[]]}, "text-size-limit"),
               ({"haystack": [], "patterns": repeated(1000000, [])}, "pattern-count-limit"),
               ({"haystack": [], "patterns": [repeated(1000000, "0")]}, "pattern-size-limit")]
    for index, (value, tag) in enumerate(invalid, len(inputs)):
        yield {"schema": 1, "problem": "ac_automata", "id": f"i{index:03d}-c0",
               "input_index": index, "seed": seed, "input": value, "candidate": [],
               "correct": [], "expected_pre": False, "tags": ["pre-near-miss", tag]}


def machine_bounds(case, bounds):
    """List pair fields exceeding the compiler-observed unsigned index range."""
    fields = [(f"candidate[{k}][{i}]", int(value), "Usize")
              for k, pair in enumerate(case["candidate"]) for i, value in enumerate(pair)]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_sequence(value, encode):
    """Frame an explicit sequence or one repeated element for native decoding."""
    if isinstance(value, dict):
        return ["R", value["repeat"], *encode(value["value"])]
    return ["N", str(len(value)), *(line for item in value for line in encode(item))]


def encode_spark(cases):
    """Encode byte sequences, pattern sequences and candidate pairs independently."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_sequence(case["input"]["haystack"], lambda x: [x]),
                      *wire_sequence(case["input"]["patterns"],
                                     lambda p: wire_sequence(p, lambda x: [x])),
                      str(len(case["candidate"])),
                      *(value for pair in case["candidate"] for value in pair)])
    return "\n".join(lines) + ("\n" if lines else "")
