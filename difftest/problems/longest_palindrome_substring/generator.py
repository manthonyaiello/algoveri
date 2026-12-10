"""Generate byte strings and candidate ranges for both substring judges."""

import random


DESCRIPTION = {
    "representation": "Lean UInt8 and SPARK U8 share the byte domain 0..255. "
    "Lean Nat offsets and lengths map to Usize (0..2**64-1), following Verus. "
    "Candidates outside Usize are listed as machine-bound exclusions. "
    "Offsets are zero-based and SPARK vectors store bytes at index offset+1. "
    "The gated population includes a repeated-byte input one byte past the size bound.",
    "control": "The weakened control keeps the original size precondition, candidate range "
    "and palindrome clauses, dropping maximality.",
}


def pair(start, length):
    """Encode a zero-based start and length as decimal strings."""
    return {"start": str(start), "length": str(length)}


def slices(values):
    """Enumerate every valid palindromic range, including empty ranges."""
    return [(start, length) for start in range(len(values) + 1)
            for length in range(len(values) - start + 1)
            if values[start:start + length] == values[start:start + length][::-1]]


def smoke_cases():
    """Exercise both contract failures and the shared error-recovery protocol."""
    valid = {"input": {"s": ["0", "1", "0"]}, "candidate": pair(0, 3)}
    return [{"id": "smoke-accept", **valid},
            {"id": "smoke-post", "input": valid["input"], "candidate": pair(0, 1)},
            {"id": "smoke-pre", "input": {"s": {"repeat": "1000001", "value": "0"}},
             "candidate": pair(0, 0)},
            {"id": "smoke-malformed", "input": valid["input"],
             "candidate": {"start": "invalid", "length": "0"}},
            {"id": "smoke-after-malformed", **valid},
            {"id": "smoke-ambient", **valid}]


def generate(seed=182, include_pre_near_misses=True):
    """Yield seeded inputs, candidate ranges and the optional size-bound near-miss."""
    fixtures = [[], [0], [255], [0, 255], [0, 0], [0, 1, 0], [0, 1, 1, 0],
                [1, 2, 1, 3, 1, 2, 1], [0, 1, 2, 3], [255, 0, 255, 0],
                [7] * 8, [0, 255, 1, 255, 0], [1, 2, 3, 2],
                [1, 2, 1, 4, 2, 3, 2], [0, 1, 2, 3, 3, 2, 1, 0],
                [255, 254, 253, 254, 255]]
    rng = random.Random(seed)
    inputs = fixtures + [[rng.choice([0, 1, 2, 255, rng.randrange(256)])
                          for _ in range(rng.randrange(13))] for _ in range(64)]
    for index, values in enumerate(inputs):
        palindromes = slices(values)
        best = max(length for _, length in palindromes)
        correct = [(start, length) for start, length in palindromes if length == best]
        candidates = {}

        def add(candidate, tag):
            """Combine coverage tags when candidate ranges coincide."""
            candidates.setdefault(candidate, []).append(tag)

        for candidate in correct[:3]:
            add(candidate, "correct")
        for candidate in [(0, 0), (len(values), 0), (0, 1), (0, len(values)),
                          (len(values) + 1, 0), (0, len(values) + 1),
                          (2**64, 0), (0, 2**64)]:
            add(candidate, "boundary")
        if values:
            add((len(values), 1), "sum-out-of-range")
        suboptimal = next((p for p in palindromes if p[1] < best), None)
        if suboptimal is not None:
            add(suboptimal, "nonmaximal-palindrome")
        almost_best = next((p for p in palindromes if p[1] == best - 1), None)
        if almost_best is not None:
            add(almost_best, "best-minus-one-palindrome")
        nonpalindrome = next(((a, b) for a in range(len(values))
                              for b in range(max(2, best), len(values) - a + 1)
                              if values[a:a + b] != values[a:a + b][::-1]), None)
        if nonpalindrome is not None:
            add(nonpalindrome, "nonpalindrome")
        for ordinal, ((start, length), tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "longest_palindrome_substring",
                   "id": f"i{index:03d}-c{ordinal:02d}", "input_index": index, "seed": seed,
                   "input": {"s": list(map(str, values))}, "candidate": pair(start, length),
                   "correct": pair(*correct[0]),
                   "expected_pre": True,
                   "expected_post": (start, length) in correct,
                   "tags": ["fixture" if index < len(fixtures) else "generated", *tags]}
    if include_pre_near_misses:
        yield {"schema": 1, "problem": "longest_palindrome_substring", "id": "size-one-past",
               "input_index": len(inputs), "seed": seed,
               "input": {"s": {"repeat": "1000001", "value": "0"}},
               "candidate": pair(0, 0), "correct": pair(0, 0),
               "expected_pre": False, "expected_post": None,
               "tags": ["pre-size-near-miss"]}


def machine_bounds(case, bounds):
    """List candidate coordinates outside the compiler-observed Usize range."""
    first, last = bounds["Usize"]
    return [{"field": "candidate." + field, "value": value, "type": "Usize",
             "first": str(first), "last": str(last)}
            for field, value in case["candidate"].items() if not first <= int(value) <= last]


def encode_spark(cases):
    """Frame explicit or repeated byte strings after each candidate pair."""
    lines = []
    for case in cases:
        values = case["input"]["s"]
        lines.extend([case["id"], case["candidate"]["start"], case["candidate"]["length"]])
        if isinstance(values, dict):
            lines.extend(["R", values["repeat"], values["value"]])
        else:
            lines.extend(["A", str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
