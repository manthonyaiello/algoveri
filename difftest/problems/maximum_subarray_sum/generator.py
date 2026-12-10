"""Generate finite interval sums and frame candidate outputs for the native judge."""

import random


DESCRIPTION = {
    "representation": "Lean List Int maps in order to a one-based vector of I32; "
                      "the candidate Int maps to I64. Both contracts include empty intervals "
                      "and require 1 through 100000 elements. Full candidate comparisons use "
                      "lengths 1 through 16. Length fixtures 0, 100000, 100001 and 100002 "
                      "exercise both precondition bounds. The 100000-element zero list "
                      "uses candidate -1, refuted by its empty interval. "
                      "I32/I64 representation bounds follow Verus and are listed separately.",
    "control": "The weakened control retains the original length precondition and every "
               "interval upper bound, dropping attainment of the candidate by an interval.",
}


def interval_sums(seq):
    """Compute every contiguous sum, retaining the empty sum, with unbounded integers."""
    sums = [0]
    for start in range(len(seq)):
        total = 0
        for value in seq[start:]:
            total += value
            sums.append(total)
    return sums


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed data and recovery."""
    valid = {"seq": ["-2", "3", "-1"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": "3"},
            {"id": "smoke-post", "input": valid, "candidate": "4"},
            {"id": "smoke-pre", "input": {"seq": []}, "candidate": "0"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "3"},
            {"id": "smoke-ambient", "input": valid, "candidate": "3"}]


def generate(seed=173):
    """Pair small candidate comparisons with scalar and precondition boundary cases."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[0], [-1], [1], [-2, -1, -3], [1, 2, 3], [-2, 3, -1, 3, -5],
                [0, 0, 0], [5, -5, 5], [low], [high], [low, high], [high, high],
                [low - 1], [high + 1], [-(2**63) - 1], [2**63]]
    rng = random.Random(seed)
    inputs = [(seq, "fixture") for seq in fixtures]
    for _ in range(64):
        seq = [rng.choice([low, high, -1, 0, 1, rng.randint(-20, 20)])
               for _ in range(rng.randint(1, 16))]
        inputs.append((seq, "generated"))
    for index, (seq, origin) in enumerate(inputs):
        sums = interval_sums(seq)
        correct = max(sums)
        candidates = [(correct, "correct"), (correct - 1, "below-maximum"),
                      (correct + 1, "unattained-upper-bound"), (0, "empty-sum"),
                      (min(sums), "minimum-sum"), (sum(seq), "whole-sequence")]
        if origin == "fixture":
            candidates.extend([(-(2**63), "i64-first"), (2**63 - 1, "i64-last"),
                               (-(2**63) - 1, "below-i64"), (2**63, "above-i64")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            upper = all(value <= candidate for value in sums)
            attained = candidate in sums
            tags += ["upper-holds" if upper else "upper-fails",
                     "attained" if attained else "unattained"]
            yield {"schema": 1, "problem": "maximum_subarray_sum", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"seq": list(map(str, seq))},
                   "candidate": str(candidate), "correct": str(correct),
                   "tags": [origin, *tags, "correct" if candidate == correct else "wrong"]}
    for offset, size in enumerate((0, 100000, 100001, 100002)):
        accepted = 0 < size <= 100000
        yield {"schema": 1, "problem": "maximum_subarray_sum", "id": f"length-{size}",
               "input_index": len(inputs) + offset, "seed": seed,
               "input": {"seq": ["0"] * size}, "candidate": "-1", "correct": "0",
               "expected_pre": accepted, "tags": ["length-boundary", "empty-interval-refutation"]}


def machine_bounds(case, bounds):
    """Report each input element or candidate outside its compiler-observed scalar type."""
    fields = [(f"input.seq[{i}]", int(value), "I32")
              for i, value in enumerate(case["input"]["seq"])]
    fields.append(("candidate", int(case["candidate"]), "I64"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields
            if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each case as its ID, candidate sum, length and ordered input elements."""
    lines = []
    for case in cases:
        values = case["input"]["seq"]
        lines.extend([case["id"], case["candidate"], str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
