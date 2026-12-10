"""Generate heap candidates, preserving order and integer multiplicity."""

from collections import Counter
import heapq
import random


DESCRIPTION = {
    "representation": "Lean list positions map to the active SPARK prefix at index i + 1. "
                      "Input backing storage has one additional zero-valued spare slot; "
                      "candidate storage is its complete active list. Lean Int maps to U32. "
                      "Negative and above-U32 values are machine-bound exclusions.",
    "control": "The weakened control retains the original precondition, output heap property "
               "and length increment, dropping multiset equality.",
}


def is_heap(values):
    """Check every non-root value against its parent."""
    return all(values[i] <= values[(i - 1) // 2] for i in range(1, len(values)))


def arranged(values):
    """Choose a heap-shaped permutation for a finite multiset."""
    negated = [-x for x in values]
    heapq.heapify(negated)
    return [-x for x in negated]


def smoke_cases():
    """Exercise acceptance, Pre/Post rejection, malformed data and recovery."""
    valid = {"heap": ["2", "1"], "v": "3"}
    correct = ["3", "1", "2"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["4", "1", "2"]},
            {"id": "smoke-pre", "input": {"heap": ["1", "2"], "v": "3"},
             "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=200, include_near_misses=True):
    """Yield valid inputs and near misses for both precondition conjuncts."""
    high = 2**32 - 1
    fixtures = [([], 0), ([], high), ([], -1), ([], high + 1),
                ([0], 0), ([1], 2), ([2], 1), ([3, 3, 3], 3),
                ([high, 0], high), ([high, high], 0),
                ([0, -1], 0), ([high + 1, 0], 1),
                ([0], -1), ([0], high + 1), ([1] * 1022, 1),
                ([7, 6, 5, 4, 3, 2, 1], 0)]
    rng = random.Random(seed)
    inputs = [(h, v, "fixture") for h, v in fixtures]
    for _ in range(64):
        values = [rng.choice([0, 1, high, rng.randrange(32)])
                  for _ in range(rng.randrange(17))]
        inputs.append((arranged(values), rng.choice([0, high, rng.randrange(32)]), "generated"))
    if include_near_misses:
        inputs.extend([([0, 1], 0, "pre-order"), ([0] * 1023, 0, "pre-capacity")])
    for index, (h, v, origin) in enumerate(inputs):
        expected = h + [v]
        correct = sorted(expected, reverse=True)
        candidates = [(correct, "correct-sorted"), (arranged(expected), "correct-arranged"),
                      (h, "length-short"), ([], "empty"),
                      (correct + [0], "length-long"),
                      (sorted(correct[:-1] + [max(correct) + 1], reverse=True), "wrong-multiset")]
        if len(correct) > 1 and correct[0] != correct[-1]:
            wrong_order = list(correct)
            wrong_order[0], wrong_order[-1] = wrong_order[-1], wrong_order[0]
            candidates.append((wrong_order, "heap-order"))
        if len(set(correct)) > 1:
            changed = list(correct)
            changed[-1] = correct[0]
            candidates.append((sorted(changed, reverse=True), "multiplicity"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(tuple(candidate), []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            accepted = (is_heap(candidate) and len(candidate) == len(h) + 1
                        and Counter(candidate) == Counter(expected))
            yield {"schema": 1, "problem": "maxheap_push", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"heap": list(map(str, h)), "v": str(v)},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_pre": is_heap(h) and len(h) < 1023,
                   "expected_post": accepted, "tags": [origin, *tags, "correct" if accepted else "wrong"]}


def machine_bounds(case, bounds):
    """List every insertion, stored or candidate value outside observed U32 bounds."""
    fields = [("input.v", case["input"]["v"])]
    fields.extend((f"input.heap[{i}]", value) for i, value in enumerate(case["input"]["heap"]))
    fields.extend((f"candidate[{i}]", value) for i, value in enumerate(case["candidate"]))
    return [{"field": field, "value": value, "type": "U32",
             "first": str(bounds["U32"][0]), "last": str(bounds["U32"][1])}
            for field, value in fields if not bounds["U32"][0] <= int(value) <= bounds["U32"][1]]


def encode_spark(cases):
    """Frame each active list, adding one spare input backing slot in the judge."""
    lines = []
    for case in cases:
        h = case["input"]["heap"]
        result = case["candidate"]
        lines.extend([case["id"], case["input"]["v"], str(len(h)), *h,
                      str(len(result)), *result])
    return "\n".join(lines) + ("\n" if lines else "")
