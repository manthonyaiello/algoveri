"""Generate integer-list candidates and encode permutation certificates."""

import random

from difftest.harness.certificates import permutation_cases

EXTRA_SOURCES = ("difftest/harness/certificates.py",)
"""Shared positional certificate generation source."""


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean List Int maps to a one-based SPARKlib vector of Int32 elements. "
                      "Int32 follows Verus's signed 32-bit range; out-of-range input and candidate "
                      "elements are machine-bound exclusions. All three preconditions are total. "
                      "The judge executes both Sort and Witness_Permutation contracts. A greedy "
                      "matching assigns each candidate occurrence an unused equal zero-based input position; "
                      "unmatched occurrences receive index minus one. The certificate has candidate length. "
                      "It is a valid index permutation exactly when the candidate permutes the input.",
    "control": "The weakened control retains sortedness and equal length, dropping the permutation certificate.",
}


def smoke_cases():
    """Exercise acceptance, permutation rejection, malformed elements and recovery."""
    valid = {"v": ["1", "0", "1"]}
    correct = ["0", "1", "1"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["0", "0", "1"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=193):
    """Yield eighty total-precondition inputs with sorted and permutation near misses."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[], [0], [1], [-1], [1, 0], [0, 1], [1, 1, 1],
                [2, 1, 0, -1], [0, 1, 0, 1], [low, high], [high, low, high],
                [low], [high], [low - 1, 0], [0, high + 1],
                [low - 1, high + 1, low - 1]]
    rng = random.Random(seed)
    inputs = [(v, "fixture") for v in fixtures]
    for _ in range(64):
        v = [rng.choice([low, high, -1, 0, 1, rng.randint(-32, 32)])
             for _ in range(rng.randrange(13))]
        inputs.append((v, "generated"))
    for index, (v, origin) in enumerate(inputs):
        correct = sorted(v)
        candidates = [(correct, "correct"), (v, "unchanged"),
                      (correct[:-1], "lost-element"),
                      (sorted(correct + [0]), "extra-element"), ([], "empty")]
        if correct:
            replacement = 0 if correct[-1] != 0 else 1
            candidates.extend([(sorted(correct[:-1] + [replacement]), "changed-value"),
                               (sorted(correct[:-1] + [low - 1]), "below-Int32"),
                               (sorted(correct[:-1] + [high + 1]), "above-Int32")])
        if len(set(correct)) >= 2:
            candidates.append((list(reversed(correct)), "ordering-only"))
            candidates.append((sorted(correct[:-1] + [correct[0]]), "multiplicity-only"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(tuple(candidate), []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            candidate = list(candidate)
            yield {"schema": 1, "problem": "quick_sort", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"v": list(map(str, v))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "tags": [origin, *tags, "correct" if candidate == correct else "wrong"]}


def certificate(values, candidate):
    """Match each occurrence to an unused equal input position, or minus one on failure."""
    used = set()
    result = []
    for value in candidate:
        position = next((i for i, original in enumerate(values)
                         if original == value and i not in used), -1)
        used.add(position)
        result.append(str(position))
    return result


def machine_bounds(case, bounds):
    """List all input and output elements outside the observed Int32 range."""
    fields = [(f"input.v[{i}]", int(value)) for i, value in enumerate(case["input"]["v"])]
    fields.extend((f"candidate[{i}]", int(value)) for i, value in enumerate(case["candidate"]))
    return [{"field": field, "value": str(value), "type": "Int32",
             "first": str(bounds["Int32"][0]), "last": str(bounds["Int32"][1])}
            for field, value in fields if not bounds["Int32"][0] <= value <= bounds["Int32"][1]]


def encode_spark(cases):
    """Frame lists and their occurrence-matching index certificates for the Ada judge."""
    lines = []
    for case in cases:
        values, candidate = case["input"]["v"], case["candidate"]
        lines.extend([case["id"], case.get("control_target", "scalar"), str(len(values)), *values, str(len(candidate)), *candidate,
                      *case.get("certificate", certificate(values, candidate))])
    return "\n".join(lines) + ("\n" if lines else "")


_value_cases = generate
"""Original scalar candidate population retained without modification."""


def generate(seed=193):
    """Append isolated positional failures to the original scalar population."""
    last = -1
    for case in _value_cases(seed):
        last = max(last, case["input_index"])
        yield case
    yield from permutation_cases("quick_sort", seed, last + 1, "v", 0)


CERTIFICATE_SMOKE = True
"""Exercise named certificate failures in each environment smoke."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
