"""Generate finite integer lists and candidate sorted permutations."""

from collections import Counter
import random

from difftest.harness.certificates import permutation_cases

EXTRA_SOURCES = ("difftest/harness/certificates.py",)
"""Shared positional certificate generation source."""


TOTAL_PRECONDITION_ARMS = {"lean", "spark", "control"}

DESCRIPTION = {
    "representation": "Lean List Int maps to a one-based SPARK vector of I32 values. "
                      "Every input and candidate element is checked against the observed I32 range. "
                      "List lengths map to Natural. The input predicates are total. "
                      "The judge calls Sort and its ghost Witness_Permutation; a greedy matching "
                      "of unused source positions supplies the certificate, with zero on a missing match.",
    "control": "The weakened control keeps output ordering and length equality, "
               "dropping the permutation certificate contract.",
}


def smoke_cases():
    """Exercise acceptance, multiplicity rejection, malformed data and recovery."""
    valid = {"seq": ["1", "0", "1"]}
    correct = ["0", "1", "1"]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["0", "0", "1"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=191):
    """Yield eighty inputs with correct results and near misses for each output clause."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[], [0], [1, 0], [0, 1], [1, 1, 1], [1, 0, 1],
                [-2, 0, -2, 3], [low], [high], [high, low, 0],
                [low, low, high, high], [low - 1], [high + 1],
                [low - 1, 0, high + 1], list(range(16)), list(range(15, -1, -1))]
    rng = random.Random(seed)
    inputs = [(seq, "fixture") for seq in fixtures]
    for _ in range(64):
        seq = [rng.choice([low, high, -1, 0, 1, rng.randint(-100, 100)])
               for _ in range(rng.randrange(17))]
        inputs.append((seq, "generated"))
    for index, (seq, origin) in enumerate(inputs):
        correct = sorted(seq)
        candidates = [(correct, "correct"), (list(reversed(correct)), "ordering"),
                      (correct[:-1], "lost-element"),
                      (sorted(correct + [0]), "extra-element")]
        if correct:
            changed = correct.copy()
            changed[0] = 0 if changed[0] != 0 else 1
            candidates.append((sorted(changed), "changed-value"))
            candidates.append(([low - 1, *correct[1:]], "candidate-below-I32"))
            candidates.append(([*correct[:-1], high + 1], "candidate-above-I32"))
        if len(set(correct)) > 1:
            changed = correct.copy()
            changed[0] = changed[-1]
            candidates.append((sorted(changed), "changed-multiplicity"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(tuple(candidate), []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            accepted = (all(a <= b for a, b in zip(candidate, candidate[1:]))
                        and Counter(candidate) == Counter(seq))
            yield {"schema": 1, "problem": "insertion_sort", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"seq": list(map(str, seq))},
                   "candidate": list(map(str, candidate)), "correct": list(map(str, correct)),
                   "expected_post": accepted,
                   "tags": [origin, *tags, "accepted" if accepted else "rejected"]}


def machine_bounds(case, bounds):
    """List out-of-range values and lengths on either side of the candidate pair."""
    fields = [("input.seq.length", len(case["input"]["seq"]), "Natural"),
              ("candidate.length", len(case["candidate"]), "Natural")]
    for path, values in (("input.seq", case["input"]["seq"]), ("candidate", case["candidate"])):
        fields.extend((f"{path}[{i}]", int(value), "I32") for i, value in enumerate(values))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each input and candidate as a length followed by integer lines."""
    lines = []
    for case in cases:
        initial, candidate = case["input"]["seq"], case["candidate"]
        lines.extend([case["id"], case.get("control_target", "scalar"), str(len(initial)), *initial, str(len(candidate)), *candidate])
        if "certificate" in case:
            lines.extend(case["certificate"])
    return "\n".join(lines) + ("\n" if lines else "")


_value_cases = generate
"""Original scalar candidate population retained without modification."""


def generate(seed=191):
    """Append isolated positional failures to the original scalar population."""
    last = -1
    for case in _value_cases(seed):
        last = max(last, case["input_index"])
        yield case
    yield from permutation_cases("insertion_sort", seed, last + 1, "seq", 1)


CERTIFICATE_SMOKE = True
"""Exercise named certificate failures in each environment smoke."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
