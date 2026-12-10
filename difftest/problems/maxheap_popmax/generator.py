"""Generate heap removals with exact multiplicity and independently judged outputs."""

from collections import Counter
import json
import random


DESCRIPTION = {
    "representation": "Lean List Int maps to U32 backing storage with logical length "
                      "equal to the list length. Negative elements and elements above "
                      "U32'Last are machine-bound exclusions. SPARK additionally caps "
                      "logical length at 1023; fixtures include lengths 1023 and 1024.",
    "control": "The weakened control keeps the original Pre, output length, maximality "
               "and multiset difference, dropping output heap ordering.",
}


def ordered(values):
    """Check each child against its zero-based parent."""
    return all(values[i] <= values[(i - 1) // 2] for i in range(1, len(values)))


def candidate(values, maximum):
    """Serialize a candidate heap and returned maximum using decimal integers."""
    return {"storage": list(map(str, values)), "max": str(maximum)}


def valid_output(values, output):
    """Check every output conjunct using a counting oracle."""
    remaining = list(map(int, output["storage"]))
    maximum = int(output["max"])
    return (ordered(remaining) and len(remaining) == len(values) - 1
            and all(maximum >= x for x in values)
            and Counter(remaining) == Counter(values) - Counter([maximum]))


def smoke_cases():
    """Exercise both contract rejections, decoding failure and recovery."""
    initial = {"storage": ["3", "2", "1"]}
    correct = candidate([2, 1], 3)
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": candidate([1, 2], 3)},
            {"id": "smoke-pre", "input": {"storage": []}, "candidate": candidate([], 0)},
            {"id": "smoke-malformed", "input": initial, "candidate": candidate([], "invalid")},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=201, include_pre_misses=True):
    """Yield deterministic inputs and candidate removals, optionally including invalid inputs."""
    high = 2**32 - 1
    fixtures = [[0], [1], [high], [-1], [high + 1], [1, 0], [1, 1],
                [3, 2, 1], [5, 4, 3, 2, 1], [3, 3, 3, 2, 2, 1],
                [high, high, 0], [1, 0, -1], [high + 1, high, 0],
                [0] * 1023, [0] * 1024, [4, 4, 4, 4],
                [5, 3, 4, 1, 2], [9, 7, 8, 1, 2, 5, 6]]
    rng = random.Random(seed)
    inputs = [(xs, "fixture") for xs in fixtures]
    for _ in range(48):
        xs = sorted([rng.randrange(16) for _ in range(rng.randrange(1, 17))], reverse=True)
        inputs.append((xs, "generated"))
    if include_pre_misses:
        inputs.extend([([], "empty-input"), ([0, 1], "unordered-input"),
                       ([3, 2, 1, 4], "deep-unordered-input")])
    for index, (xs, origin) in enumerate(inputs):
        expected_pre = bool(xs) and ordered(xs)
        maximum = max(xs, default=0)
        remaining = list(xs)
        if remaining:
            remaining.remove(maximum)
        remaining.sort(reverse=True)
        correct = candidate(remaining, maximum)
        alternatives = [(correct, "correct-descending")]
        lesser = next((x for x in xs if x < maximum), None)
        if lesser is not None:
            other = list(xs)
            other.remove(lesser)
            alternatives.append((candidate(sorted(other, reverse=True), lesser), "nonmaximum-removal"))
        sibling = list(remaining)
        if len(sibling) >= 3:
            sibling[1], sibling[2] = sibling[2], sibling[1]
            tag = "correct-sibling-permutation" if ordered(sibling) else "sibling-ordering-violation"
            alternatives.append((candidate(sibling, maximum), tag))
        if len(set(remaining)) >= 2:
            alternatives.append((candidate(sorted(remaining), maximum), "ordering-violation"))
        alternatives.extend([
            (candidate(remaining, maximum + 1), "maximum-too-large"),
            (candidate(remaining, maximum - 1), "maximum-too-small"),
            (candidate(remaining + [maximum], maximum), "wrong-length"),
            (candidate(remaining[:-1], maximum), "lost-element"),
        ])
        if remaining:
            altered = list(remaining)
            altered[-1] = 0 if altered[-1] != 0 else 1
            altered.sort(reverse=True)
            alternatives.append((candidate(altered, maximum), "wrong-multiplicity"))
        unique = {}
        for output, tag in alternatives:
            unique.setdefault(json.dumps(output), (output, []))[1].append(tag)
        for number, (output, tags) in enumerate(unique.values()):
            accepted = expected_pre and valid_output(xs, output)
            yield {"schema": 1, "problem": "maxheap_popmax", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"storage": list(map(str, xs))},
                   "candidate": output, "correct": correct, "expected_pre": expected_pre,
                   "expected_post": accepted,
                   "tags": [origin, *tags, "correct" if accepted else "wrong"]}


def machine_bounds(case, bounds):
    """List every element, returned value and logical length outside its machine range."""
    fields = [("candidate.max", int(case["candidate"]["max"]), "U32")]
    for path, values in [("input.storage", case["input"]["storage"]),
                         ("candidate.storage", case["candidate"]["storage"])]:
        fields.append((path + ".length", len(values), "Usize"))
        fields.extend((f"{path}[{i}]", int(value), "U32") for i, value in enumerate(values))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame input storage, candidate storage and returned maximum for each native process."""
    lines = []
    for case in cases:
        initial = case["input"]["storage"]
        output = case["candidate"]
        lines.extend([case["id"], str(len(initial)), *initial,
                      str(len(output["storage"])), *output["storage"], output["max"]])
    return "\n".join(lines) + ("\n" if lines else "")
