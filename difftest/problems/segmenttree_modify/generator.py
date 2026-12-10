"""Generate interval trees, point updates and candidates with precise scalar bounds."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for values, indices and endpoints. "
                      "Each node is [value, low, high, left, right], with null children. "
                      "Negative and above-U64 scalars are listed as machine bounds.",
    "control": "The weakened control retains the input contract, output validity and "
               "endpoints while dropping the pointwise update and frame condition.",
}


def build(values, low=0):
    """Build the unique midpoint-partitioned tree for a nonempty leaf sequence."""
    high = low + len(values)
    if len(values) == 1:
        return [str(values[0]), str(low), str(high), None, None]
    middle = len(values) // 2
    left, right = build(values[:middle], low), build(values[middle:], low + middle)
    return [str(max(int(left[0]), int(right[0]))), str(low), str(high), left, right]


def smoke_cases():
    """Exercise acceptance, both contract rejections and decoding recovery."""
    initial = {"tree": build([1, 2]), "idx": "0", "v": "3"}
    correct = build([3, 2])
    bad = {**initial, "idx": "2"}
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": build([1, 2])},
            {"id": "smoke-pre", "input": bad, "candidate": correct},
            {"id": "smoke-malformed", "input": initial,
             "candidate": ["invalid", "0", "1", None, None]},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=205, include_pre_near_misses=False):
    """Yield eighty valid inputs and optionally conjunct-specific input near misses."""
    high = 2**64 - 1
    fixtures = [([0], 0, 0, 0), ([1], 0, 0, 2), ([1, 2], 0, 0, 3),
                ([1, 2], 0, 1, 0), ([0, 0, 0], 3, 4, 1),
                ([high, 0], 0, 1, high), ([high + 1], 0, 0, 1),
                ([0], 0, 0, high + 1), ([1, 2], high - 2, high - 1, 0),
                ([1], high, high, 2), ([0], high + 1, high + 1, 1),
                ([2, 2, 2, 2], 0, 2, 2), ([3, 1, 4], 5, 7, 9),
                (list(range(8)), 0, 0, 8), (list(range(8)), 0, 7, 0),
                ([high], 0, 0, high)]
    rng = random.Random(seed)
    inputs = [(build(a, lo), a, lo, idx, v, "fixture") for a, lo, idx, v in fixtures]
    for _ in range(64):
        a = [rng.randrange(16) for _ in range(rng.randrange(1, 9))]
        lo = rng.randrange(8)
        inputs.append((build(a, lo), a, lo, rng.randrange(lo, lo + len(a)),
                       rng.choice([0, high, rng.randrange(16)]), "generated"))
    if include_pre_near_misses:
        for tag in ("negative-v", "negative-low", "empty-range", "negative-node-value",
                    "leaf-width", "one-child", "child-low", "child-mid-left",
                    "child-mid-right", "child-high", "child-invariant", "maximum",
                    "index-below", "index-at-high"):
            t, a, lo, idx, v = build([1, 2]), [1, 2], 0, 0, 3
            if tag == "negative-v": v = -1
            elif tag == "negative-low": t = build([1, 2], -1)
            elif tag == "empty-range": t[2] = t[1]
            elif tag == "negative-node-value": t[0] = "-1"
            elif tag == "leaf-width": t = ["1", "0", "2", None, None]
            elif tag == "one-child": t[4] = None
            elif tag == "child-low": t[3][1] = "1"
            elif tag == "child-mid-left": t[3][2] = "2"
            elif tag == "child-mid-right": t[4][1] = "0"
            elif tag == "child-high": t[4][2] = "3"
            elif tag == "child-invariant": t[3][0] = "-1"
            elif tag == "maximum": t[0] = "3"
            elif tag == "index-below": idx = -1
            elif tag == "index-at-high": idx = 2
            inputs.append((t, a, lo, idx, v, "pre-" + tag))
    for index, (t, a, lo, idx, v, origin) in enumerate(inputs):
        values = list(a)
        if lo <= idx < lo + len(a):
            values[idx - lo] = v
        correct = build(values, lo)
        candidates = [(correct, "correct", True)]
        wrong_values = list(values)
        wrong_values[max(0, min(idx - lo, len(a) - 1))] = v + 1
        candidates.append((build(wrong_values, lo), "wrong-update", False))
        if len(a) > 1:
            wrong_frame = list(values)
            other = (idx - lo + 1) % len(a)
            wrong_frame[other] += 1
            candidates.append((build(wrong_frame, lo), "wrong-frame", False))
        candidates.append((build(values, lo + 1), "shifted-endpoints", False))
        invalid = copy.deepcopy(correct)
        invalid[2] = str(int(invalid[2]) + 1)
        candidates.append((invalid, "invalid-output-range", False))
        if len(a) > 1:
            invalid = copy.deepcopy(correct)
            invalid[0] = str(int(invalid[0]) + 1)
            candidates.append((invalid, "invalid-output-maximum", False))
        candidates.append((build([high + 1], lo), "output-machine-bound", False))
        unique = {}
        for candidate, tag, accepted in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, [candidate, [], accepted])[1].append(tag)
        for number, (candidate, tags, accepted) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "segmenttree_modify", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": t, "idx": str(idx), "v": str(v)},
                   "candidate": candidate, "correct": correct, "expected_post": accepted,
                   "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Associate each node scalar with its JSON location and U64 range."""
    if tree is not None:
        for index in range(3):
            yield f"{path}[{index}]", int(tree[index]), "U64"
        yield from tree_fields(tree[3], path + "[3]")
        yield from tree_fields(tree[4], path + "[4]")


def machine_bounds(case, bounds):
    """List every excluded input or candidate scalar using compiler-observed limits."""
    fields = [("input." + k, int(case["input"][k]), "U64") for k in ("idx", "v")]
    fields += list(tree_fields(case["input"]["tree"], "input.tree"))
    fields += list(tree_fields(case["candidate"], "candidate"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Encode every node and optional child in preorder."""
    if tree is None:
        return ["E"]
    return ["N", *tree[:3], *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Encode independent native judge invocations."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["idx"], case["input"]["v"],
                      *wire_tree(case["input"]["tree"]), *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
