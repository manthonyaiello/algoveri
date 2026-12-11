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


def invariant_failures(tree):
    """Identify structural conjunct failures, recursively requiring valid children."""
    value, low, high = map(int, tree[:3])
    left, right = tree[3:]
    failures = set()
    if low < 0: failures.add("negative-low")
    if low >= high: failures.add("empty-range")
    if value < 0: failures.add("negative-node-value")
    if left is None and right is None:
        if high != low + 1: failures.add("leaf-width")
    elif left is None or right is None:
        failures.add("one-child")
    else:
        middle = (low + high) // 2
        for tag, actual, expected in (("child-low", int(left[1]), low),
                                      ("child-mid-left", int(left[2]), middle),
                                      ("child-mid-right", int(right[1]), middle),
                                      ("child-high", int(right[2]), high)):
            if actual != expected: failures.add(tag)
        if invariant_failures(left) or invariant_failures(right):
            failures.add("child-invariant")
        if value != max(int(left[0]), int(right[0])): failures.add("maximum")
    return failures


def value_at(tree, index):
    """Evaluate the original guarded view, returning zero outside its domain."""
    if not int(tree[1]) <= index < int(tree[2]):
        return 0
    if tree[3] is not None and tree[4] is not None:
        return value_at(tree[3] if index < int(tree[3][2]) else tree[4], index)
    return int(tree[0])


def post_failures(tree, index, value, candidate):
    """Check validity, both endpoints, the selected leaf and its frame separately."""
    failures = set()
    if invariant_failures(candidate): failures.add("validity")
    if tree[1] != candidate[1]: failures.add("low")
    if tree[2] != candidate[2]: failures.add("high")
    for key in range(int(tree[1]), int(tree[2])):
        expected = value if key == index else value_at(tree, key)
        if value_at(candidate, key) != expected:
            failures.add("update" if key == index else "frame")
    return failures


def stale_maximum(tree, index, value):
    """Update the selected leaf while retaining the input's internal maxima."""
    result = copy.deepcopy(tree)
    if result[3] is None and result[4] is None:
        result[0] = str(value)
    elif result[3] is not None and result[4] is not None:
        side = 3 if index < int(result[3][2]) else 4
        result[side] = stale_maximum(result[side], index, value)
    return result


def generate(seed=205, include_pre_near_misses=True):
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
    inputs = [(build(a, lo), idx, v, "fixture", True) for a, lo, idx, v in fixtures]
    for _ in range(64):
        a = [rng.randrange(16) for _ in range(rng.randrange(1, 9))]
        lo = rng.randrange(8)
        inputs.append((build(a, lo), rng.randrange(lo, lo + len(a)),
                       rng.choice([0, high, rng.randrange(16)]), "generated", True))
    if include_pre_near_misses:
        for tag in ("negative-v", "negative-low", "empty-range", "negative-node-value",
                    "leaf-width", "one-child", "child-low", "child-mid-left",
                    "child-mid-right", "child-high", "child-invariant", "maximum",
                    "index-below", "index-at-high"):
            t, idx, v = build([1, 2]), 0, 3
            if tag == "negative-v": v = -1
            elif tag == "negative-low": t, idx = build([1], -1), -1
            elif tag == "empty-range": t = ["1", "0", "0", None, None]
            elif tag == "negative-node-value": t = build([-1])
            elif tag == "leaf-width": t = ["1", "0", "2", None, None]
            elif tag == "one-child": t[4] = None
            elif tag.startswith("child-") and tag != "child-invariant":
                t, idx, v = build([1, 2, 3, 4], 2), 3, 5
                if tag == "child-low": t[3] = build([2], 3)
                elif tag == "child-mid-left": t[3] = build([1, 2, 3], 2)
                elif tag == "child-mid-right": t[4] = build([2, 3, 4], 3)
                elif tag == "child-high": t[4] = build([3, 4, 0], 4)
                assert invariant_failures(t) == {tag}
            elif tag == "child-invariant":
                t = build([1, 2, 3, 4])
                t[3][0] = "3"
                assert invariant_failures(t) == {tag}
            elif tag == "maximum": t[0] = "3"
            elif tag == "index-below": t, idx = build([1, 2], 1), 0
            elif tag == "index-at-high": idx = 2
            inputs.append((t, idx, v, "pre-" + tag, False))
    for index, (t, idx, v, origin, expected_pre) in enumerate(inputs):
        lo = int(t[1])
        a = [value_at(t, key) for key in range(lo, int(t[2]))] or [0]
        actual_pre = (v >= 0 and not invariant_failures(t) and lo <= idx < int(t[2]))
        assert actual_pre == expected_pre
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
        if expected_pre:
            if lo > 0:
                wider_low = build([0, *values], lo - 1)
                assert post_failures(t, idx, v, wider_low) == {"low"}
                candidates.append((wider_low, "low-endpoint-only", False))
            if int(t[2]) < high:
                wider_high = build([*values, 0], lo)
                assert post_failures(t, idx, v, wider_high) == {"high"}
                candidates.append((wider_high, "high-endpoint-only", False))
            stale = stale_maximum(t, idx, v)
            if stale != correct:
                assert post_failures(t, idx, v, stale) == {"validity"}
                candidates.append((stale, "stale-maximum", False))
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
            if expected_pre:
                assert accepted == (not post_failures(t, idx, v, candidate))
            yield {"schema": 1, "problem": "segmenttree_modify", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": t, "idx": str(idx), "v": str(v)},
                   "candidate": candidate, "correct": correct, "expected_pre": expected_pre,
                   "expected_post": accepted,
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
