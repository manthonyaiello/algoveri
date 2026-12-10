"""Generate finite segment trees and candidate interval maxima."""

import copy
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for node values, interval endpoints, query "
                      "endpoints and candidate results. Trees are null or "
                      "[value, low, high, left, right]. Machine bounds follow Verus.",
    "control": "The weakened control keeps the original input predicate and maximum "
               "domination clause, dropping attainment.",
}


def build(values, low=0):
    """Build the midpoint-split tree for a nonempty sequence of leaf values."""
    high = low + len(values)
    if len(values) == 1:
        return [str(values[0]), str(low), str(high), None, None]
    split = len(values) // 2
    return [str(max(values)), str(low), str(high),
            build(values[:split], low), build(values[split:], low + split)]


def valid(tree):
    """Check the original recursive Lean segment invariant independently."""
    value, low, high = map(int, tree[:3])
    left, right = tree[3:]
    if not (0 <= low < high and value >= 0):
        return False
    if left is None or right is None:
        return left is None and right is None and high == low + 1
    mid = (low + high) // 2
    return (int(left[1]) == low and int(left[2]) == mid
            and int(right[1]) == mid and int(right[2]) == high
            and valid(left) and valid(right)
            and value == max(int(left[0]), int(right[0])))


def lookup(tree, key):
    """Evaluate the original guarded tree view at an integer index."""
    value, low, high = map(int, tree[:3])
    if key < low or key >= high:
        return 0
    left, right = tree[3:]
    if left is None or right is None:
        return value
    return lookup(left if key < int(left[2]) else right, key)


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed input and recovery."""
    initial = {"tree": build([2, 5]), "ql": "0", "qr": "2"}
    rejected = {**initial, "ql": "2"}
    return [{"id": "smoke-accept", "input": initial, "candidate": "5"},
            {"id": "smoke-post", "input": initial, "candidate": "6"},
            {"id": "smoke-pre", "input": rejected, "candidate": "5"},
            {"id": "smoke-malformed", "input": initial, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": initial, "candidate": "5"},
            {"id": "smoke-ambient", "input": initial, "candidate": "5"}]


def near_misses():
    """Isolate query conjuncts and recursive invariant violations in small trees."""
    tree = build([2, 5])
    for ql, qr, tag in [(1, 1, "query-empty"), (-1, 1, "query-before-root"),
                        (0, 3, "query-after-root")]:
        yield {"tree": tree, "ql": str(ql), "qr": str(qr)}, tag
    yield {"tree": build([2, 5], 1), "ql": "0", "qr": "2"}, "query-low-containment"
    for path, replacement, tag in [
        ((1,), "-1", "negative-root-low"), ((2,), "0", "empty-root-interval"),
        ((0,), "-1", "negative-root-value"), ((0,), "6", "wrong-stored-maximum"),
        ((3, 1), "1", "left-low"), ((3, 2), "2", "left-high"),
        ((4, 1), "0", "right-low"), ((4, 2), "3", "right-high"),
        ((3,), None, "one-child"), ((3, 0), "-1", "invalid-left-subtree"),
        ((4, 0), "-1", "invalid-right-subtree"),
    ]:
        altered = copy.deepcopy(tree)
        target = altered
        for part in path[:-1]:
            target = target[part]
        target[path[-1]] = replacement
        yield {"tree": altered, "ql": "0", "qr": "2"}, tag
    yield {"tree": ["5", "0", "2", None, None], "ql": "0", "qr": "2"}, "leaf-width"


def generate(seed=206, include_near_misses=False):
    """Yield eighty valid inputs and optionally their precondition near misses."""
    high = 2**64 - 1
    fixtures = [([0], 0, 0, 1), ([1], 0, 0, 1), ([high], 0, 0, 1),
                ([high + 1], 0, 0, 1), ([0, 0], 0, 0, 2),
                ([1, 5], 0, 0, 1), ([5, 1], 0, 1, 2), ([1, 5], 0, 0, 2),
                ([0, high], 0, 0, 2), ([high, 0], 0, 1, 2),
                ([2, 5, 3], 7, 8, 10), ([4, 1, 4, 2], 1, 2, 4),
                ([2], high - 1, high - 1, high), ([2], high, high, high + 1),
                ([2, 5], high - 2, high - 2, high),
                ([0, 0, 0, 0, 0], 0, 1, 4)]
    rng = random.Random(seed)
    for _ in range(64):
        size = rng.randrange(1, 9)
        values = [rng.randrange(21) for _ in range(size)]
        low = rng.randrange(9)
        start = rng.randrange(size)
        stop = rng.randrange(start + 1, size + 1)
        fixtures.append((values, low, low + start, low + stop))
    inputs = [({"tree": build(values, low), "ql": str(ql), "qr": str(qr)},
               "fixture" if index < 16 else "generated")
              for index, (values, low, ql, qr) in enumerate(fixtures)]
    if include_near_misses:
        inputs.extend(near_misses())
    for index, (initial, origin) in enumerate(inputs):
        ql, qr = int(initial["ql"]), int(initial["qr"])
        tree = initial["tree"]
        accepted = valid(tree) and ql < qr and int(tree[1]) <= ql and qr <= int(tree[2])
        correct = max((lookup(tree, key) for key in range(ql, qr)), default=0)
        candidates = {}
        for value, tag in [(correct, "correct"), (correct - 1, "domination"),
                           (correct + 1, "attainment"), (-1, "nonnegative"),
                           (0, "zero"), (high + 1, "above-u64")]:
            candidates.setdefault(value, []).append(tag)
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "segmenttree_query", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": initial,
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_post": accepted and candidate == correct,
                   "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Associate node values and endpoints with their JSON field paths."""
    if tree is not None:
        for index in range(3):
            yield f"{path}[{index}]", int(tree[index])
        yield from tree_fields(tree[3], path + "[3]")
        yield from tree_fields(tree[4], path + "[4]")


def machine_bounds(case, bounds):
    """List every U64 representation exclusion using compiler-observed limits."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              ("input.ql", int(case["input"]["ql"])),
              ("input.qr", int(case["input"]["qr"])), ("candidate", int(case["candidate"]))]
    low, high = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(low), "last": str(high)}
            for field, value in fields if not low <= value <= high]


def wire_tree(tree):
    """Encode preorder nodes with explicit child markers and three scalar fields."""
    if tree is None:
        return ["E"]
    return ["N", *tree[:3], *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Frame query inputs and candidate outputs for independent native processes."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["ql"], case["input"]["qr"],
                      case["candidate"], *wire_tree(case["input"]["tree"])])
    return "\n".join(lines) + ("\n" if lines else "")
