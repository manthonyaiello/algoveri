"""Generate finite segment trees and candidate interval maxima."""

import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for node values, interval endpoints, query "
                      "endpoints and candidate results. Trees are null or "
                      "[value, low, high, left, right]. Machine bounds follow Verus. "
                      "Precondition near-miss tags name the sole failed atomic clause; "
                      "tree.left and tree.right identify recursive child clauses. "
                      "Domination candidates are attained values below the query maximum.",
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


def invariant_failures(tree, path="tree"):
    """Locate failed atomic clauses of the original recursive Lean invariant."""
    value, low, high = map(int, tree[:3])
    left, right = tree[3:]
    checks = {"nonnegative-low": low >= 0, "interval-order": low < high,
              "nonnegative-value": value >= 0}
    nested = set()
    if left is None and right is None:
        checks["leaf-width"] = high == low + 1
    elif left is None or right is None:
        checks["child-shape"] = False
    else:
        mid = (low + high) // 2
        checks.update({"left-low": int(left[1]) == low, "left-high": int(left[2]) == mid,
                       "right-low": int(right[1]) == mid, "right-high": int(right[2]) == high,
                       "stored-maximum": value == max(int(left[0]), int(right[0]))})
        nested = invariant_failures(left, path + ".left") | invariant_failures(right, path + ".right")
    return {path + ":" + name for name, accepted in checks.items() if not accepted} | nested


def input_failures(initial):
    """Locate invariant failures and the three query arithmetic conjuncts."""
    tree = initial["tree"]
    ql, qr = int(initial["ql"]), int(initial["qr"])
    checks = {"query-order": ql < qr, "query-low": int(tree[1]) <= ql,
              "query-high": qr <= int(tree[2])}
    return invariant_failures(tree) | {name for name, accepted in checks.items() if not accepted}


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
    fixtures = [
        (build([2, 5]), 1, 1, "query-order"),
        (build([2, 5], 1), 0, 2, "query-low"),
        (build([2, 5]), -1, 1, "query-low"),
        (build([2, 5]), 0, 3, "query-high"),
        (build([2], -1), -1, 0, "tree:nonnegative-low"),
        (build([-1]), 0, 1, "tree:nonnegative-value"),
        (["6", "0", "2", build([2]), build([5], 1)], 0, 2, "tree:stored-maximum"),
        (["5", "0", "4", build([2], 1), build([5, 5], 2)], 0, 4, "tree:left-low"),
        (["5", "0", "4", build([2]), build([5, 5], 2)], 0, 4, "tree:left-high"),
        (["5", "0", "4", build([2, 2]), build([5], 3)], 0, 4, "tree:right-low"),
        (["5", "0", "4", build([2, 2]), build([5], 2)], 0, 4, "tree:right-high"),
        (["5", "0", "2", None, build([5], 1)], 0, 2, "tree:child-shape"),
        (["5", "0", "2", build([2]), None], 0, 2, "tree:child-shape"),
        (["5", "0", "2", None, None], 0, 1, "tree:leaf-width"),
    ]
    left_invalid = build([2, 2, 5, 5])
    left_invalid[3][0] = "3"
    fixtures.append((left_invalid, 0, 4, "tree.left:stored-maximum"))
    right_invalid = build([5, 5, 2, 2])
    right_invalid[4][0] = "3"
    fixtures.append((right_invalid, 0, 4, "tree.right:stored-maximum"))
    for tree, ql, qr, tag in fixtures:
        initial = {"tree": tree, "ql": str(ql), "qr": str(qr)}
        if input_failures(initial) != {tag}:
            raise ValueError("precondition near-miss does not isolate " + tag)
        yield initial, tag


def generate(seed=206, include_near_misses=True):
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
               "fixture" if index < 16 else "generated", True)
              for index, (values, low, ql, qr) in enumerate(fixtures)]
    if include_near_misses:
        inputs.extend((initial, tag, False) for initial, tag in near_misses())
    for index, (initial, origin, accepted) in enumerate(inputs):
        ql, qr = int(initial["ql"]), int(initial["qr"])
        tree = initial["tree"]
        if (not input_failures(initial)) != accepted:
            raise ValueError("input oracle disagrees with its fixture")
        attained = {lookup(tree, key) for key in range(ql, qr)}
        correct = max(attained, default=0)
        candidates = {}
        proposed = [(correct, "correct"), (correct + 1, "attainment"),
                    (-1, "negative-result"), (0, "zero"), (high + 1, "above-u64")]
        if accepted and any(value < correct for value in attained):
            proposed.append((max(value for value in attained if value < correct), "domination"))
        for value, tag in proposed:
            candidates.setdefault(value, []).append(tag)
        for number, (candidate, tags) in enumerate(candidates.items()):
            yield {"schema": 1, "problem": "segmenttree_query", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": initial,
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": accepted,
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
