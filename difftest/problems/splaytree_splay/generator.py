"""Generate finite root-access contracts with shape-preserving tree adapters."""

import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for the search value and all tree nodes. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Trees retain shape and duplicates as null or [value, left, right]. "
                      "The SPARK absent-value root-membership clause follows from nonemptiness "
                      "and its recursive Values definition.",
    "control": "The weakened control keeps the nonempty BST precondition and output "
               "nonemptiness, ordering and value-set equality, dropping the present-value "
               "root requirement.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST with the chosen shape from sorted distinct integers."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def rooted(values, value, shape="balanced"):
    """Root a present value and choose independent valid subtree shapes."""
    if value not in values:
        return shaped(values, shape)
    return [str(value), shaped([x for x in values if x < value], shape),
            shaped([x for x in values if x > value], shape)]


def members(tree):
    """Enumerate node values while preserving duplicates for coverage checks."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check strict ordering using ancestor bounds independently of Lean's finite view."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def smoke_cases():
    """Exercise acceptance, both predicate failures, malformed trees and recovery."""
    valid = {"tree": ["1", None, ["2", None, None]], "v": "2"}
    correct = ["2", ["1", None, None], None]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": valid["tree"]},
            {"id": "smoke-pre", "input": {"tree": None, "v": "2"}, "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=217):
    """Yield eighty-one inputs with precondition near misses and varied output violations."""
    high = 2**64 - 1
    fixtures = [([0], 0, "balanced"), ([0], 1, "balanced"), ([1], 0, "balanced"),
                ([0, 1, 2], 0, "left"), ([0, 1, 2], 2, "right"),
                ([0, 1, 2], 1, "left"), ([0, 1, 2], 3, "right"),
                ([0, high], high, "balanced"), ([0, high], 0, "balanced"),
                ([high], high - 1, "balanced"), ([-1, 0, 1], 0, "balanced"),
                ([0, 1], -1, "balanced"), ([0, high + 1], 1, "balanced"),
                ([0, 1], high + 1, "balanced"),
                (list(range(12)), 0, "left"), (list(range(12)), 11, "right")]
    rng = random.Random(seed)
    inputs = [(shaped(values, shape), value, ["fixture", shape])
              for values, value, shape in fixtures]
    for _ in range(56):
        values = sorted(rng.sample(range(128), rng.randrange(1, 13)))
        value = rng.choice(values + [0, high, rng.randrange(128)])
        shape = rng.choice(["balanced", "left", "right"])
        inputs.append((shaped(values, shape), value, ["generated", shape]))
    invalid = [(None, "empty-input"),
               (["1", ["2", None, None], None], "left-order-input"),
               (["1", None, ["0", None, None]], "right-order-input"),
               (["2", ["1", None, ["0", None, None]], None], "recursive-left-input"),
               (["0", None, ["1", ["2", None, None], None]], "recursive-right-input"),
               (["1", ["1", None, None], None], "duplicate-left-input"),
               (["1", None, ["1", None, None]], "duplicate-right-input"),
               (["2", ["0", None, ["3", None, None]], None], "ancestor-left-order-input"),
               (["5", None, ["7", ["3", None, None], None]], "ancestor-right-order-input")]
    inputs.extend((tree, 1, ["pre-near-miss", tag]) for tree, tag in invalid)
    for index, (tree, value, origin) in enumerate(inputs):
        values = sorted(set(members(tree)))
        valid_pre = tree is not None and ordered(tree)
        correct = rooted(values, value)
        candidates = [(rooted(values, value, style), "correct-" + style)
                      for style in ("balanced", "left", "right")]
        if value in values and len(values) > 1:
            other = next(x for x in values if x != value)
            candidates.append((rooted(values, other), "wrong-root"))
        if values:
            candidates.append((shaped(values[1:]), "lost-element"))
        extra = next(x for x in range(len(values) + 1) if x not in values)
        candidates.append((rooted(sorted(values + [extra]), value), "extra-element"))
        if correct is not None:
            swapped = [correct[0], correct[2], correct[1]]
            if not ordered(swapped):
                candidates.append((swapped, "ordering-violation"))
            candidates.append(([correct[0], correct, None], "duplicate-root"))
        candidates.extend([(None, "empty-output"),
                           (["-1", None, None], "negative-output"),
                           ([str(high + 1), None, None], "above-u64-output")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = (candidate is not None and ordered(candidate)
                        and set(members(candidate)) == set(values)
                        and (value not in values or int(candidate[0]) == value))
            yield {"schema": 1, "problem": "splaytree_splay", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct, "expected_pre": valid_pre,
                   "expected_post": accepted,
                   "tags": [*origin, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate every node value with its precise JSON location."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List every out-of-range search value and input/output node."""
    fields = [("input.v", int(case["input"]["v"]), "U64"),
              *tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a preorder traversal with explicit empty and node markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Encode independently framed cases for the native tree judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["v"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
