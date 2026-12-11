"""Generate deletion candidates and encode independently owned trees for both judges."""

import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for v and every input/output node. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Trees retain shape and duplicates as null or [value, left, right].",
    "control": "The weakened control keeps Is_Bst(T) and exact deletion value-set "
               "equality, dropping output ordering.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST with the chosen shape from sorted distinct integers."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def members(tree):
    """Enumerate node values while preserving duplicate occurrences."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check strict ordering using inherited bounds on every node."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def smoke_cases():
    """Exercise both contract failures, malformed trees, recovery and ambient isolation."""
    valid = {"tree": ["1", None, ["2", None, None]], "v": "1"}
    correct = ["2", None, None]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": None},
            {"id": "smoke-pre", "input": {"tree": ["1", ["2", None, None], None], "v": "1"},
             "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def pre_near_misses():
    """Isolate each ordering conjunct at the root and exercise strictness with duplicates."""
    return [
        (["5", ["6", None, None], None], "pre-left-bound"),
        (["5", ["2", ["3", None, None], None], None], "pre-left-subtree"),
        (["5", None, ["4", None, None]], "pre-right-bound"),
        (["5", None, ["8", None, ["7", None, None]]], "pre-right-subtree"),
        (["5", ["5", None, None], None], "pre-left-duplicate"),
        (["5", None, ["5", None, None]], "pre-right-duplicate"),
        (["5", ["2", None, ["6", None, None]], None], "pre-left-descendant-bound"),
        (["5", None, ["8", ["4", None, None], None]], "pre-right-descendant-bound"),
    ]


def generate(seed=208, include_pre_near_misses=True):
    """Yield eighty valid inputs and eight ordering near misses by default."""
    high = 2**64 - 1
    fixtures = [([], 0, "balanced"), ([], -1, "balanced"), ([], high + 1, "balanced"),
                ([0], 0, "balanced"), ([0], 1, "balanced"), ([1], 0, "balanced"),
                ([0, 1, 2], 1, "balanced"), ([0, 1, 2], 3, "right"),
                ([0, high], high, "balanced"), ([0, high], 0, "balanced"),
                ([high], high - 1, "balanced"), ([-1, 0, 1], 0, "balanced"),
                ([0, 1], -1, "balanced"), ([0, high + 1], 1, "balanced"),
                (list(range(16)), 8, "left"), (list(range(16)), 16, "right")]
    rng = random.Random(seed)
    inputs = [(shaped(values, shape), value, shape, "fixture") for values, value, shape in fixtures]
    for _ in range(64):
        values = sorted(rng.sample(range(128), rng.randrange(17)))
        value = rng.choice(values + [0, high, rng.randrange(128)])
        shape = rng.choice(["balanced", "left", "right"])
        inputs.append((shaped(values, shape), value, shape, "generated"))
    if include_pre_near_misses:
        inputs.extend((tree, 5, tag, "pre-near-miss") for tree, tag in pre_near_misses())
    for index, (tree, value, shape, origin) in enumerate(inputs):
        values = set(members(tree))
        expected = sorted(values - {value})
        correct = shaped(expected)
        candidates = [(shaped(expected, style), "correct-" + style)
                      for style in ("balanced", "left", "right")]
        candidates.append((shaped(sorted(values | {value})), "retained-or-added-v"))
        if expected:
            candidates.extend([(shaped(expected[1:]), "lost-element"),
                               ([str(expected[0]), None, correct], "duplicate-element")])
        extra = next(x for x in range(len(values) + 2) if x not in values and x != value)
        candidates.append((shaped(sorted(expected + [extra])), "extra-element"))
        if len(expected) >= 2:
            wrong = shaped(expected)
            candidates.append(([wrong[0], wrong[2], wrong[1]], "ordering-violation"))
        candidates.extend([(None, "empty"), (tree, "unchanged"),
                           (shaped(sorted(set(expected) | {-1})), "output-below-U64"),
                           (shaped(sorted(set(expected) | {high + 1})), "output-above-U64")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = ordered(candidate) and set(members(candidate)) == set(expected)
            yield {"schema": 1, "problem": "bst_delete", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct,
                   "expected_pre": ordered(tree), "expected_post": accepted,
                   "tags": [origin, shape, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate every node value with its precise JSON location."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List every out-of-range deletion value and input/output node."""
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
