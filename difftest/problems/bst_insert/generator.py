"""Generate owned-tree candidates and preserve their shapes across both judges."""

import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for v and every input/output node. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Trees retain shape and duplicates as null or [value, left, right].",
    "control": "The weakened control keeps Is_Bst(T), output nonemptiness and value-set "
               "equality, dropping output ordering.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST with the chosen shape from sorted distinct integers."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def members(tree):
    """Enumerate node values without collapsing duplicates or losing their locations."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check strict ordering independently of the Lean finite-set implementation."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def smoke_cases():
    """Exercise both contract failures, malformed trees, recovery and ambient isolation."""
    valid = {"tree": ["1", None, None], "v": "2"}
    correct = ["1", None, ["2", None, None]]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": None},
            {"id": "smoke-pre", "input": {"tree": ["1", ["2", None, None], None], "v": "2"},
             "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=158):
    """Yield eighty Lean-valid inputs with valid shapes and six kinds of near misses."""
    high = 2**64 - 1
    fixtures = [([], 0, "balanced"), ([], -1, "balanced"), ([], high + 1, "balanced"),
                ([0], 0, "balanced"), ([0], 1, "balanced"), ([1], 0, "balanced"),
                ([0, 1, 2], 1, "left"), ([0, 1, 2], 3, "right"),
                ([0, high], high, "balanced"), ([0, high], 0, "balanced"),
                ([high], high - 1, "balanced"), ([-1, 0, 1], 0, "balanced"),
                ([0, 1], -1, "balanced"), ([0, high + 1], 1, "balanced"),
                (list(range(16)), 8, "left"), (list(range(16)), 16, "right")]
    rng = random.Random(seed)
    inputs = [(values, value, shape, "fixture") for values, value, shape in fixtures]
    for _ in range(64):
        values = sorted(rng.sample(range(128), rng.randrange(17)))
        value = rng.choice(values + [0, high, rng.randrange(128)])
        inputs.append((values, value, rng.choice(["balanced", "left", "right"]), "generated"))
    for index, (values, value, shape, origin) in enumerate(inputs):
        tree = shaped(values, shape)
        expected = sorted(set(values) | {value})
        correct = shaped(expected)
        candidates = [(shaped(expected, style), "correct-" + style)
                      for style in ("balanced", "left", "right")]
        candidates.append((shaped([x for x in expected if x != value]), "missing-v"))
        lost = next((x for x in values if x != value), None)
        if lost is not None:
            candidates.append((shaped([x for x in expected if x != lost]), "lost-element"))
        extra = next(x for x in range(len(expected) + 1) if x not in expected)
        candidates.append((shaped(sorted(expected + [extra])), "extra-element"))
        if len(expected) >= 2:
            wrong = shaped(expected)
            wrong = [wrong[0], wrong[2], wrong[1]]
            candidates.append((wrong, "ordering-violation"))
        candidates.extend([(None, "empty"),
                           ([str(value), None, shaped(expected)], "duplicate-v")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = ordered(candidate) and set(members(candidate)) == set(expected)
            yield {"schema": 1, "problem": "bst_insert", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct, "expected_post": accepted,
                   "tags": [origin, shape, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate every node value with its precise JSON location."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List every out-of-range insertion value and input/output node."""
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
