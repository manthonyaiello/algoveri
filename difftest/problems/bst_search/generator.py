"""Generate Boolean membership candidates and shape-preserving BST inputs."""

import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for the query and every input node. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Trees retain shape and duplicates as null or [value, left, right].",
    "control": "The weakened control keeps Is_Bst(T) and requires membership only "
               "when the candidate is true, allowing false negatives.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST of the chosen shape from sorted distinct integers."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def members(tree):
    """Enumerate all stored integers, preserving duplicate nodes."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check strict BST ordering using inherited open bounds."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def smoke_cases():
    """Exercise contract attribution, malformed input and recovery."""
    valid = {"tree": ["1", None, None], "v": "1"}
    return [{"id": "smoke-accept", "input": valid, "candidate": True},
            {"id": "smoke-post", "input": valid, "candidate": False},
            {"id": "smoke-pre", "input": {"tree": ["1", ["2", None, None], None], "v": "1"},
             "candidate": True},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": True},
            {"id": "smoke-ambient", "input": valid, "candidate": True}]


def pre_misses():
    """Isolate root ordering conjuncts with strict-bound and descendant violations."""
    return [(["10", ["10", None, None], None], "left-bound-equality"),
            (["10", ["11", None, None], None], "left-bound-greater"),
            (["10", ["5", ["6", None, None], None], None], "left-recursion"),
            (["10", None, ["10", None, None]], "right-bound-equality"),
            (["10", None, ["9", None, None]], "right-bound-less"),
            (["10", None, ["15", None, ["14", None, None]]], "right-recursion"),
            (["10", ["5", None, ["12", None, None]], None], "left-descendant-bound"),
            (["10", None, ["15", ["8", None, None], None]], "right-descendant-bound")]


def generate(seed=207, include_pre_misses=True):
    """Yield both Boolean outputs for 128 valid inputs and eight ordering near misses."""
    high = 2**64 - 1
    fixtures = [([], 0), ([], -1), ([], high + 1), ([0], 0), ([0], 1), ([1], 0),
                ([0, 1, 2], 0), ([0, 1, 2], 1), ([0, 1, 2], 2), ([0, 1, 2], 3),
                ([0, high], 0), ([0, high], high), ([0, high], 1), ([high], high - 1),
                ([-1, 0, 1], -1), ([-1, 0, 1], 0), ([0, 1], -1),
                ([0, high + 1], 1), ([0, high + 1], high + 1),
                (list(range(16)), 15), (list(range(16)), 16),
                ([-2, -1], -1), ([-2, -1], 0), ([high + 1], high)]
    inputs = [(shaped(values, shape), value, ["fixture", shape])
              for values, value in fixtures
              for shape in (["left", "right", "balanced"] if len(values) >= 3
                            else ["balanced"])]
    rng = random.Random(seed)
    while len(inputs) < 128:
        values = sorted(rng.sample(range(128), rng.randrange(17)))
        value = rng.choice(values + [0, high, rng.randrange(128)])
        shape = rng.choice(["balanced", "left", "right"])
        inputs.append((shaped(values, shape), value, ["generated", shape]))
    if include_pre_misses:
        inputs.extend((tree, 10, ["pre-near-miss", tag]) for tree, tag in pre_misses())
    for index, (tree, value, tags) in enumerate(inputs):
        correct = value in set(members(tree))
        for number, candidate in enumerate((correct, not correct)):
            yield {"schema": 1, "problem": "bst_search", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct,
                   "expected_pre": ordered(tree), "expected_post": candidate == correct,
                   "tags": [*tags, "present" if correct else "absent",
                            "correct" if candidate == correct else
                            ("false-negative" if correct else "false-positive")]}


def tree_fields(tree, path):
    """Associate each stored value with its exact JSON location."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List query and stored values outside the compiler-observed U64 range."""
    fields = [("input.v", int(case["input"]["v"]), "U64"),
              *tree_fields(case["input"]["tree"], "input.tree")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a preorder traversal with explicit node and empty markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Encode independently framed inputs and Boolean candidates for the Ada judge."""
    lines = []
    for case in cases:
        candidate = case["candidate"]
        text = str(candidate).upper() if type(candidate) is bool else str(candidate)
        lines.extend([case["id"], case["input"]["v"], *wire_tree(case["input"]["tree"]), text])
    return "\n".join(lines) + ("\n" if lines else "")
