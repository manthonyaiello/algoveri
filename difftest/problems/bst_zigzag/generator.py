"""Generate tree-rotation inputs and candidates with independent contract oracles."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to Verus u64 and SPARK U64 at every tree node. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Trees preserve shape and duplicates as null or [value, left, right].",
    "control": "The weakened contract keeps the original input predicate, output "
               "nonemptiness, ordering and value-set equality, dropping the promoted-root clause.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST from sorted distinct values in the selected shape."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def members(tree):
    """Enumerate every stored value, retaining duplicates."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check strict ordering using ancestor bounds."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def precondition(tree):
    """Check ordering and the required root, left child and right grandchild."""
    return (ordered(tree) and tree is not None and tree[1] is not None
            and tree[1][2] is not None)


def rooted(values, root, shape="balanced"):
    """Build a BST with the prescribed root and selected subtree shapes."""
    return [str(root), shaped([x for x in values if x < root], shape),
            shaped([x for x in values if x > root], shape)]


def rotatable(values, g, p, x, shape):
    """Partition sorted values around a root, left child and right grandchild."""
    return [str(values[g]),
            [str(values[p]), shaped(values[:p], shape),
             [str(values[x]), shaped(values[p + 1:x], shape), shaped(values[x + 1:g], shape)]],
            shaped(values[g + 1:], shape)]


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed input and recovery."""
    tree = ["3", ["1", None, ["2", None, None]], None]
    correct = rooted([1, 2, 3], 2)
    return [{"id": "smoke-accept", "input": {"tree": tree}, "candidate": correct},
            {"id": "smoke-post", "input": {"tree": tree}, "candidate": tree},
            {"id": "smoke-pre", "input": {"tree": ["3", None, None]}, "candidate": correct},
            {"id": "smoke-malformed", "input": {"tree": tree},
             "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": {"tree": tree}, "candidate": correct},
            {"id": "smoke-ambient", "input": {"tree": tree}, "candidate": correct}]


def pre_near_misses():
    """Exercise missing rotation nodes and ordering failures at several depths."""
    fixtures = [
        (["3", None, None], "pre-left-empty", "singleton"),
        (["3", None, ["4", None, None]], "pre-left-empty-with-right", "right"),
        (["3", ["1", None, None], None], "pre-grandchild-empty", "left"),
        (["3", ["1", ["0", None, None], None], None],
         "pre-grandchild-empty-with-left", "left-left"),
        (["3", ["1", None, ["4", None, None]], None],
         "pre-ordering", "left-right"),
        (["3", ["1", ["1", None, None], ["2", None, None]], None],
         "pre-duplicate", "left-right"),
        (["10", ["2", None, ["6", None, None]], ["20", ["21", None, None], None]],
         "pre-right-subtree-ordering", "right-left"),
        (["20", ["10", ["5", None, ["4", None, None]], ["15", None, None]], None],
         "pre-deep-left-ordering", "left-left-right"),
        (["20", ["10", None, ["15", None, None]],
          ["40", ["30", None, ["29", None, None]], None]],
         "pre-deep-right-ordering", "right-left-right"),
        (["20", ["10", ["5", None, ["12", None, None]], ["15", None, None]], None],
         "pre-left-ancestor-ordering", "left-left-right"),
        (["20", ["10", None, ["15", None, None]],
          ["40", ["30", None, ["41", None, None]], None]],
         "pre-right-ancestor-ordering", "right-left-right"),
    ]
    yield None, "pre-root-empty", "empty"
    for offset in (0, 101):
        for tree, tag, shape in fixtures:
            yield shifted(tree, offset), tag, shape


def shifted(tree, offset):
    """Translate all tree values while preserving its shape and comparisons."""
    if tree is None:
        return None
    return [str(int(tree[0]) + offset), shifted(tree[1], offset), shifted(tree[2], offset)]


def generate(seed=210, include_pre_near_misses=True):
    """Yield seeded valid inputs and switchable input-predicate near misses."""
    high = 2**64 - 1
    fixtures = [([0, 1, 2], 2, 0, 1, "balanced"),
                ([high - 2, high - 1, high], 2, 0, 1, "balanced"),
                ([0, 1, high], 2, 0, 1, "balanced"),
                ([-1, 0, 1], 2, 0, 1, "balanced"),
                ([0, 1, high + 1], 2, 0, 1, "balanced"),
                ([-3, -2, -1], 2, 0, 1, "balanced"),
                ([high, high + 1, high + 2], 2, 0, 1, "balanced"),
                ([-1, 0, high], 2, 0, 1, "balanced")]
    for style in ("balanced", "left", "right"):
        fixtures.extend([(list(range(12)), 9, 2, 6, style),
                         (list(range(9)), 8, 0, 4, style)])
    fixtures.extend([(list(range(16)), 14, 4, 9, "left"),
                     (list(range(16)), 14, 4, 9, "right")])
    inputs = [(rotatable(values, g, p, x, style), "fixture", style)
              for values, g, p, x, style in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        values = sorted(rng.sample(range(256), rng.randrange(3, 17)))
        p, x, g = sorted(rng.sample(range(len(values)), 3))
        style = rng.choice(["balanced", "left", "right"])
        inputs.append((rotatable(values, g, p, x, style), "generated", style))
    if include_pre_near_misses:
        inputs.extend(pre_near_misses())
    for index, (tree, origin, style) in enumerate(inputs):
        valid = precondition(tree)
        if not valid:
            yield {"schema": 1, "problem": "bst_zigzag", "id": f"i{index:03d}-c0",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": None, "correct": None, "expected_pre": False,
                   "expected_post": None, "tags": [origin, style, "pre-near-miss"]}
            continue
        values = sorted(set(members(tree)))
        root = int(tree[1][2][0])
        correct = rooted(values, root)
        candidates = [(rooted(values, root, shape), "correct-" + shape)
                      for shape in ("balanced", "left", "right")]
        lost = next(value for value in values if value != root)
        extra = next(value for value in range(len(values) + 1) if value not in values)
        candidates.extend([(rooted([v for v in values if v != lost], root), "lost-element"),
                           (rooted(sorted(values + [extra]), root), "extra-element"),
                           (copy.deepcopy(tree), "wrong-root"),
                           ([correct[0], correct[2], correct[1]], "ordering-violation"),
                           ([correct[0], [correct[0], correct[1], None], correct[2]], "duplicate"),
                           (None, "empty"),
                           (rooted(sorted(set(values) | {-1}), root), "negative-output"),
                           (rooted(sorted(set(values) | {high + 1}), root), "wide-output")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = (ordered(candidate) and set(members(candidate)) == set(values)
                        and candidate is not None and int(candidate[0]) == root)
            yield {"schema": 1, "problem": "bst_zigzag", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": candidate, "correct": correct, "expected_post": accepted,
                   "tags": [origin, style, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate each node value with its JSON field path and scalar type."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List input and candidate values beyond the observed scalar range."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Encode preorder traversal with explicit empty-child and node markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Frame each case with its input and independently owned candidate tree."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
