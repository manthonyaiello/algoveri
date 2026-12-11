"""Generate small colored trees and independently assess deletion candidates."""

from functools import lru_cache
from itertools import product
import json
import random


DESCRIPTION = {
    "representation": "Trees are null or [color, decimal value, left, right], with R/B colors. "
                      "Lean Int maps to U64 for the deletion value and every node. Negative "
                      "values and values above U64'Last are machine-bound exclusions.",
    "control": "The weakened control retains Is_Llrbt(T) and exact deletion membership, "
               "dropping the output tree invariant.",
}


def members(tree):
    """Enumerate stored integers while preserving duplicates."""
    if tree is not None:
        yield int(tree[1])
        yield from members(tree[2])
        yield from members(tree[3])


def ordered(tree, low=None, high=None):
    """Check strict ordering through inherited ancestor bounds."""
    if tree is None:
        return True
    value = int(tree[1])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[2], low, value) and ordered(tree[3], value, high))


def red(tree):
    """Identify a red incoming link, treating an empty tree as black."""
    return tree is not None and tree[0] == "R"


def height(tree):
    """Compute black height including null leaves, with -1 for unequal paths."""
    if tree is None:
        return 1
    left, right = height(tree[2]), height(tree[3])
    return left + (tree[0] == "B") if left != -1 and left == right else -1


def red_props(tree):
    """Check the original right-red and left-child/left-grandchild restrictions."""
    if tree is None:
        return True
    left, right = tree[2:]
    return (red_props(left) and red_props(right) and not red(right)
            and not (red(left) and red(left[2])))


def valid(tree):
    """Assess all three original invariant conjuncts independently."""
    return ordered(tree) and height(tree) != -1 and red_props(tree)


@lru_cache(None)
def templates(size):
    """Enumerate invariant-satisfying colored shapes of the requested small size."""
    if size == 0:
        return (None,)
    result = []
    for left_size in range(size):
        for left, right, color in product(templates(left_size), templates(size - left_size - 1), "BR"):
            tree = (color, "0", left, right)
            if height(tree) != -1 and red_props(tree):
                result.append(tree)
    return tuple(result)


def label(template, values):
    """Assign increasing values to a colored shape by inorder traversal."""
    stream = iter(values)

    def visit(tree):
        """Consume one value between the two recursively labeled subtrees."""
        if tree is None:
            return None
        left = visit(tree[2])
        value = str(next(stream))
        return [tree[0], value, left, visit(tree[3])]

    return visit(template)


def forms(values):
    """Construct every admissible shape and coloring for a small sorted value set."""
    return [label(template, values) for template in templates(len(values))]


def recolorings(tree):
    """Enumerate all color assignments on one fixed value-labeled shape."""
    if tree is None:
        yield None
    else:
        for left, right, color in product(list(recolorings(tree[2])), list(recolorings(tree[3])), "BR"):
            yield [color, tree[1], left, right]


def remap(tree, mapping):
    """Replace values without changing a candidate's links or colors."""
    if tree is None:
        return None
    return [tree[0], str(mapping.get(int(tree[1]), int(tree[1]))),
            remap(tree[2], mapping), remap(tree[3], mapping)]


def red_chain(values, direction):
    """Build an ordered all-red chain with uniform black height."""
    if not values:
        return None
    if direction == "left":
        return ["R", str(values[-1]), red_chain(values[:-1], direction), None]
    return ["R", str(values[0]), None, red_chain(values[1:], direction)]


def ancestor_violation(values, side):
    """Preserve seven values and ordered edges while a grandchild crosses the root."""
    leaf = ("B", "0", None, None)
    branch = ("B", "0", leaf, leaf)
    tree = label(("B", "0", branch, branch), values)
    grandchild = tree[2][3] if side == "left" else tree[3][2]
    tree[1], grandchild[1] = grandchild[1], tree[1]
    return tree


def smoke_cases():
    """Exercise acceptance, both contract failures, decoding recovery and isolation."""
    initial = ["B", "1", ["R", "0", None, None], None]
    correct = ["R", "0", None, None]
    valid_input = {"tree": initial, "v": "1"}
    invalid = ["B", "1", None, ["R", "2", None, None]]
    return [{"id": "smoke-accept", "input": valid_input, "candidate": correct},
            {"id": "smoke-post", "input": valid_input, "candidate": initial},
            {"id": "smoke-pre", "input": {"tree": invalid, "v": "1"}, "candidate": correct},
            {"id": "smoke-malformed", "input": valid_input,
             "candidate": ["B", "invalid", None, None]},
            {"id": "smoke-after-malformed", "input": valid_input, "candidate": correct},
            {"id": "smoke-ambient", "input": valid_input, "candidate": correct}]


def generate(seed=216):
    """Yield seventy-two valid inputs and ten near-misses with targeted candidates."""
    high = 2**64 - 1
    rng = random.Random(seed)
    fixtures = [([], 0), ([], -1), ([], high + 1), ([0], 0), ([0], 1),
                ([0, 1], 0), ([0, 1], 1), ([0, 1], 2), ([0, 1, 2], 1),
                ([0, high], high), ([0, high], 0), ([high], high - 1),
                ([-1, 0, 1], 0), ([0, high + 1], 1),
                (list(range(7)), 3), (list(range(7)), 7)]
    inputs = [(rng.choice(forms(values)), value, "fixture") for values, value in fixtures]
    for _ in range(56):
        values = sorted(rng.sample(range(32), rng.randrange(8)))
        value = rng.choice(values + [0, high, rng.randrange(32)])
        inputs.append((rng.choice(forms(values)), value, "generated"))
    inputs.extend([
        (["B", "1", ["R", "2", None, None], None], 1, "pre-left-order"),
        (["B", "1", ["B", "0", None, None], ["B", "0", None, None]], 1, "pre-right-order"),
        (["B", "1", ["B", "0", None, None], None], 1, "pre-black-height"),
        (["B", "1", None, ["B", "2", None, None]], 1, "pre-black-height-right"),
        (["B", "1", None, ["R", "2", None, None]], 1, "pre-right-red"),
        (["B", "2", ["R", "1", ["R", "0", None, None], None], None], 2, "pre-double-left-red"),
        (["R", "1", ["R", "1", None, None], None], 1, "pre-duplicate"),
        (["R", "1", None, ["R", "2", None, None]], 1, "pre-red-root-right-red"),
        (ancestor_violation(list(range(7)), "left"), 7, "pre-left-ancestor-order"),
        (ancestor_violation(list(range(7)), "right"), 7, "pre-right-ancestor-order"),
    ])
    for index, (tree, value, origin) in enumerate(inputs):
        expected = sorted(set(members(tree)) - {value})
        outputs = forms(expected)
        correct = outputs[0]
        candidates = [(outputs[0], "correct-first"), (outputs[-1], "correct-last"),
                      (rng.choice(outputs), "correct-selected"),
                      (tree, "unchanged"), (None, "empty")]
        missing = [x for x in expected if x != expected[0]] if expected else []
        candidates.append((forms(missing)[0], "lost-element"))
        extra = next(x for x in range(len(expected) + 1) if x not in expected)
        candidates.append((forms(sorted(expected + [extra]))[0], "extra-element"))
        if value in set(members(tree)):
            candidates.append((forms(sorted(set(expected) | {value}))[0], "retained-deleted-value"))
        if expected:
            candidates.append((forms(sorted(expected + [expected[0]]))[0], "post-duplicate-value"))
        if len(expected) == 7:
            candidates.extend((ancestor_violation(expected, side), "post-" + side + "-ancestor-order")
                              for side in ("left", "right"))
        if len(expected) > 1:
            candidates.append((remap(correct, {expected[0]: expected[-1], expected[-1]: expected[0]}),
                               "post-order-only"))
            candidates.append((red_chain(expected, "right"), "post-right-red-only"))
        if len(expected) > 2:
            candidates.append((red_chain(expected, "left"), "post-double-left-red-only"))
        color_faults = {}
        for candidate in recolorings(correct):
            bh, rp = height(candidate) != -1, red_props(candidate)
            if not bh or not rp:
                tag = "post-" + ("red-only" if bh else "height-only" if rp else "height-and-red")
                color_faults.setdefault(tag, candidate)
        candidates.extend((candidate, tag) for tag, candidate in color_faults.items())
        if index < 4:
            candidates.extend([(["B", "-1", None, None], "negative-output"),
                               (["B", str(high + 1), None, None], "above-U64-output")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = valid(candidate) and set(members(candidate)) == set(expected)
            yield {"schema": 1, "problem": "llrbt_delete", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct, "expected_pre": valid(tree),
                   "expected_post": accepted,
                   "tags": [origin, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate each node value with its JSON location and machine type."""
    if tree is not None:
        yield path + "[1]", int(tree[1]), "U64"
        yield from tree_fields(tree[2], path + "[2]")
        yield from tree_fields(tree[3], path + "[3]")


def machine_bounds(case, bounds):
    """List all scalar representation exclusions separately from predicate verdicts."""
    fields = [("input.v", int(case["input"]["v"]), "U64"),
              *tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Encode a preorder traversal with explicit empty links and node colors."""
    if tree is None:
        return ["E"]
    return ["N", tree[1], str(tree[0] == "R").lower(), *wire_tree(tree[2]), *wire_tree(tree[3])]


def encode_spark(cases):
    """Frame independent deletion candidates for the native judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["v"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
