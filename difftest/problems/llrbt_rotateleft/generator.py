"""Generate colored-tree rotations and finite contract boundary candidates."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Colored trees are null or [color, value, left, right], with R/B colors. "
                      "Lean Int node values map to Verus-compatible SPARK U64. Negative values "
                      "and values above U64'Last are listed as machine bounds. Lean requires "
                      "a red right child; SPARK additionally requires input BST ordering.",
    "control": "The weakened SPARK control retains the original precondition, output "
               "nonemptiness, BST ordering and value-set equality, dropping color and "
               "black-height clauses. Lean's view equality and input BST check form the "
               "antecedent of its output implication.",
}


def node(value, left=None, right=None, color="B"):
    """Construct one colored node with a decimal-string value."""
    return [color, str(value), left, right]


def members(tree):
    """Enumerate stored values, preserving duplicates in the traversal."""
    if tree is not None:
        yield int(tree[1])
        yield from members(tree[2])
        yield from members(tree[3])


def ordered(tree, low=None, high=None):
    """Check strict BST ordering by recursively narrowing value bounds."""
    if tree is None:
        return True
    value = int(tree[1])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[2], low, value) and ordered(tree[3], value, high))


def black_height(tree):
    """Count black nodes including null, returning minus one for unequal paths."""
    if tree is None:
        return 1
    left, right = black_height(tree[2]), black_height(tree[3])
    return left + (tree[0] == "B") if left != -1 and right != -1 and left == right else -1


def pre(tree):
    """Recognize exactly the Lean root and red-right-child precondition."""
    return tree is not None and tree[3] is not None and tree[3][0] == "R"


def post(tree, result):
    """Evaluate Lean's implication independently of the finite Lean implementation."""
    if set(members(result)) != set(members(tree)) or not ordered(tree):
        return True
    return (ordered(result) and result is not None and result[0] == tree[0]
            and result[2] is not None and result[2][0] == "R"
            and (black_height(tree) == -1 or black_height(result) == black_height(tree)))


def rotate(tree):
    """Produce the ordinary left rotation with root-color transfer."""
    if not pre(tree):
        return None
    color, value, left, right = copy.deepcopy(tree)
    _, pivot, middle, outer = right
    return node(pivot, node(value, left, middle, "R"), outer, color)


def shaped(values, rng):
    """Build a randomly shaped and colored strict BST from sorted unique values."""
    if not values:
        return None
    middle = rng.randrange(len(values))
    return node(values[middle], shaped(values[:middle], rng),
                shaped(values[middle + 1:], rng), rng.choice(["R", "B"]))


def smoke_cases():
    """Exercise acceptance, both rejection phases, malformed input and recovery."""
    initial = node(1, right=node(2, color="R"))
    correct = rotate(initial)
    wrong = copy.deepcopy(correct)
    wrong[0] = "R"
    return [{"id": "smoke-accept", "input": {"tree": initial}, "candidate": correct},
            {"id": "smoke-post", "input": {"tree": initial}, "candidate": wrong},
            {"id": "smoke-pre", "input": {"tree": node(1)}, "candidate": correct},
            {"id": "smoke-malformed", "input": {"tree": initial},
             "candidate": node("invalid")},
            {"id": "smoke-after-malformed", "input": {"tree": initial}, "candidate": correct},
            {"id": "smoke-ambient", "input": {"tree": initial}, "candidate": correct}]


def generate(seed=213):
    """Yield eighty inputs with implication, ordering, color and height boundaries."""
    high = 2**64 - 1
    inputs = [
        (node(1, right=node(2, color="R")), "minimal-black"),
        (node(1, right=node(2, color="R"), color="R"), "minimal-red"),
        (node(2, node(1), node(4, node(3), node(5), "R")), "balanced-height"),
        (node(2, node(1, color="R"), node(3, color="R")), "red-left"),
        (node(2, node(1), node(3, color="R")), "invalid-height"),
        (node(2, right=node(1, color="R")), "input-order-right"),
        (node(2, node(3), node(4, color="R")), "input-order-left"),
        (node(2, right=node(2, color="R")), "input-duplicate"),
        (node(0, right=node(high, color="R")), "u64-endpoints"),
        (node(-1, right=node(0, color="R")), "negative-input"),
        (node(high, right=node(high + 1, color="R")), "above-u64-input"),
        (node(0, node(-1), node(1, color="R")), "negative-descendant"),
        (None, "pre-empty-root"),
        (node(1), "pre-empty-right"),
        (node(1, right=node(2)), "pre-black-right"),
        (node(1, right=node(2, node(0), color="B")), "pre-black-right-descendant"),
    ]
    rng = random.Random(seed)
    for _ in range(64):
        values = sorted(rng.sample(range(128), rng.randrange(2, 11)))
        split = rng.randrange(len(values) - 1)
        left = shaped(values[:split], rng)
        right = shaped(values[split + 1:], rng)
        right[0] = "R"
        tree = node(values[split], left, right, rng.choice(["R", "B"]))
        inputs.append((tree, "generated"))
    for index, (tree, origin) in enumerate(inputs):
        correct = rotate(tree)
        candidates = [(correct, "rotation"), (None, "empty-view-antecedent"),
                      (copy.deepcopy(tree), "identity"),
                      (node(high + 1), "above-u64-output"),
                      (node(-1), "negative-output")]
        if correct is not None:
            wrong_color = copy.deepcopy(correct)
            wrong_color[0] = "R" if correct[0] == "B" else "B"
            black_left = copy.deepcopy(correct)
            black_left[2][0] = "B"
            wrong_order = copy.deepcopy(correct)
            wrong_order[2], wrong_order[3] = wrong_order[3], wrong_order[2]
            lost = copy.deepcopy(correct)
            lost[2] = None
            extra = copy.deepcopy(correct)
            extra[1] = str(high + 2 if high in set(members(tree)) else high)
            candidates.extend([(wrong_color, "root-color"), (black_left, "left-color"),
                               (wrong_order, "output-order"), (lost, "lost-value-antecedent"),
                               (extra, "changed-value-antecedent")])
            if correct[2][2] is not None:
                height = copy.deepcopy(correct)
                height[2][2][0] = "R" if height[2][2][0] == "B" else "B"
                candidates.append((height, "black-height"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted_pre = pre(tree)
            accepted_post = post(tree, candidate) if accepted_pre else False
            yield {"schema": 1, "problem": "llrbt_rotateleft", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": candidate, "correct": correct, "expected_pre": accepted_pre,
                   "expected_post": accepted_post,
                   "tags": [origin, *tags, "correct" if accepted_post else "wrong"]}


def tree_fields(tree, path):
    """Associate every stored value with its exact JSON field path."""
    if tree is not None:
        yield path + "[1]", int(tree[1]), "U64"
        yield from tree_fields(tree[2], path + "[2]")
        yield from tree_fields(tree[3], path + "[3]")


def machine_bounds(case, bounds):
    """List input and output values outside the compiler-observed U64 range."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a colored preorder traversal with explicit node and empty markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], tree[1], *wire_tree(tree[2]), *wire_tree(tree[3])]


def encode_spark(cases):
    """Encode one independently framed tree pair for each native invocation."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
