"""Generate tree rotations with independent membership and ordering oracles."""

import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 at every input and candidate node. "
                      "Negative values and values above U64'Last are listed as machine bounds. "
                      "Trees preserve shape and duplicates as null or [value, left, right].",
    "control": "The weakened control retains the original input predicate, nonemptiness, "
               "output ordering and value-set equality, allowing any output root.",
}


def shaped(values, shape="balanced"):
    """Build a strict BST from sorted distinct integers with a chosen shape."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(shape, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], shape), shaped(values[middle + 1:], shape)]


def members(tree):
    """Enumerate stored integers, retaining duplicates."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def ordered(tree, low=None, high=None):
    """Check every node against its strict ancestor bounds."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[1], low, value) and ordered(tree[2], value, high))


def valid_input(tree):
    """Recognize strict BSTs with a root, left child and left-left grandchild."""
    return (tree is not None and tree[1] is not None and tree[1][1] is not None
            and ordered(tree))


def rooted(values, root, shape="balanced"):
    """Build a BST with a prescribed root and independently shaped children."""
    return [str(root), shaped([x for x in values if x < root], shape),
            shaped([x for x in values if x > root], shape)]


def post(tree, candidate):
    """Check the three output clauses for a valid input."""
    return (ordered(candidate) and set(members(candidate)) == set(members(tree))
            and candidate is not None and candidate[0] == tree[1][1][0])


def smoke_cases():
    """Exercise acceptance, both contract failures and decoding recovery."""
    tree = shaped([0, 1, 2], "left")
    correct = shaped([0, 1, 2], "right")
    valid = {"tree": tree}
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": tree},
            {"id": "smoke-pre", "input": {"tree": shaped([0, 1])}, "candidate": correct},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=211, include_near_misses=True):
    """Yield eighty valid inputs and ten structural or ordering near-misses."""
    high = 2**64 - 1
    fixtures = [list(range(3)), list(range(4)), list(range(5)), [0, 1, high],
                [0, high - 1, high], [-1, 0, 1], [0, 1, high + 1],
                [-3, -2, -1], [high, high + 1, high + 2], list(range(16)),
                list(range(8)), [0, 5, 7, 8, 9, 10], [0, 1, 2, 3, high],
                [1, 3, 5, 7, 9], [0, 2, 4, 6, 8, 10, 12], [2, 4, 6]]
    rng = random.Random(seed)
    inputs = [(shaped(v, "left"), "fixture") for v in fixtures]
    for _ in range(64):
        values = sorted(rng.sample(range(128), rng.randrange(3, 17)))
        root = rng.randrange(2, len(values))
        left = rng.randrange(1, root)
        tree = [str(values[root]), rooted(values[:root], values[left]),
                shaped(values[root + 1:])]
        inputs.append((tree, "generated"))
    if include_near_misses:
        inputs += [(None, "missing-root"), (shaped([0]), "missing-left"),
                   (shaped([0, 1], "left"), "missing-grandchild"),
                   (["4", ["5", ["1", None, None], None], None], "input-left-ordering"),
                   (["4", ["2", ["1", None, None], None], ["3", None, None]],
                    "input-right-ordering"),
                   (["4", ["4", ["1", None, None], None], None], "input-left-equal"),
                   (["4", ["2", ["1", None, None], None], ["4", None, None]],
                    "input-right-equal"),
                   (["8", ["4", ["5", None, None], None], None], "input-deep-left"),
                   (["8", ["4", ["2", None, None], ["3", None, None]], None],
                    "input-deep-right"),
                   (["8", ["4", ["2", None, None], ["9", None, None]], None],
                    "input-ancestor-ordering")]
    for index, (tree, origin) in enumerate(inputs):
        valid = valid_input(tree)
        if valid:
            values = sorted(set(members(tree)))
            root = int(tree[1][1][0])
            correct = rooted(values, root)
            candidates = [(rooted(values, root, style), "correct-" + style)
                          for style in ("balanced", "left", "right")]
            candidates.append((tree, "wrong-root"))
            candidates.append((rooted([v for v in values if v != int(tree[0])], root), "lost-value"))
            extra = next(x for x in range(len(values) + 1) if x not in values)
            candidates.append((rooted(sorted(values + [extra]), root), "extra-value"))
            candidates.append(([str(root), correct[2], correct[1]], "output-ordering"))
            candidates.append(([str(root), correct[1], [str(root), None, correct[2]]], "duplicate-value"))
            candidates.append((None, "empty-output"))
            candidates.append((rooted(sorted(values + [high + 1]), root), "candidate-above-U64"))
            candidates.append((rooted(sorted(set(values) | {-1}), root), "candidate-negative"))
        else:
            correct = None
            candidates = [(None, origin), (shaped([0, 1, 2]), origin)]
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = post(tree, candidate) if valid else False
            yield {"schema": 1, "problem": "bst_zigzig", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": candidate, "correct": correct, "expected_pre": valid,
                   "expected_post": accepted,
                   "tags": [origin, *tags, "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Associate every stored integer with its JSON field path."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List input and output integers outside the observed U64 range."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a preorder traversal using explicit empty and node markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Encode separate input and candidate trees for the native judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]), *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
