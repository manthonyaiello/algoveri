"""Generate shape-preserving right-rotation candidates for both contract judges."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 at every input and candidate node. "
                      "Values below zero or above U64'Last are machine-bound exclusions. "
                      "Trees are null or [decimal-string value, left, right].",
    "control": "The weakened control retains the original precondition, output ordering, "
               "value-set equality and promoted-root clause, dropping the right-child clauses.",
}


def shaped(values, style="balanced"):
    """Build a strict BST from sorted distinct values with the chosen shape."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(style, len(values) // 2)
    return [str(values[middle]), shaped(values[:middle], style), shaped(values[middle + 1:], style)]


def members(tree):
    """Enumerate stored values while preserving duplicate occurrences."""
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


def valid_input(tree):
    """Check the three input requirements independently of the Lean judge."""
    return tree is not None and tree[1] is not None and ordered(tree)


def output_for(values, promoted, old_root, style="balanced"):
    """Keep the two required roots while varying the three remaining subtree shapes."""
    return [str(promoted), shaped([x for x in values if x < promoted], style),
            [str(old_root), shaped([x for x in values if promoted < x < old_root], style),
             shaped([x for x in values if old_root < x], style)]]


def failed_postconditions(tree, candidate):
    """Identify every false output clause for a valid input and candidate."""
    right = candidate[2] if candidate is not None else None
    clauses = {
        "ordering": ordered(candidate),
        "membership": set(members(candidate)) == set(members(tree)),
        "promoted-root": candidate is not None and candidate[0] == tree[1][0],
        "right-child": right is not None,
        "right-root": right is not None and right[0] == tree[0],
    }
    return [name for name, holds in clauses.items() if not holds]


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed input and recovery."""
    tree = ["2", ["1", None, None], ["3", None, None]]
    correct = ["1", None, ["2", None, ["3", None, None]]]
    return [{"id": "smoke-accept", "input": {"tree": tree}, "candidate": correct},
            {"id": "smoke-post", "input": {"tree": tree}, "candidate": tree},
            {"id": "smoke-pre", "input": {"tree": ["1", None, None]}, "candidate": correct},
            {"id": "smoke-malformed", "input": {"tree": tree},
             "candidate": ["invalid", None, None]},
            {"id": "smoke-after-malformed", "input": {"tree": tree}, "candidate": correct},
            {"id": "smoke-ambient", "input": {"tree": tree}, "candidate": correct}]


def input_misses():
    """Supply absent roots, absent left children and local or deep ordering failures."""
    return [(None, "absent-root"), (["1", None, None], "absent-left"),
            (["1", None, ["2", None, None]], "absent-left-with-right"),
            (["1", ["2", None, None], None], "left-order"),
            (["1", ["1", None, None], None], "duplicate-left"),
            (["3", ["1", None, ["4", None, None]], None], "deep-order"),
            (["3", ["1", None, None], ["2", None, None]], "right-order")]


def generate(seed=209, include_pre_misses=True):
    """Yield eighty valid inputs and the enabled precondition boundary cases."""
    high = 2**64 - 1
    fixtures = [([0, 1], 1, 0), ([0, 1, 2], 1, 0), ([0, 1, 2], 2, 1),
                ([0, 1, 2, 3], 3, 0), ([0, 1, 2, 3], 3, 1),
                ([0, 1, 2, 3, 4], 4, 2), ([0, high], 1, 0),
                ([high - 2, high - 1, high], 2, 0), ([-1, 0, 1], 2, 0),
                ([0, high, high + 1], 2, 0), ([-2, -1], 1, 0),
                ([high, high + 1], 1, 0), (list(range(16)), 15, 7),
                (list(range(16)), 8, 3), (list(range(16)), 1, 0),
                ([0, 2, 4, 6, 8, 10, 12], 5, 1)]
    rng = random.Random(seed)
    inputs = [(values, root, left, "fixture") for values, root, left in fixtures]
    for _ in range(64):
        values = sorted(rng.sample(range(128), rng.randrange(2, 17)))
        root = rng.randrange(1, len(values))
        inputs.append((values, root, rng.randrange(root), "generated"))
    for index, (values, root_index, left_index, origin) in enumerate(inputs):
        root, promoted = values[root_index], values[left_index]
        style = rng.choice(["balanced", "left", "right"])
        tree = [str(root), [str(promoted), shaped(values[:left_index], style),
                           shaped(values[left_index + 1:root_index], style)],
                shaped(values[root_index + 1:], style)]
        correct = output_for(values, promoted, root)
        candidates = [(output_for(values, promoted, root, mode), "correct-" + mode)
                      for mode in ("balanced", "left", "right")]
        candidates.extend([(None, "empty-output"),
                           ([str(promoted), shaped([x for x in values if x != promoted]), None],
                            "absent-right"),
                           ([str(promoted), correct[1],
                             [str(promoted), correct[2][1], correct[2][2]]], "duplicate-order")])
        removable = next((x for x in values if x not in (root, promoted)), None)
        if removable is not None:
            candidates.append((output_for([x for x in values if x != removable], promoted, root),
                               "lost-value"))
        extra = next(x for x in range(len(values) + 1) if x not in values)
        candidates.append((output_for(sorted(values + [extra]), promoted, root), "extra-value"))
        for alternate in [x for x in values if x < root and x != promoted][:1]:
            candidates.append((output_for(values, alternate, root), "wrong-promoted-root"))
        for alternate in [x for x in values if x > promoted and x != root][:1]:
            candidates.append((output_for(values, promoted, alternate), "wrong-right-root"))
        wrong = copy.deepcopy(correct)
        wrong[1] = [str(promoted), wrong[1], None]
        candidates.append((wrong, "ordering-only-duplicate"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            failures = failed_postconditions(tree, candidate)
            good = not failures
            for tag, clause in (("wrong-promoted-root", "promoted-root"),
                                ("wrong-right-root", "right-root")):
                if tag in tags and failures != [clause]:
                    raise ValueError("candidate does not isolate " + clause)
            yield {"schema": 1, "problem": "bst_zig", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": candidate, "correct": correct, "expected_post": good,
                   "failed_postconditions": failures,
                   "tags": [origin, style, *tags, "correct" if good else "wrong"]}
    if include_pre_misses:
        for index, (tree, tag) in enumerate(input_misses(), len(inputs)):
            yield {"schema": 1, "problem": "bst_zig", "id": f"i{index:03d}-c0",
                   "input_index": index, "seed": seed, "input": {"tree": tree},
                   "candidate": None, "correct": None, "expected_pre": False,
                   "expected_post": None, "tags": ["precondition-near-miss", tag]}


def tree_fields(tree, path):
    """Associate each stored value with its JSON location and native scalar type."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List out-of-range values in both the input and candidate trees."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame preorder nodes with explicit empty children and decimal values."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Encode independently framed input and candidate trees for the native judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]), *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
