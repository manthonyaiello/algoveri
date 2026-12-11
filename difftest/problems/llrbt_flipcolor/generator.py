"""Generate colored trees and candidate outputs for the original contracts."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for every input and candidate node. "
                      "Negative values and values above U64'Last are machine-bound exclusions. "
                      "Nodes are [decimal value, red Boolean, left, right]; null is empty. "
                      "Both balanced and invalid black heights are retained.",
    "control": "The weakened control retains the original precondition, value-set equality, "
               "strict ordering, nonempty output children and all three color changes, "
               "dropping black-height preservation.",
}


def shaped(values, style="balanced"):
    """Build a black strict BST from sorted distinct integers in a selected shape."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(style, len(values) // 2)
    return [str(values[middle]), False, shaped(values[:middle], style),
            shaped(values[middle + 1:], style)]


def nodes(tree):
    """Enumerate mutable nodes in preorder, retaining shape and duplicate values."""
    if tree is not None:
        yield tree
        yield from nodes(tree[2])
        yield from nodes(tree[3])


def members(tree):
    """Collect the mathematical set of stored integer values."""
    return {int(node[0]) for node in nodes(tree)}


def color(tree):
    """Return redness, with empty nodes treated as black."""
    return tree is not None and tree[1]


def ordered(tree, low=None, high=None):
    """Check strict BST ordering with independent lower and upper bounds."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[2], low, value) and ordered(tree[3], value, high))


def black_height(tree):
    """Compute the original integer black height, including its invalid sentinel."""
    if tree is None:
        return 1
    left, right = black_height(tree[2]), black_height(tree[3])
    return left + int(not tree[1]) if left != -1 and right != -1 and left == right else -1


def pre(tree):
    """Check all original Lean input conjuncts without imposing balance."""
    return (tree is not None and ordered(tree) and tree[2] is not None
            and tree[3] is not None and color(tree[2]) == color(tree[3])
            and color(tree) != color(tree[2]))


def clauses(initial, candidate):
    """Evaluate the six postcondition conjuncts independently."""
    return {"values": members(candidate) == members(initial),
            "ordering": ordered(candidate),
            "black-height": black_height(candidate) == black_height(initial),
            "root-color": candidate is not None and color(candidate) != color(initial),
            "left-color": candidate is not None and color(candidate[2]) != color(initial[2]),
            "right-color": candidate is not None and color(candidate[3]) != color(initial[3])}


def flip(tree):
    """Toggle the root and its two nonempty children on an independent copy."""
    result = copy.deepcopy(tree)
    for node in (result, result[2], result[3]):
        node[1] = not node[1]
    return result


def colored_outputs(initial):
    """Enumerate colors on the input shape and three alternative BST shapes."""
    values = sorted(members(initial))
    shapes = [initial, *(shaped(values, style) for style in ("balanced", "left", "right"))]
    for shape in shapes:
        candidate = copy.deepcopy(shape)
        locations = list(nodes(candidate))
        for mask in range(2 ** len(locations)):
            for index, node in enumerate(locations):
                node[1] = bool(mask & (1 << index))
            yield copy.deepcopy(candidate)


def candidates(initial):
    """Select valid outputs and isolated failures for every output conjunct."""
    correct = []
    failures = {}
    seen = set()
    for candidate in [flip(initial), *colored_outputs(initial)]:
        key = json.dumps(candidate)
        if key in seen:
            continue
        seen.add(key)
        failed = [name for name, accepted in clauses(initial, candidate).items() if not accepted]
        if not failed and len(correct) < 3:
            correct.append(candidate)
        elif len(failed) == 1:
            failures.setdefault(failed[0], candidate)
    if not correct:
        raise ValueError("input has no accepted candidate in the finite output search")
    exemplar = correct[0]
    wrong_values = copy.deepcopy(exemplar)
    for node in nodes(wrong_values):
        node[0] = str(int(node[0]) + 1)
    wrong_order = copy.deepcopy(exemplar)
    locations = list(nodes(wrong_order))
    locations[0][0], locations[1][0] = locations[1][0], locations[0][0]
    choices = [(candidate, "correct-shape") for candidate in correct]
    choices.extend((candidate, "isolated-" + name) for name, candidate in failures.items())
    choices.extend([(wrong_values, "changed-values"), (wrong_order, "changed-ordering"),
                    (initial, "unchanged-colors"), (None, "empty")])
    combined = {}
    for candidate, tag in choices:
        combined.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
    return exemplar, list(combined.values())


def valid_inputs(seed):
    """Draw sixteen fixtures and sixty-four small colored BSTs from the Lean precondition."""
    high = 2 ** 64 - 1
    fixtures = [(list(range(size)), red) for size in (3, 4, 5, 7) for red in (False, True)]
    fixtures.extend([([-1, 0, 1], False), ([0, 1, high], True),
                     ([0, high - 1, high], False), ([0, 1, high + 1], True),
                     ([-2, -1, 0, 1], False), ([0, 1, 2, high + 1], False),
                     ([0, 1, 2, 3, high], True), ([high - 2, high - 1, high], True)])
    rng = random.Random(seed)
    for index in range(80):
        if index < len(fixtures):
            values, red = fixtures[index]
        else:
            values = sorted(rng.sample(range(128), rng.randrange(3, 8)))
            red = bool(rng.getrandbits(1))
        initial = shaped(values)
        for node in nodes(initial):
            node[1] = bool(rng.getrandbits(1))
        initial[1] = red
        initial[2][1] = initial[3][1] = not red
        yield initial, "fixture" if index < len(fixtures) else "generated"


def pre_misses():
    """Construct input violations at root existence, ordering, children and colors."""
    initial = ["1", False, ["0", True, None, None], ["2", True, None, None]]
    yield None, "empty-root"
    for child, tag in ((2, "empty-left"), (3, "empty-right")):
        wrong = copy.deepcopy(initial)
        wrong[child] = None
        yield wrong, tag
    wrong = copy.deepcopy(initial)
    wrong[2][0] = "2"
    yield wrong, "ordering"
    wrong = copy.deepcopy(initial)
    wrong[3][1] = False
    yield wrong, "child-colors"
    wrong = copy.deepcopy(initial)
    wrong[1] = True
    yield wrong, "root-color"


def generate(seed=212, include_pre_misses=True):
    """Yield deterministic candidates, optionally extending the batch with invalid inputs."""
    for index, (initial, origin) in enumerate(valid_inputs(seed)):
        correct, choices = candidates(initial)
        for number, (candidate, tags) in enumerate(choices):
            decisions = clauses(initial, candidate)
            yield {"schema": 1, "problem": "llrbt_flipcolor", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": initial},
                   "candidate": candidate, "correct": correct,
                   "expected_pre": True,
                   "expected_post": all(decisions.values()),
                   "tags": [origin, "red-root" if color(initial) else "black-root",
                            "invalid-height" if black_height(initial) == -1 else "balanced-height",
                            *tags, *("fails-" + name for name, accepted in decisions.items()
                                     if not accepted)]}
    if include_pre_misses:
        for index, (initial, tag) in enumerate(pre_misses(), 80):
            yield {"schema": 1, "problem": "llrbt_flipcolor", "id": f"i{index:03d}-c0",
                   "input_index": index, "seed": seed, "input": {"tree": initial},
                   "candidate": None, "correct": None,
                   "expected_pre": False, "expected_post": False,
                   "tags": ["pre-near-miss", tag]}


def smoke_cases():
    """Exercise acceptance, Pre/Post failures, malformed input and recovery."""
    initial = ["1", False, ["0", True, None, None], ["2", True, None, None]]
    correct = flip(initial)
    valid = {"tree": initial}
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": initial},
            {"id": "smoke-pre", "input": {"tree": None}, "candidate": correct},
            {"id": "smoke-malformed", "input": valid,
             "candidate": ["invalid", False, None, None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def tree_fields(tree, path):
    """Associate every stored integer with its exact JSON field path."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "U64"
        yield from tree_fields(tree[2], path + "[2]")
        yield from tree_fields(tree[3], path + "[3]")


def machine_bounds(case, bounds):
    """List each out-of-range input and candidate value against observed bounds."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a preorder traversal with empty/node markers and explicit colors."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], str(tree[1]).upper(), *wire_tree(tree[2]), *wire_tree(tree[3])]


def encode_spark(cases):
    """Encode independently framed cases for the native colored-tree judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
