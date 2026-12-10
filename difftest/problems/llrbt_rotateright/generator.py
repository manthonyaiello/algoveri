"""Generate colored-tree candidates for the original right-rotation contracts."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to Verus U64 for every input and candidate node. "
                      "Negative values and values above U64'Last are machine bounds. "
                      "Nodes are [decimal value, red Boolean, left, right]; null is empty. "
                      "Lean Pre requires a red left child. SPARK additionally requires a BST. "
                      "Lean Post is (view equality AND input BST) IMPLIES the remaining clauses; "
                      "its black-height clause is conditional on a valid input height. "
                      "SPARK requires value equality and unconditional height equality.",
    "control": "The weakened control retains the original SPARK precondition, output BST, "
               "value equality, unconditional black-height equality and a red right child, "
               "dropping only old-root color preservation.",
}


def shaped(values, style="balanced"):
    """Build a black strict BST from sorted distinct integers in a chosen shape."""
    if not values:
        return None
    middle = {"left": len(values) - 1, "right": 0}.get(style, len(values) // 2)
    return [str(values[middle]), False, shaped(values[:middle], style),
            shaped(values[middle + 1:], style)]


def nodes(tree):
    """Enumerate mutable nodes in preorder, retaining their exact locations."""
    if tree is not None:
        yield tree
        yield from nodes(tree[2])
        yield from nodes(tree[3])


def members(tree):
    """Collect the mathematical set of stored integer values."""
    return {int(node[0]) for node in nodes(tree)}


def color(tree):
    """Return redness, treating empty trees as black."""
    return tree is not None and tree[1]


def ordered(tree, low=None, high=None):
    """Check strict ordering using independent ancestor bounds."""
    if tree is None:
        return True
    value = int(tree[0])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[2], low, value) and ordered(tree[3], value, high))


def black_height(tree):
    """Compute black height, including the original invalid sentinel."""
    if tree is None:
        return 1
    left, right = black_height(tree[2]), black_height(tree[3])
    return left + int(not tree[1]) if left != -1 and right != -1 and left == right else -1


def pre(tree):
    """Check the unchanged Lean precondition independently of BST ordering."""
    return tree is not None and color(tree[2])


def rotate(tree):
    """Construct a right rotation on a copy of a root with a red left child."""
    root = copy.deepcopy(tree)
    promoted = root[2]
    root[2] = promoted[3]
    promoted[3] = root
    promoted[1], root[1] = root[1], True
    return promoted


def clauses(initial, candidate):
    """Evaluate each SPARK output clause independently for coverage metadata."""
    return {"nonempty": candidate is not None,
            "ordering": ordered(candidate),
            "values": members(candidate) == members(initial),
            "black-height": black_height(candidate) == black_height(initial),
            "root-color": candidate is not None and color(candidate) == color(initial),
            "right-exists": candidate is not None and candidate[3] is not None,
            "right-red": candidate is not None and color(candidate[3])}


def lean_post(initial, candidate):
    """Evaluate the original implication and its conditional height consequent."""
    decisions = clauses(initial, candidate)
    antecedent = decisions["values"] and ordered(initial)
    consequent = all(decisions[name] for name in
                     ("ordering", "nonempty", "root-color", "right-red"))
    height = black_height(initial) == -1 or decisions["black-height"]
    return not antecedent or (consequent and height)


def colored_outputs(initial):
    """Enumerate colors on four small shapes with the same stored-value set."""
    values = sorted(members(initial))
    for shape in [rotate(initial), *(shaped(values, style)
                                    for style in ("balanced", "left", "right"))]:
        candidate = copy.deepcopy(shape)
        locations = list(nodes(candidate))
        for mask in range(2 ** len(locations)):
            for index, node in enumerate(locations):
                node[1] = bool(mask & (1 << index))
            yield copy.deepcopy(candidate)


def candidates(initial):
    """Choose valid shapes, isolated clause failures and coupled boundary cases."""
    correct = rotate(initial)
    accepted = []
    isolated = {}
    for candidate in [correct, *colored_outputs(initial)]:
        decisions = clauses(initial, candidate)
        failures = [name for name, value in decisions.items() if not value]
        if not failures and len(accepted) < 3 and candidate not in accepted:
            accepted.append(candidate)
        elif len(failures) == 1:
            isolated.setdefault(failures[0], candidate)
    choices = [(correct, "rotation"), *((candidate, "correct-shape") for candidate in accepted)]
    choices.extend((candidate, "isolated-" + name) for name, candidate in isolated.items())
    wrong_color = copy.deepcopy(correct)
    wrong_color[1] = not wrong_color[1]
    wrong_right = copy.deepcopy(correct)
    wrong_right[3][1] = False
    wrong_order = copy.deepcopy(correct)
    wrong_order[0], wrong_order[3][0] = wrong_order[3][0], wrong_order[0]
    shifted = copy.deepcopy(correct)
    for node in nodes(shifted):
        node[0] = str(int(node[0]) + 1)
    absent_right = copy.deepcopy(correct)
    absent_right[3] = None
    extra = copy.deepcopy(correct)
    leaf = extra
    while leaf[3] is not None:
        leaf = leaf[3]
    leaf[3] = [str(max(members(initial)) + 1), True, None, None]
    choices.extend([(wrong_color, "changed-root-color"), (wrong_right, "black-right-child"),
                    (wrong_order, "changed-ordering"), (shifted, "changed-values"),
                    (absent_right, "absent-right"), (extra, "extra-value"),
                    (None, "empty"), (initial, "unchanged-input")])
    combined = {}
    for candidate, tag in choices:
        combined.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
    return correct, list(combined.values())


def valid_inputs(seed):
    """Draw eighty Lean-valid inputs across ordering, bounds, colors and heights."""
    high = 2 ** 64 - 1
    fixtures = [([0, 1], "left"), ([0, 1, 2], "balanced"),
                ([0, 1, 2], "left"), ([0, 1, 2, 3], "left"),
                ([0, 1, 2, 3, 4], "balanced"), (list(range(7)), "balanced"),
                ([-1, 0], "left"), ([0, high], "left"),
                ([high - 1, high], "left"), ([0, high + 1], "left"),
                ([-2, -1, 0], "balanced"), ([0, 1, high + 1], "balanced"),
                ([0, 1, 2, 3], "balanced"), (list(range(6)), "balanced"),
                ([0, 1, 2], "balanced"), ([0, 1, 2], "left")]
    rng = random.Random(seed)
    for index in range(80):
        if index < len(fixtures):
            values, style = fixtures[index]
        else:
            values = sorted(rng.sample(range(128), rng.randrange(2, 8)))
            style = rng.choice(["balanced", "left"])
        initial = shaped(values, style)
        for node in nodes(initial):
            node[1] = bool(rng.getrandbits(1))
        initial[2][1] = True
        if index in (0, 1):
            initial[1] = False
        if index == 1:
            initial[3][1] = False
        if index == 2:
            initial[2][2][1] = True
        if index in (14, 15, 28, 42, 56, 70):
            initial[2][0] = initial[0] if index % 2 else str(int(initial[0]) + 1)
        yield initial, "fixture" if index < len(fixtures) else "generated"


def pre_misses():
    """Violate root existence, left existence and left redness at their boundaries."""
    yield None, "empty-root"
    yield ["1", False, None, None], "empty-left"
    yield ["1", True, None, ["2", False, None, None]], "empty-left-with-right"
    yield ["1", False, ["0", False, None, None], None], "black-left"
    yield ["1", True, ["0", False, None, None], ["2", False, None, None]], "black-left-red-root"


def generate(seed=214):
    """Yield deterministic cases with explicit Lean Pre/Post oracles and coverage."""
    for index, (initial, origin) in enumerate(valid_inputs(seed)):
        assert pre(initial)
        correct, choices = candidates(initial)
        assert lean_post(initial, correct)
        for number, (candidate, tags) in enumerate(choices):
            decisions = clauses(initial, candidate)
            yield {"schema": 1, "problem": "llrbt_rotateright", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": initial},
                   "candidate": candidate, "correct": correct, "expected_pre": True,
                   "expected_post": lean_post(initial, candidate),
                   "failed_spark_postconditions": [name for name, value in decisions.items() if not value],
                   "tags": [origin, "bst-input" if ordered(initial) else "non-bst-input",
                            "invalid-height" if black_height(initial) == -1 else "balanced-height",
                            "red-root" if color(initial) else "black-root", *tags]}
    for index, (initial, tag) in enumerate(pre_misses(), 80):
        assert not pre(initial)
        yield {"schema": 1, "problem": "llrbt_rotateright", "id": f"i{index:03d}-c0",
               "input_index": index, "seed": seed, "input": {"tree": initial},
               "candidate": None, "correct": None, "expected_pre": False,
               "expected_post": False, "tags": ["pre-near-miss", tag]}


def smoke_cases():
    """Exercise acceptance, Pre/Post failures, malformed input and recovery."""
    initial = ["1", False, ["0", True, None, None], None]
    correct = rotate(initial)
    wrong = copy.deepcopy(correct)
    wrong[3][1] = False
    valid = {"tree": initial}
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": wrong},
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
