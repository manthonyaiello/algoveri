"""Generate colored insertion candidates with finite invariant oracles."""

from copy import deepcopy
from functools import lru_cache
import json
import random


DESCRIPTION = {
    "representation": "Trees are null or [red, value, left, right], preserving color, "
                      "shape and duplicates. Lean Int maps to U64 for v and every node; "
                      "negative values and values above U64'Last are machine bounds.",
    "control": "The weakened contract retains Is_Llrbt on input, nonempty output and "
               "exact value-set insertion, dropping the output Is_Llrbt invariant.",
}


def members(tree):
    """Enumerate stored values with multiplicity."""
    if tree is not None:
        yield int(tree[1])
        yield from members(tree[2])
        yield from members(tree[3])


def ordered(tree, low=None, high=None):
    """Check strict BST ordering with independently propagated bounds."""
    if tree is None:
        return True
    value = int(tree[1])
    return ((low is None or low < value) and (high is None or value < high)
            and ordered(tree[2], low, value) and ordered(tree[3], value, high))


def height(tree):
    """Return black height, counting null as one, or minus one for imbalance."""
    if tree is None:
        return 1
    left, right = height(tree[2]), height(tree[3])
    return left + int(not tree[0]) if left != -1 and left == right else -1


def red(tree):
    """Return whether a present node is red."""
    return tree is not None and tree[0]


def red_properties(tree):
    """Check right-link color and two consecutive red left children recursively."""
    if tree is None:
        return True
    return (red_properties(tree[2]) and red_properties(tree[3]) and not red(tree[3])
            and not (red(tree[2]) and red(tree[2][2])))


def valid(tree):
    """Decide every input invariant independently of the judges."""
    return ordered(tree) and height(tree) != -1 and red_properties(tree)


@lru_cache(None)
def shapes(size):
    """Enumerate every valid colored ordered shape at the requested small size."""
    if size == 0:
        return (None,)
    result = []
    for left_size in range(size):
        for left in shapes(left_size):
            for right in shapes(size - left_size - 1):
                for color in (False, True):
                    tree = [color, "0", deepcopy(left), deepcopy(right)]
                    assign(tree, iter(range(size)))
                    if valid(tree):
                        result.append(tree)
    return tuple(result)


def assign(tree, values):
    """Assign increasing values in order while preserving colors and shape."""
    if tree is not None:
        assign(tree[2], values)
        tree[1] = str(next(values))
        assign(tree[3], values)


def outputs(values):
    """Instantiate every valid small shape for sorted distinct values."""
    for shape in shapes(len(values)):
        tree = deepcopy(shape)
        assign(tree, iter(values))
        yield tree


def paths(tree, prefix=()):
    """Enumerate the paths to all present nodes."""
    if tree is not None:
        yield prefix
        yield from paths(tree[2], prefix + (2,))
        yield from paths(tree[3], prefix + (3,))


def at(tree, path):
    """Locate a node by child indices."""
    for child in path:
        tree = tree[child]
    return tree


def chain(values, colors=None):
    """Build an ordered left chain with specified colors, black by default."""
    tree = None
    for index, value in enumerate(values):
        tree = [colors[index] if colors else False, str(value), tree, None]
    return tree


def right_red_chain(values):
    """Build an ordered all-red right chain with balanced black height."""
    tree = None
    for value in reversed(values):
        tree = [True, str(value), None, tree]
    return tree


def smoke_cases():
    """Exercise both contract failures, malformed colors and error recovery."""
    initial = {"tree": [False, "1", None, None], "v": "2"}
    correct = [False, "2", [True, "1", None, None], None]
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": None},
            {"id": "smoke-pre", "input": {"tree": [False, "1", None,
                    [True, "2", None, None]], "v": "2"}, "candidate": correct},
            {"id": "smoke-malformed", "input": initial,
             "candidate": ["invalid", "1", None, None]},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def nested_near_misses():
    """Yield nested input failures, each isolating one complete LLRBT conjunct."""
    fixtures = [
        ([False, "40", [False, "20", [True, "20", None, None], None],
          [False, "60", None, None]], "pre-nested-duplicate", (False, True, True)),
        ([False, "40", [False, "20", None, None],
          [False, "60", [True, "70", None, None], None]],
         "pre-right-subtree-ordering", (False, True, True)),
        ([False, "80", [True, "40", [False, "20", None, None],
          [False, "60", [True, "30", None, None], None]],
          [False, "100", None, None]], "pre-nested-ancestor-bound", (False, True, True)),
        ([False, "40", [False, "20", None, None],
          [False, "60", None, [True, "70", None, None]]],
         "pre-nested-right-red", (True, True, False)),
        ([False, "40", [False, "20", None, None],
          [False, "60", [False, "50", None, None], None]],
         "pre-nested-black-height", (True, False, True)),
    ]
    for tree, tag, expected in fixtures:
        checks = (ordered(tree), height(tree) != -1, red_properties(tree))
        root = int(tree[1])
        root_ordered = (all(value < root for value in members(tree[2]))
                        and all(value > root for value in members(tree[3])))
        root_red = not red(tree[3]) and not (red(tree[2]) and red(tree[2][2]))
        if checks != expected or not root_ordered or not root_red:
            raise ValueError("nested near miss must isolate its recursive invariant: " + tag)
        yield tree, root, tag


def generate(seed=215):
    """Yield seeded inputs with root and nested invariant near misses and bounds."""
    high = 2**64 - 1
    rng = random.Random(seed)
    fixtures = [([], 0), ([], -1), ([], high + 1), ([0], 0), ([0], 1),
                ([high], high), ([high], high - 1), ([-1, 0, 1], 0),
                ([0, high + 1], 1), ([0, 1], -1), ([0, high], 0),
                ([0, 1, 2], 3), ([0, 1, 2, 3], 4)]
    inputs = []
    for values, value in fixtures:
        alternatives = list(outputs(values))
        inputs.append((deepcopy(rng.choice(alternatives)), value, "fixture"))
    inputs.extend([
        ([True, "2", [True, "1", None, None], None], 3, "red-root-red-left"),
        ([False, "1", [True, "2", None, None], None], 3, "pre-ordering"),
        ([False, "2", [False, "1", None, None], None], 3, "pre-black-height"),
        ([False, "1", None, [True, "2", None, None]], 3, "pre-right-red"),
        (chain([0, 1, 2], [True, True, True]), 3, "pre-double-left-red"),
    ])
    while len(inputs) < 80:
        values = sorted(rng.sample(range(32), rng.randrange(5)))
        value = rng.choice(values + [rng.randrange(32), 0, high])
        inputs.append((deepcopy(rng.choice(list(outputs(values)))), value, "generated"))
    inputs.extend(nested_near_misses())
    for index, (tree, value, origin) in enumerate(inputs):
        values = sorted(set(members(tree)) | {value})
        alternatives = list(outputs(values))
        correct = alternatives[0]
        candidates = [(candidate, "correct-shape") for candidate in alternatives[:3]]
        candidates += [(next(outputs([x for x in values if x != value])), "missing-v")]
        lost = next((x for x in values if x != value), None)
        if lost is not None:
            candidates.append((next(outputs([x for x in values if x != lost])), "lost-element"))
        extra = next(x for x in range(len(values) + 1) if x not in values)
        candidates += [(next(outputs(sorted(values + [extra]))), "extra-element"),
                       (None, "empty"), (chain(values), "black-chain"),
                       (chain(values, [True] * len(values)), "red-chain"),
                       (right_red_chain(values), "right-red-chain"),
                       ([False, str(value), None, deepcopy(correct)], "duplicate-v")]
        for path in paths(correct):
            colored = deepcopy(correct)
            at(colored, path)[0] = not at(colored, path)[0]
            candidates.append((colored, "color-flip"))
        if len(values) >= 2:
            swapped = deepcopy(correct)
            swapped[2], swapped[3] = swapped[3], swapped[2]
            candidates.append((swapped, "ordering-violation"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = valid(candidate) and set(members(candidate)) == set(values)
            yield {"schema": 1, "problem": "llrbt_insert", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"tree": tree, "v": str(value)},
                   "candidate": candidate, "correct": correct, "expected_pre": valid(tree),
                   "expected_post": accepted, "tags": [origin, *tags,
                   "correct" if accepted else "wrong"]}


def tree_fields(tree, path):
    """Identify scalar fields by their exact JSON paths."""
    if tree is not None:
        yield path + "[1]", int(tree[1]), "U64"
        yield from tree_fields(tree[2], path + "[2]")
        yield from tree_fields(tree[3], path + "[3]")


def machine_bounds(case, bounds):
    """List every scalar excluded by the compiler-observed element range."""
    fields = [("input.v", int(case["input"]["v"]), "U64"),
              *tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Encode colors and values in an explicitly framed preorder traversal."""
    if tree is None:
        return ["E"]
    return ["N", str(tree[0]).upper(), tree[1], *wire_tree(tree[2]), *wire_tree(tree[3])]


def encode_spark(cases):
    """Encode each independently constructed input and candidate tree."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["v"], *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
