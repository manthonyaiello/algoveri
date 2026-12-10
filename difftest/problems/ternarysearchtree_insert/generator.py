"""Generate finite key sets, tree shapes and independent contract near misses."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Nodes are null or [decimal byte, terminal flag, left, mid, right]. "
                      "Lean Int characters map to Unsigned_8; every input/key/output character "
                      "outside 0..255 is listed as a machine-bound exclusion.",
    "control": "The weakened contract retains the original precondition, output presence, "
               "nonemptiness and exact key-set equality, dropping output Well_Formed.",
}


def node(value, end=False, left=None, mid=None, right=None):
    """Construct a five-field serialized node."""
    return [str(value), end, left, mid, right]


def shaped(words, style="balanced"):
    """Build a pruned ternary tree for nonempty integer tuples in a chosen shape."""
    if not words:
        return None
    heads = sorted({word[0] for word in words})
    pivot = {"left": len(heads) - 1, "right": 0}.get(style, len(heads) // 2)
    value = heads[pivot]
    return node(value, (value,) in words,
                shaped({word for word in words if word[0] < value}, style),
                shaped({word[1:] for word in words if word[0] == value and len(word) > 1}, style),
                shaped({word for word in words if word[0] > value}, style))


def view(tree):
    """Collect represented words without relying on search ordering."""
    if tree is None:
        return set()
    value, end, left, mid, right = tree
    return (view(left) | view(right) | {(int(value),) + word for word in view(mid)}
            | ({(int(value),)} if end else set()))


def empty(tree):
    """Recognize a present, nonterminal leaf."""
    return tree is not None and not tree[1] and all(child is None for child in tree[2:])


def valid(tree):
    """Check bytes, recursive pruning and represented first-character ordering."""
    if tree is None:
        return True
    value, _, left, mid, right = tree
    value = int(value)
    return (0 <= value < 256 and all(valid(child) and not empty(child) for child in tree[2:])
            and all(word[0] < value for word in view(left))
            and all(word[0] > value for word in view(right)))


def deep_order_cases():
    """Place an ancestor-order violation two edges below its lateral child."""
    return [(node(128, True, left=node(64, True, right=node(96, True, right=node(160, True)))),
             "deep-left-order"),
            (node(128, True, right=node(192, True, left=node(160, True, left=node(96, True)))),
             "deep-right-order")]


def node_paths(tree, path=()):
    """Enumerate present nodes with their child-field paths."""
    if tree is not None:
        yield path, tree
        for child in (2, 3, 4):
            yield from node_paths(tree[child], (*path, child))


def pruning_candidate(tree, child, below_root):
    """Add an empty leaf at a vacant child field at the requested depth class."""
    for path, subtree in node_paths(tree):
        if bool(path) == below_root and subtree[child] is None:
            candidate = copy.deepcopy(tree)
            target = candidate
            for step in path:
                target = target[step]
            target[child] = node(0)
            return candidate
    return None


def smoke_cases():
    """Exercise contract rejection, malformed input and protocol recovery."""
    initial = {"tree": node(1, True), "key": ["2"]}
    correct = node(1, True, right=node(2, True))
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": node(1, True)},
            {"id": "smoke-pre", "input": {"tree": None, "key": []}, "candidate": correct},
            {"id": "smoke-malformed", "input": initial, "candidate": node("invalid", True)},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=221):
    """Yield deterministic valid inputs and near misses at each input conjunct."""
    rng = random.Random(seed)
    fixtures = [(set(), (0,)), (set(), (255,)), (set(), (0, 255)),
                ({(1,)}, (1,)), ({(0,), (255,)}, (128,)),
                ({(1,), (1, 2), (1, 2, 3)}, (1, 2)),
                ({(1, 2), (1, 3), (2, 0)}, (1,)),
                ({(0, 0), (255, 255)}, (0, 255)),
                ({(64,), (96,), (160,)}, (128,)),
                ({(96,), (160,), (192,)}, (128,)),
                ({(128,)}, (128, 64))]
    inputs = [(shaped(words, rng.choice(["balanced", "left", "right"])), key, "fixture")
              for words, key in fixtures]
    for _ in range(52):
        words = {tuple(rng.choice([0, 1, 2, 3, 127, 254, 255])
                       for _ in range(rng.randrange(1, 5))) for _ in range(rng.randrange(9))}
        key = rng.choice(sorted(words)) if words and rng.randrange(3) == 0 else tuple(
            rng.choice([0, 1, 2, 3, 127, 254, 255]) for _ in range(rng.randrange(1, 5)))
        inputs.append((shaped(words, rng.choice(["balanced", "left", "right"])), key, "generated"))
    inputs.extend([(None, (), "empty-key"), (None, (-1,), "negative-key"),
                   (None, (256,), "oversized-key"), (node(-1, True), (1,), "negative-node"),
                   (node(256, True), (1,), "oversized-node"),
                   (node(1), (1,), "empty-root"),
                   (node(1, True, left=node(0)), (1,), "empty-left"),
                   (node(1, True, mid=node(0)), (1,), "empty-mid"),
                   (node(1, True, right=node(2)), (1,), "empty-right"),
                   (node(1, True, left=node(2, True)), (1,), "left-order"),
                   (node(1, True, right=node(0, True)), (1,), "right-order"),
                   (node(1, True, mid=node(256, True)), (1,), "deep-byte")])
    inputs.extend((tree, (128,), tag) for tree, tag in deep_order_cases())
    for child, side in ((2, "left"), (3, "mid"), (4, "right")):
        tree = pruning_candidate(node(128, True, mid=node(64, True)), child, True)
        inputs.append((tree, (128,), "deep-pruning-" + side))
    for index, (tree, key, origin) in enumerate(inputs):
        expected_pre = valid(tree) and not empty(tree) and bool(key) and all(0 <= k < 256 for k in key)
        expected = view(tree) | ({key} if key else set())
        correct = shaped(expected) or node(0)
        candidates = [(shaped(expected, style) or node(0), "correct-" + style)
                      for style in ("balanced", "left", "right")]
        candidates.append((node(0), "empty-output"))
        if key not in view(tree):
            candidates.append((tree or node(0), "unchanged"))
        if expected:
            lost = min(expected - {key}) if expected - {key} else min(expected)
            candidates.append((shaped(expected - {lost}) or node(0), "lost-key"))
            duplicated = copy.deepcopy(correct)
            side = "left" if index % 2 == 0 else "right"
            duplicated[2 if side == "left" else 4] = copy.deepcopy(correct)
            candidates.append((duplicated, "ordering-" + side + "-same-view"))
            for deep, tag in deep_order_cases():
                if view(deep) == expected:
                    candidates.append((deep, tag))
            children = (2, 3, 4) if expected == {(128,), (128, 64)} else (2 + index % 3,)
            for child in children:
                side = {2: "left", 3: "mid", 4: "right"}[child]
                for below_root, depth in ((False, "root"), (True, "deep")):
                    pruned = pruning_candidate(correct, child, below_root)
                    if pruned is not None:
                        candidates.append((pruned, "pruning-" + depth + "-" + side))
            if index < 3:
                outside = copy.deepcopy(correct)
                outside[2] = node(256, False, left=outside[2])
                candidates.append((outside, "output-byte"))
        extra = next((i,) for i in range(256) if (i,) not in expected)
        candidates.append((shaped(expected | {extra}), "extra-key"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = valid(candidate) and not empty(candidate) and view(candidate) == expected
            yield {"schema": 1, "problem": "ternarysearchtree_insert",
                   "id": f"i{index:03d}-c{number}", "input_index": index, "seed": seed,
                   "input": {"tree": tree, "key": [str(k) for k in key]},
                   "candidate": candidate, "correct": correct, "expected_pre": expected_pre,
                   "expected_post": accepted, "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Associate every stored character with its JSON field path."""
    if tree is not None:
        yield path + "[0]", int(tree[0]), "Byte"
        for index in (2, 3, 4):
            yield from tree_fields(tree[index], f"{path}[{index}]")


def machine_bounds(case, bounds):
    """List every character excluded by the compiler-observed byte range."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *tree_fields(case["candidate"], "candidate"),
              *((f"input.key[{i}]", int(k), "Byte") for i, k in enumerate(case["input"]["key"]))]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Encode a shape-preserving preorder traversal with explicit empty children."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], "TRUE" if tree[1] else "FALSE",
            *wire_tree(tree[2]), *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Frame keys and independent input/output trees for the native judge."""
    lines = []
    for case in cases:
        key = case["input"]["key"]
        lines.extend([case["id"], str(len(key)), *key, *wire_tree(case["input"]["tree"]),
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
