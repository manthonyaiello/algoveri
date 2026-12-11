"""Generate shape-preserving ternary tree deletion candidates and contract near misses."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int maps to Byte (Unsigned_8) for every stored character and key element. "
                      "Trees are null or [value, is_end, left, mid, right]; key lists retain order. "
                      "Values outside 0 through 255 are listed as machine bounds.",
    "control": "The weakened control retains the original precondition and exact key-set "
               "difference, dropping the output Optional_Well_Formed predicate.",
}


def node(value, end=True, left=None, mid=None, right=None):
    """Construct a node with explicit children and a terminal marker."""
    return [str(value), end, left, mid, right]


def view(tree):
    """Enumerate complete keys by structural union and prefixing, independent of search."""
    if tree is None:
        return set()
    value, end, left, mid, right = tree
    return (view(left) | view(right) | {(int(value), *s) for s in view(mid)}
            | ({(int(value),)} if end else set()))


def empty(tree):
    """Recognize a present node without terminals or children."""
    return tree is not None and not tree[1] and all(c is None for c in tree[2:])


def valid(tree):
    """Check recursive byte bounds, pruning, and ordering of represented keys."""
    if tree is None:
        return True
    value, _, left, mid, right = tree
    value = int(value)
    return (0 <= value < 256 and all(valid(c) and not empty(c) for c in (left, mid, right))
            and all(s and s[0] < value for s in view(left))
            and all(s and s[0] > value for s in view(right)))


def shaped(keys, style="balanced"):
    """Build a pruned ternary search tree with one of three sibling shapes."""
    if not keys:
        return None
    heads = sorted({k[0] for k in keys})
    middle = {"left": len(heads) - 1, "right": 0}.get(style, len(heads) // 2)
    value = heads[middle]
    return node(value, (value,) in keys,
                shaped({k for k in keys if k[0] < value}, style),
                shaped({k[1:] for k in keys if k[0] == value and len(k) > 1}, style),
                shaped({k for k in keys if k[0] > value}, style))


def smoke_cases():
    """Exercise Pre and Post rejection, malformed input, recovery, and ambient isolation."""
    initial = {"tree": node(1, True, mid=node(2)), "key": ["1"]}
    correct = node(1, False, mid=node(2))
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": None},
            {"id": "smoke-pre", "input": {"tree": node(1, False), "key": ["1"]},
             "candidate": None},
            {"id": "smoke-malformed", "input": initial, "candidate": node("invalid")},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=223):
    """Yield deletion inputs covering recursive ordering, pruning, and key-byte bounds."""
    fixtures = [([], []), ([], [0]), ([(0,)], [0]), ([(255,)], [255]),
                ([(0,), (255,)], [0]), ([(0,), (255,)], [255]),
                ([(1,), (1, 2), (1, 2, 3)], [1]),
                ([(1,), (1, 2), (1, 2, 3)], [1, 2]),
                ([(1,), (1, 2), (1, 2, 3)], [1, 2, 3]),
                ([(1, 2)], [1, 3]), ([(1, 2)], []),
                ([(0, 0), (0, 255), (255, 0)], [0, 0]),
                ([(1,), (2,), (3,)], [2]), ([(1,), (2,), (3,)], [4]),
                ([(4, 3, 2, 1)], [4, 3, 2, 1]),
                ([(1,), (2,), (3,), (4,), (5,)], [])]
    inputs = [(shaped(set(keys), ["balanced", "left", "right"][i % 3]), tuple(key), "fixture")
              for i, (keys, key) in enumerate(fixtures)]
    rng = random.Random(seed)
    for _ in range(48):
        keys = {tuple(rng.choice([0, 1, 2, 3, 254, 255]) for _ in range(rng.randrange(1, 5)))
                for _ in range(rng.randrange(1, 7))}
        key = rng.choice(sorted(keys) + [(), (0,), (255,), (2, 3)])
        inputs.append((shaped(keys, rng.choice(["balanced", "left", "right"])), key, "generated"))
    inputs.extend([
        (node(1, False), (1,), "empty-root"),
        (node(2, left=node(1, False)), (2,), "empty-left"),
        (node(2, mid=node(1, False)), (2,), "empty-mid"),
        (node(2, right=node(3, False)), (2,), "empty-right"),
        (node(2, left=node(3)), (2,), "left-order"),
        (node(2, right=node(1)), (2,), "right-order"),
        (node(2, left=node(2)), (2,), "left-equal"),
        (node(2, right=node(2)), (2,), "right-equal"),
        (node(2, mid=node(2, right=node(1))), (2,), "nested-order"),
        (node(-1), (1,), "node-below-byte"),
        (node(256), (1,), "node-above-byte"),
        (node(2, mid=node(-1)), (2,), "nested-byte"),
        (node(2), (-1,), "key-below-byte"),
        (node(2), (256,), "key-above-byte"),
        (node(2), (2, -1), "suffix-below-byte"),
        (node(2), (2, 256), "suffix-above-byte"),
        (node(10, left=node(5, right=node(11))), (10,), "left-descendant-order"),
        (node(10, right=node(15, left=node(9))), (10,), "right-descendant-order"),
        (node(10, left=node(5, right=node(11, False, mid=node(2)))),
         (10,), "left-descendant-prefix-order"),
        (node(10, right=node(15, left=node(9, False, mid=node(20)))),
         (10,), "right-descendant-prefix-order"),
    ])
    for index, (tree, key, origin) in enumerate(inputs):
        expected_pre = valid(tree) and not empty(tree) and all(0 <= k < 256 for k in key)
        expected = view(tree) - {key}
        correct = shaped(expected)
        candidates = [(shaped(expected, style), "correct-" + style)
                      for style in ("balanced", "left", "right")]
        candidates.extend([(copy.deepcopy(tree), "unchanged"), (None, "empty-output")])
        extra = next((v,) for v in range(256) if (v,) not in expected)
        candidates.append((shaped(expected | {extra}), "extra-key"))
        if expected:
            candidates.append((shaped(expected - {min(expected)}), "lost-other-key"))
            unpruned = copy.deepcopy(correct)
            leaf = unpruned
            while leaf[2] is not None:
                leaf = leaf[2]
            leaf[2] = node(0, False)
            candidates.append((unpruned, "unpruned-child"))
            duplicate = node(int(correct[0]), False, left=copy.deepcopy(correct))
            candidates.append((duplicate, "unordered-same-view"))
            swapped = copy.deepcopy(correct)
            swapped[2], swapped[4] = swapped[4], swapped[2]
            if swapped != correct:
                candidates.append((swapped, "swapped-branches"))
        else:
            candidates.append((node(0, False), "unpruned-root"))
        candidates.extend([(node(-1), "candidate-below-byte"),
                           (node(256), "candidate-above-byte")])
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = valid(candidate) and not empty(candidate) and view(candidate) == expected
            yield {"schema": 1, "problem": "ternarysearchtree_delete",
                   "id": f"i{index:03d}-c{number}", "input_index": index, "seed": seed,
                   "input": {"tree": tree, "key": [str(k) for k in key]},
                   "candidate": candidate, "correct": correct, "expected_pre": expected_pre,
                   "expected_post": accepted, "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Associate every stored character with its JSON field path."""
    if tree is not None:
        yield path + "[0]", int(tree[0])
        for index in (2, 3, 4):
            yield from tree_fields(tree[index], path + f"[{index}]")


def machine_bounds(case, bounds):
    """List every input, key, or candidate character outside the compiler's byte range."""
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *((f"input.key[{i}]", int(v)) for i, v in enumerate(case["input"]["key"])),
              *tree_fields(case["candidate"], "candidate")]
    low, high = bounds["Byte"]
    return [{"field": path, "value": str(value), "type": "Byte", "first": str(low), "last": str(high)}
            for path, value in fields if not low <= value <= high]


def wire_tree(tree):
    """Encode a preorder node stream with explicit empty children and terminal markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], str(tree[1]), *wire_tree(tree[2]), *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Frame a case's key, owned input tree, and independent candidate tree."""
    lines = []
    for case in cases:
        key = case["input"]["key"]
        lines.extend([case["id"], str(len(key)), *key,
                      *wire_tree(case["input"]["tree"]), *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
