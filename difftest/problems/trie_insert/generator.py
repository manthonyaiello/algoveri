"""Generate byte tries, insertion candidates, and contract boundary cases."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean keys are lists of Int; SPARK uses unbounded sequences of Byte "
                      "(Verus u8). Byte limits and the fixed 256-child array shape are "
                      "listed as representation bounds. Child_Count records the fixed array length. "
                      "Nodes encode [terminal, child-count, indexed-present-children]; omitted slots "
                      "are absent. Tries preserve every child, list extent and terminal flag.",
    "control": "The weakened control keeps the original input predicate and output "
               "nonemptiness and validity, dropping exact key-set equality.",
}


def node(end=False, size=256):
    """Construct a node with absent children and the requested terminal flag."""
    return [end, [None] * size]


def build(keys):
    """Construct the pruned trie representing a finite collection of byte keys."""
    root = None
    for key in keys:
        if root is None:
            root = node()
        current = root
        for byte in key:
            if current[1][byte] is None:
                current[1][byte] = node()
            current = current[1][byte]
        current[0] = True
    return root


def view(tree, prefix=()):
    """Enumerate stored keys, including paths through malformed child lists."""
    if tree is not None:
        if tree[0]:
            yield prefix
        for byte, child in enumerate(tree[1]):
            yield from view(child, (*prefix, byte))


def empty(tree):
    """Check absence of both a terminal flag and present children."""
    return tree is None or (not tree[0] and all(c is None for c in tree[1]))


def valid(tree):
    """Check the fixed child count and recursive pruning invariant."""
    return tree is None or (len(tree[1]) == 256 and all(
        c is None or (valid(c) and not empty(c)) for c in tree[1]))


def packed(tree):
    """Preserve the full child-list extent while omitting absent slots from JSON."""
    if tree is None or not isinstance(tree, list):
        return tree
    return [tree[0], str(len(tree[1])), [[str(i), packed(child)]
            for i, child in enumerate(tree[1]) if child is not None]]


def smoke_cases():
    """Exercise contract rejection, malformed data, and recovery in both judges."""
    initial = {"tree": build([()]), "key": ["255"]}
    correct = build([(), (255,)])
    cases = [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": build([()])},
            {"id": "smoke-pre", "input": {"tree": node(), "key": ["0"]},
             "candidate": build([(0,)])},
            {"id": "smoke-malformed", "input": initial, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]
    return [{**case, "input": {**case["input"], "tree": packed(case["input"]["tree"])},
             "candidate": packed(case["candidate"])} for case in cases]


def generate(seed=218):
    """Draw eighty inputs and candidates targeting each contract conjunct."""
    rng = random.Random(seed)
    fixtures = [(None, [], "empty-key"), (None, [0], "zero-byte"),
                (None, [255], "last-byte"), (build([()]), [], "existing-empty"),
                (build([(0,)]), [0], "existing-key"),
                (build([(0, 255)]), [0], "prefix-key"),
                (build([(0,)]), [0, 255], "extend-key"),
                (build([(), (0,), (255,)]), [1], "siblings"),
                (node(), [0], "empty-root"),
                ([True, [node()] + [None] * 255], [0], "useless-child"),
                ([True, [[True, [node()] + [None] * 255]] + [None] * 255],
                 [0], "deep-useless-child"),
                (node(True, 255), [], "short-children"),
                (node(True, 257), [], "long-children"),
                (None, [-1], "negative-byte"), (None, [256], "above-byte"),
                (None, [2**64], "wide-byte")]
    inputs = list(fixtures)
    for _ in range(64):
        keys = {tuple(rng.choice([0, 1, 127, 255]) for _ in range(rng.randrange(4)))
                for _ in range(rng.randrange(5))}
        key = list(rng.choice(sorted(keys))) if keys and rng.randrange(3) == 0 else [
            rng.choice([0, 1, 127, 255]) for _ in range(rng.randrange(4))]
        inputs.append((build(keys), key, "generated"))
    for index, (tree, key, origin) in enumerate(inputs):
        expected_pre = valid(tree) and (tree is None or not empty(tree)) and all(
            0 <= byte < 256 for byte in key)
        target = set(view(tree)) | {tuple(key)}
        representable = all(all(0 <= b < 256 for b in k) for k in target)
        correct = build(sorted(target)) if representable else build([()])
        extra = next((b,) for b in range(256) if (b,) not in target)
        candidates = [(correct, "correct"), (build(sorted(target - {tuple(key)}))
                      if representable else node(), "missing-inserted"),
                      (build(sorted(target | {extra})) if representable else node(True), "extra-key"),
                      (node(), "empty-output")]
        old = next((k for k in sorted(set(view(tree))) if k != tuple(key)), None)
        if representable and old is not None:
            candidates.append((build(sorted(target - {old})), "lost-existing"))
        useless = copy.deepcopy(correct)
        free = next(i for i, c in enumerate(useless[1]) if c is None)
        useless[1][free] = node()
        candidates.append((useless, "useless-output-child"))
        short = copy.deepcopy(correct)
        short[1] = short[1][:255]
        candidates.append((short, "short-output-children"))
        unique = {}
        for candidate, tag in candidates:
            candidate = node() if candidate is None else candidate
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = (candidate is not None and valid(candidate) and not empty(candidate)
                        and set(view(candidate)) == target)
            yield {"schema": 1, "problem": "trie_insert", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": packed(tree), "key": [str(b) for b in key]},
                   "candidate": packed(candidate), "correct": packed(correct), "expected_pre": expected_pre,
                   "expected_post": accepted, "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Locate every fixed child-array extent in the serialized trie."""
    if tree is not None:
        yield path + "[1]", int(tree[1]), "Child_Count"
        for index, (_, child) in enumerate(tree[2]):
            yield from tree_fields(child, f"{path}[2][{index}][1]")


def machine_bounds(case, bounds):
    """List scalar and fixed-array representation exclusions independently of contracts."""
    fields = [(f"input.key[{i}]", int(b), "Byte") for i, b in enumerate(case["input"]["key"])]
    fields += [*tree_fields(case["input"]["tree"], "input.tree"),
               *tree_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame a trie using its terminal bit and ascending present-child indices."""
    if tree is None:
        return ["E"]
    children = tree[2]
    lines = ["N", str(tree[0]).upper(), str(len(children))]
    for byte, child in children:
        lines.extend([str(byte), *wire_tree(child)])
    return lines


def encode_spark(cases):
    """Serialize one independently framed input and candidate per invocation."""
    lines = []
    for case in cases:
        lines.extend([case["id"], str(len(case["input"]["key"])), *case["input"]["key"],
                      *wire_tree(case["input"]["tree"]), *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
