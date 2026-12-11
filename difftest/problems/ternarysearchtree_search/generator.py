"""Generate byte-key ternary trees and Boolean membership candidates."""

import copy
import random


DESCRIPTION = {
    "representation": "Trees are null or [value, terminal, left, middle, right]. "
                      "Lean Int node values and key elements map to SPARK Byte (u8). "
                      "The Lean precondition itself requires the byte range.",
    "control": "The weakened control keeps Optional_Well_Formed(T) and accepts "
               "any Boolean result when the key is absent, retaining positive membership.",
}


def insert(tree, key):
    """Insert a nonempty byte tuple, preserving strict sibling order and pruning."""
    if tree is None:
        tree = [str(key[0]), False, None, None, None]
    value = int(tree[0])
    if key[0] < value:
        tree[2] = insert(tree[2], key)
    elif key[0] > value:
        tree[4] = insert(tree[4], key)
    elif len(key) == 1:
        tree[1] = True
    else:
        tree[3] = insert(tree[3], key[1:])
    return tree


def view(tree):
    """Enumerate keys by union and prefix image, independently of branch search."""
    if tree is None:
        return set()
    value, terminal, left, middle, right = tree
    return (view(left) | view(right) | {(int(value), *key) for key in view(middle)}
            | ({(int(value),)} if terminal else set()))


def valid(tree):
    """Check byte values, pruning and ordering of represented child-key heads."""
    if tree is None:
        return True
    value, terminal, left, middle, right = tree
    empty = not terminal and all(child is None for child in (left, middle, right))
    return (0 <= int(value) < 256 and not empty
            and all(valid(child) for child in (left, middle, right))
            and all(key and key[0] < int(value) for key in view(left))
            and all(key and key[0] > int(value) for key in view(right)))


def failed_node_conjuncts(tree, path="root"):
    """Enumerate failed byte, pruning and ordering clauses at every node."""
    if tree is None:
        return
    value, terminal, left, middle, right = tree
    checks = (("byte-range", 0 <= int(value) < 256),
              ("pruning", terminal or any(child is not None for child in (left, middle, right))),
              ("left-order", all(key and key[0] < int(value) for key in view(left))),
              ("right-order", all(key and key[0] > int(value) for key in view(right))))
    for label, accepted in checks:
        if not accepted:
            yield path + "." + label
    for label, child in (("left", left), ("middle", middle), ("right", right)):
        yield from failed_node_conjuncts(child, path + "." + label)


def nested_near_misses():
    """Yield nested ordering failures with exactly one failed node clause each."""
    fixtures = [
        (["128", True, None, None,
          ["192", True, ["193", True, None, None, None], None, None]],
         [193], "right-subtree-left-order", "root.right.left-order"),
        (["128", True, None,
          ["160", True, ["144", True, None, None,
            ["161", True, None, None, None]], None, None], None],
         [161], "deep-middle-ancestor-order", "root.middle.left-order"),
    ]
    for tree, key, tag, expected in fixtures:
        failures = list(failed_node_conjuncts(tree))
        if failures != [expected] or not all(0 <= value < 256 for value in key):
            raise ValueError("nested near miss must isolate one precondition clause: " + tag)
        yield tree, key, tag


def pre_near_misses():
    """Isolate range, recursive validity, pruning and both sibling-order failures."""
    leaf = ["128", True, None, None, None]
    for value in (-1, 256):
        yield [str(value), True, None, None, None], [128], "root-byte-range"
        yield leaf, [value], "key-byte-range"
    yield ["128", False, None, None, None], [128], "root-pruning"
    for field, label in ((2, "left"), (3, "middle"), (4, "right")):
        for value in (-1, 256):
            tree = copy.deepcopy(leaf)
            tree[field] = [str(value), True, None, None, None]
            yield tree, [128], label + "-recursive-range"
        tree = copy.deepcopy(leaf)
        tree[field] = ["128", False, None, None, None]
        yield tree, [128], label + "-pruning"
    for field, value, label in ((2, 129, "left-order"), (4, 127, "right-order"),
                                (2, 128, "left-equality"), (4, 128, "right-equality")):
        tree = copy.deepcopy(leaf)
        tree[field] = [str(value), True, None, None, None]
        yield tree, [value], label
    tree = copy.deepcopy(leaf)
    tree[2] = ["127", True, None, None, ["129", True, None, None, None]]
    yield tree, [129], "descendant-head-order"
    yield from nested_near_misses()


def generate(seed=222, include_pre_near_misses=True):
    """Yield deterministic Boolean pairs, with optional precondition boundary cases."""
    fixtures = [([], []), ([], [0]), ([[0]], [0]), ([[255]], [255]),
                ([[0]], []), ([[128]], [127]), ([[128]], [129]),
                ([[128]], [128, 0]), ([[128, 0]], [128]),
                ([[128], [128, 0]], [128, 0]),
                ([[128, 0], [128, 255]], [128, 255]),
                ([[128], [0], [255]], [0]), ([[128], [0], [255]], [255]),
                ([[128], [0], [255]], [127]),
                ([[1, 2, 3, 4, 5, 6]], [1, 2, 3, 4, 5, 6]),
                ([[1, 2, 3]], [1, 2, 3, 4])]
    rng = random.Random(seed)
    population = []
    for words, key in fixtures:
        tree = None
        for word in words:
            tree = insert(tree, word)
        population.append((tree, key, "fixture"))
    for index in range(112):
        alphabet = [0, 1, 2, 127, 128, 254, 255]
        words = {tuple(rng.choices(alphabet, k=rng.randrange(1, 5)))
                 for _ in range(rng.randrange(1, 9))}
        order = sorted(words)
        rng.shuffle(order)
        tree = None
        for word in order:
            tree = insert(tree, word)
        key = list(rng.choice(sorted(words))) if index % 2 == 0 else rng.choices(
            alphabet, k=rng.randrange(5))
        population.append((tree, key, "generated"))
    if include_pre_near_misses:
        population.extend(pre_near_misses())
    for index, (tree, key, tag) in enumerate(population):
        correct = tuple(key) in view(tree)
        for number, candidate in enumerate((correct, not correct)):
            yield {"schema": 1, "problem": "ternarysearchtree_search", "seed": seed,
                   "id": f"i{index:03d}-c{number}", "input_index": index,
                   "input": {"tree": tree, "key": list(map(str, key))},
                   "expected_pre": valid(tree) and all(0 <= value < 256 for value in key),
                   "candidate": candidate, "correct": correct, "expected_post": number == 0,
                   "tags": [tag, "correct" if number == 0 else "flipped-membership"]}


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed data and recovery."""
    good = {"tree": ["128", True, None, None, None], "key": ["128"]}
    bad = {"tree": ["128", True, ["129", True, None, None, None], None, None],
           "key": ["128"]}
    return [{"id": "smoke-accept", "input": good, "candidate": True},
            {"id": "smoke-post", "input": good, "candidate": False},
            {"id": "smoke-pre", "input": bad, "candidate": True},
            {"id": "smoke-malformed", "input": good, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": good, "candidate": True},
            {"id": "smoke-ambient", "input": good, "candidate": True}]


def tree_fields(tree, path):
    """Associate each stored integer with its JSON field path."""
    if tree is not None:
        yield path + "[0]", int(tree[0])
        for field in (2, 3, 4):
            yield from tree_fields(tree[field], path + f"[{field}]")


def machine_bounds(case, bounds):
    """List node and key values outside the compiler-observed byte range."""
    first, last = bounds["Byte"]
    fields = [*tree_fields(case["input"]["tree"], "input.tree"),
              *((f"input.key[{i}]", int(value))
                for i, value in enumerate(case["input"]["key"]))]
    return [{"field": path, "value": str(value), "type": "Byte",
             "first": str(first), "last": str(last)}
            for path, value in fields if not first <= value <= last]


def wire_tree(tree):
    """Frame all three child positions in preorder without collapsing shapes."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], str(tree[1]), *wire_tree(tree[2]),
            *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Encode independent native inputs and supplied Boolean candidates."""
    lines = []
    for case in cases:
        key = case["input"]["key"]
        lines.extend([case["id"], *wire_tree(case["input"]["tree"]),
                      str(len(key)), *key, str(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
