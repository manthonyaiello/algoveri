"""Generate immutable byte tries, invalid structures, and Boolean candidates."""

import copy
import random


DESCRIPTION = {
    "representation": "Lean List Int keys map to SPARKlib byte sequences; key elements "
                      "outside 0..255 are machine bounds. Each present Lean node has an "
                      "explicit child list; SPARK's fixed array represents exactly 256 slots. "
                      "Node shape, terminal flags and empty children are preserved.",
    "control": "The weakened control preserves Opt_Well_Formed and drops the membership "
               "postcondition, accepting either Boolean candidate.",
}


def node(terminal=False):
    """Construct a node with the full byte alphabet and no children."""
    return [terminal, [None] * 256]


def trie(keys):
    """Build a pruned trie containing exactly the supplied byte strings."""
    if not keys:
        return None
    root = node()
    for key in keys:
        current = root
        for byte in key:
            if current[1][byte] is None:
                current[1][byte] = node()
            current = current[1][byte]
        current[0] = True
    return root


def well_formed(tree):
    """Check list lengths and pruning independently of both contract judges."""
    return tree is None or (len(tree[1]) == 256
                           and (tree[0] or any(x is not None for x in tree[1]))
                           and all(well_formed(child) for child in tree[1]))


def contains(tree, key):
    """Follow byte positions to compute the unique search result."""
    for byte in key:
        if tree is None or not 0 <= byte < len(tree[1]):
            return False
        tree = tree[1][byte]
    return tree is not None and tree[0]


def smoke_cases():
    """Exercise membership, precondition rejection, malformed output, and recovery."""
    valid = {"tree": trie([[0], [255], []]), "key": ["255"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": True},
            {"id": "smoke-post", "input": valid, "candidate": False},
            {"id": "smoke-pre", "input": {"tree": node(), "key": []}, "candidate": False},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": True},
            {"id": "smoke-ambient", "input": valid, "candidate": True}]


def generate(seed=219):
    """Yield both Boolean candidates for 128 deterministic valid and near-miss inputs."""
    rng = random.Random(seed)
    fixtures = [([], []), ([], [0]), ([[]], []), ([[]], [0]),
                ([[0]], [0]), ([[255]], [255]), ([[0]], []), ([[255]], [0]),
                ([[0, 255], [0], [255, 0], []], [0, 255]),
                ([[0, 255]], [0]), ([[0, 255]], [0, 255, 0]),
                ([[1, 2, 3, 4]], [1, 2, 3, 4]),
                ([[0], [255]], [-1]), ([[0]], [256]),
                ([[0]], [-(2**63) - 1]), ([[255]], [2**64])]
    inputs = [(trie(keys), key, "fixture") for keys, key in fixtures]
    for _ in range(80):
        alphabet = [0, 1, 2, 127, 128, 254, 255]
        keys = [rng.choices(alphabet, k=rng.randrange(5)) for _ in range(rng.randrange(1, 6))]
        key = rng.choice(keys)[:] if rng.randrange(2) else rng.choices(alphabet, k=rng.randrange(5))
        inputs.append((trie(keys), key, "generated"))
    invalid = [(node(), [], "empty-root")]
    for byte in [0, 1, 127, 255]:
        root = trie([[]])
        root[1][byte] = node()
        invalid.append((root, [byte], "empty-child"))
        root = trie([[byte, 255]])
        root[1][byte][1][0] = node()
        invalid.append((root, [byte, 255], "empty-descendant"))
    for count in [0, 255, 257]:
        invalid.append(([True, [None] * count], [], "root-slot-count"))
        root = trie([[255]])
        root[1][255] = [True, [None] * count]
        invalid.append((root, [255], "child-slot-count"))
    for byte in [-1, 256, -2**63, 2**64]:
        invalid.append((trie([[0], []]), [byte], "key-byte-range"))
    while len(invalid) < 32:
        root, key, tag = copy.deepcopy(rng.choice(invalid))
        invalid.append((root, key + [0], tag))
    inputs.extend(invalid)
    for index, (root, key, tag) in enumerate(inputs):
        valid = well_formed(root) and all(0 <= byte < 256 for byte in key)
        correct = contains(root, key)
        for number, candidate in enumerate([correct, not correct]):
            yield {"schema": 1, "problem": "trie_search", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": root, "key": [str(byte) for byte in key]},
                   "candidate": candidate, "correct": correct, "expected_pre": valid,
                   "tags": [tag, "correct" if candidate == correct else "wrong"]}


def tree_bounds(tree, path, bounds):
    """List child-count representation exclusions at every present node."""
    if tree is not None:
        count = len(tree[1])
        if count != bounds["Child_Count"][0]:
            yield {"field": path + "[1].length", "value": str(count), "type": "Child_Count",
                   "first": str(bounds["Child_Count"][0]), "last": str(bounds["Child_Count"][1])}
        for index, child in enumerate(tree[1]):
            yield from tree_bounds(child, f"{path}[1][{index}]", bounds)


def machine_bounds(case, bounds):
    """Separate byte and fixed-array representation bounds from predicate comparisons."""
    exclusions = list(tree_bounds(case["input"]["tree"], "input.tree", bounds))
    low, high = bounds["Byte"]
    for index, value in enumerate(case["input"]["key"]):
        if not low <= int(value) <= high:
            exclusions.append({"field": f"input.key[{index}]", "value": value, "type": "Byte",
                               "first": str(low), "last": str(high)})
    return exclusions


def wire_tree(tree):
    """Encode occupied child positions while retaining all 256 implicit empty slots."""
    if tree is None:
        return ["E"]
    children = [(i, child) for i, child in enumerate(tree[1]) if child is not None]
    lines = ["N", str(tree[0]), str(len(children))]
    for index, child in children:
        lines.extend([str(index), *wire_tree(child)])
    return lines


def encode_spark(cases):
    """Frame a key, owned input trie, and Boolean output for each native invocation."""
    lines = []
    for case in cases:
        key = case["input"]["key"]
        lines.extend([case["id"], str(len(key)), *key, *wire_tree(case["input"]["tree"]),
                      str(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
