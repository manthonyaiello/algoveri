"""Generate finite segment trees and preserve endpoint and value bounds."""

import copy
import json
import random


TOTAL_PRECONDITION_ARMS = set()


DESCRIPTION = {
    "representation": "Lean Int maps to U64 for endpoints and every node field. "
                      "Nodes are [value, low, high, left, right], with null children. "
                      "Negative fields and fields above U64'Last are machine-bound exclusions. "
                      "Lean's nonnegative node-value and lower-endpoint clauses are exercised "
                      "by the negative-value and negative-low cases listed among those bounds.",
    "control": "The weakened control retains tree validity and endpoints, "
               "dropping zero initialization of the leaf view.",
}


def built(low, high, value=0):
    """Construct the midpoint shape with a constant nonnegative leaf value."""
    if high - low == 1:
        return [str(value), str(low), str(high), None, None]
    middle = (low + high) // 2
    return [str(value), str(low), str(high), built(low, middle, value),
            built(middle, high, value)]


def valid(tree):
    """Check the original structural invariant independently of Lean."""
    value, low, high = map(int, tree[:3])
    left, right = tree[3:]
    if low < 0 or low >= high or value < 0:
        return False
    if left is None and right is None:
        return high == low + 1
    if left is None or right is None:
        return False
    middle = (low + high) // 2
    return (int(left[1]) == low and int(left[2]) == middle
            and int(right[1]) == middle and int(right[2]) == high
            and valid(left) and valid(right)
            and value == max(int(left[0]), int(right[0])))


def leaves(tree):
    """Enumerate stored leaf values of a structurally valid tree."""
    if tree[3] is None:
        yield int(tree[0])
    else:
        yield from leaves(tree[3])
        yield from leaves(tree[4])


def single_nonzero(tree, index):
    """Set one leaf to one and recompute each ancestor's maximum."""
    candidate = copy.deepcopy(tree)
    if candidate[3] is None:
        candidate[0] = "1"
    else:
        child = 3 if index < int(candidate[3][2]) else 4
        candidate[child] = single_nonzero(candidate[child], index)
        candidate[0] = str(max(int(candidate[3][0]), int(candidate[4][0])))
    return candidate


def accepted(low, high, tree):
    """Check the postcondition using structure and the initialized leaf values."""
    return (valid(tree) and int(tree[1]) == low and int(tree[2]) == high
            and all(value == 0 for value in leaves(tree)))


def smoke_cases():
    """Exercise acceptance, both contract failures and decoding recovery."""
    source = {"l": "0", "r": "2"}
    correct = built(0, 2)
    return [{"id": "smoke-accept", "input": source, "candidate": correct},
            {"id": "smoke-post", "input": source, "candidate": built(0, 2, 1)},
            {"id": "smoke-pre", "input": {"l": "1", "r": "1"}, "candidate": correct},
            {"id": "smoke-malformed", "input": source,
             "candidate": ["invalid", "0", "2", None, None]},
            {"id": "smoke-after-malformed", "input": source, "candidate": correct},
            {"id": "smoke-ambient", "input": source, "candidate": correct}]


def candidates(low, high):
    """Target endpoints, initialization and every structural invariant clause."""
    correct = built(low, high)
    yield correct, "correct"
    yield built(low, high, 1), "initialization"
    yield single_nonzero(correct, (low + high) // 2), "single-nonzero-leaf"
    yield built(low + 1, high + 1), "endpoints"
    if high - low > 1:
        yield built(low + 1, high), "low-endpoint"
    yield built(low, high + 1), "high-endpoint"
    for field, value, tag in [(0, -1, "negative-value"), (0, 2**64, "large-value"),
                              (1, -1, "negative-low"), (1, high, "empty-interval"),
                              (2, low, "reversed-interval"), (0, 1, "maximum")]:
        candidate = copy.deepcopy(correct)
        candidate[field] = str(value)
        yield candidate, tag
    candidate = copy.deepcopy(correct)
    candidate[3] = built(low, low + 1)
    candidate[4] = None
    yield candidate, "one-child"
    if high - low > 1:
        yield ["0", str(low), str(high), None, None], "leaf-width"
        middle = (low + high) // 2
        replacements = [(3, built(low, middle + 1), "left-high"),
                        (4, built(middle - 1, high), "right-low"),
                        (4, built(middle, high + 1), "right-high")]
        if low > 0:
            replacements.append((3, built(low - 1, middle), "left-low"))
        elif middle - low > 1:
            replacements.append((3, built(low + 1, middle), "left-low"))
        for child, subtree, tag in replacements:
            candidate = copy.deepcopy(correct)
            candidate[child] = subtree
            yield candidate, tag
        if high - low >= 3:
            split = middle + 1
            yield ["0", str(low), str(high), built(low, split), built(split, high)], "wrong-midpoint"
            candidate = copy.deepcopy(correct)
            child = 3 if middle - low > 1 else 4
            candidate[child][0] = candidate[0] = "1"
            yield candidate, "child-invariant"
        candidate = copy.deepcopy(correct)
        candidate[4][0] = "1"
        yield candidate, "child-invariant-or-maximum"
        candidate = copy.deepcopy(correct)
        candidate[3], candidate[4] = candidate[4], candidate[3]
        yield candidate, "swapped-children"
    else:
        candidate = copy.deepcopy(correct)
        candidate[3] = built(low, high)
        candidate[4] = built(low, high)
        yield candidate, "invalid-partition"


def generate(seed=204, include_pre_misses=True):
    """Yield seeded valid inputs and optionally each input predicate's boundary misses."""
    maximum = 2**64 - 1
    fixtures = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 7),
                (maximum - 1, maximum), (maximum - 4, maximum),
                (maximum, maximum + 1), (maximum + 1, maximum + 3),
                (2**63 - 1, 2**63 + 2), (2**63, 2**63 + 4)]
    rng = random.Random(seed)
    sources = [(low, high, "fixture") for low, high in fixtures]
    for _ in range(12):
        low = rng.randrange(64)
        sources.append((low, low + rng.randrange(1, 6), "generated"))
    if include_pre_misses:
        sources.extend([(-1, 1, "pre-negative-low"), (0, 0, "pre-equal-endpoints"),
                        (2, 1, "pre-reversed-endpoints")])
    for index, (low, high, origin) in enumerate(sources):
        correct = built(low, high) if 0 <= low < high else built(0, 1)
        outputs = candidates(low, high) if 0 <= low < high else [(correct, "pre-miss")]
        unique = {}
        for candidate, tag in outputs:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "segmenttree_build", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"l": str(low), "r": str(high)},
                   "candidate": candidate, "correct": correct,
                   "expected_pre": 0 <= low < high,
                   "expected_post": accepted(low, high, candidate), "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Locate each scalar field in a recursively encoded candidate."""
    if tree is not None:
        for index in range(3):
            yield f"{path}[{index}]", int(tree[index])
        yield from tree_fields(tree[3], path + "[3]")
        yield from tree_fields(tree[4], path + "[4]")


def machine_bounds(case, bounds):
    """List scalar representation exclusions against compiler-observed U64 limits."""
    first, last = bounds["U64"]
    fields = [("input." + name, int(case["input"][name])) for name in ("l", "r")]
    fields.extend(tree_fields(case["candidate"], "candidate"))
    return [{"field": path, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for path, value in fields if not first <= value <= last]


def wire_tree(tree):
    """Frame a preorder traversal with explicit empty-child markers."""
    if tree is None:
        return ["E"]
    return ["N", *tree[:3], *wire_tree(tree[3]), *wire_tree(tree[4])]


def encode_spark(cases):
    """Serialize complete independent native-judge invocations."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["l"], case["input"]["r"],
                      *wire_tree(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
