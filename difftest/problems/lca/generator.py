"""Generate finite labelled trees and candidate lowest common ancestors."""

import json
import random


DESCRIPTION = {
    "representation": "Lean Nat labels, p, q and optional results map to Verus U64. "
                      "Values above U64'Last are listed as machine-bound exclusions. "
                      "Trees preserve shape as null or [value, left, right]; results are null or a decimal string.",
    "control": "The weakened control keeps input membership, distinctness, result presence "
               "and common ancestry, dropping depth optimality.",
}


def node(value, left=None, right=None):
    """Construct a JSON tree node with a decimal-string label."""
    return [str(value), left, right]


def members(tree):
    """Enumerate labels in preorder, preserving duplicates."""
    if tree is not None:
        yield int(tree[0])
        yield from members(tree[1])
        yield from members(tree[2])


def paths(tree, path=()):
    """Associate each stored label with its root-to-node path."""
    if tree is None:
        return {}
    return {int(tree[0]): (*path, int(tree[0])),
            **paths(tree[1], (*path, int(tree[0]))),
            **paths(tree[2], (*path, int(tree[0])))}


def correct_output(tree, p, q):
    """Select the last label in the common prefix of the two root paths."""
    locations = paths(tree)
    common = [a for a, b in zip(locations[p], locations[q]) if a == b]
    return str(common[-1])


def random_tree(labels, rng):
    """Choose an arbitrary binary shape for distinct labels in their supplied order."""
    if not labels:
        return None
    split = rng.randrange(len(labels))
    return node(labels[0], random_tree(labels[1:split + 1], rng),
                random_tree(labels[split + 1:], rng))


def smoke_cases():
    """Exercise accepted, rejected, malformed and recovered contract evaluations."""
    valid = {"tree": node(9, node(3, node(8), node(1)), node(2)), "p": "8", "q": "1"}
    return [{"id": "smoke-accept", "input": valid, "candidate": "3"},
            {"id": "smoke-post", "input": valid, "candidate": "9"},
            {"id": "smoke-pre", "input": {**valid, "p": "7"}, "candidate": "3"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "3"},
            {"id": "smoke-ambient", "input": valid, "candidate": "3"}]


def generate(seed=224, include_pre_misses=True):
    """Yield eighty valid inputs and seven near misses covering the precondition clauses."""
    high = 2**64 - 1
    branch = node(9, node(3, node(8), node(1)), node(2))
    chain_left = node(6, node(5, node(4, node(3, node(2, node(1))))))
    chain_right = node(1, None, node(2, None, node(3, None, node(4))))
    fixtures = [(node(0), 0, 0), (node(high), high, high),
                (branch, 8, 1), (branch, 1, 8), (branch, 8, 2), (branch, 9, 1),
                (branch, 3, 8), (branch, 8, 8), (chain_left, 1, 2),
                (chain_right, 3, 4), (chain_left, 6, 1), (chain_right, 4, 4),
                (node(high, node(0), node(high - 1)), 0, high - 1),
                (node(high + 1, node(0), node(1)), 0, 1),
                (node(0, node(high + 1)), high + 1, high + 1),
                (node(0, None, node(high + 2)), 0, high + 2)]
    inputs = [(tree, p, q, "fixture") for tree, p, q in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        labels = rng.sample(range(128), rng.randrange(1, 13))
        tree = random_tree(labels, rng)
        p, q = rng.choice(labels), rng.choice(labels)
        inputs.append((tree, p, q, "generated"))
    if include_pre_misses:
        inputs.extend([(branch, 7, 1, "missing-p"), (branch, 8, 7, "missing-q"),
                       (None, 0, 0, "empty-input"),
                       (node(1, node(1), node(2)), 1, 2, "duplicate-root-left"),
                       (node(1, node(2), node(1)), 1, 2, "duplicate-root-right"),
                       (node(1, node(2), node(2)), 1, 2, "intersecting-subtrees"),
                       (node(0, node(1, node(1)), node(2)), 1, 2, "duplicate-descendant")])
    for index, (tree, p, q, origin) in enumerate(inputs):
        labels = list(members(tree))
        valid = p in labels and q in labels and len(labels) == len(set(labels))
        correct = correct_output(tree, p, q) if valid else None
        absent = next(x for x in range(len(labels) + 1) if x not in labels)
        candidates = [(correct, "correct"), (None, "absent-result"),
                      (str(p), "p-as-result"), (str(q), "q-as-result"),
                      (str(absent), "absent-label"), (str(high + 1), "wide-result")]
        if tree is not None:
            candidates.append((tree[0], "root-as-result"))
        if valid:
            locations = paths(tree)
            ancestors_p = locations[p]
            ancestors_q = locations[q]
            common = set(ancestors_p) & set(ancestors_q)
            candidates.extend((str(x), "higher-common-ancestor")
                              for x in ancestors_p if x in common and str(x) != correct)
            candidates.extend((str(x), "only-p-ancestor") for x in ancestors_p if x not in common)
            candidates.extend((str(x), "only-q-ancestor") for x in ancestors_q if x not in common)
            neither = next((x for x in labels if x not in ancestors_p and x not in ancestors_q), None)
            if neither is not None:
                candidates.append((str(neither), "neither-ancestor"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "lca", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": tree, "p": str(p), "q": str(q)},
                   "candidate": candidate, "correct": correct,
                   "expected_pre": valid, "expected_post": valid and candidate == correct,
                   "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Associate node labels with precise field paths."""
    if tree is not None:
        yield path + "[0]", int(tree[0])
        yield from tree_fields(tree[1], path + "[1]")
        yield from tree_fields(tree[2], path + "[2]")


def machine_bounds(case, bounds):
    """List all U64 representation exclusions in inputs and candidate outputs."""
    fields = [("input.p", int(case["input"]["p"])), ("input.q", int(case["input"]["q"])),
              *tree_fields(case["input"]["tree"], "input.tree")]
    if case["candidate"] is not None:
        fields.append(("candidate", int(case["candidate"])))
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64", "first": str(first), "last": str(last)}
            for field, value in fields if not first <= value <= last]


def wire_tree(tree):
    """Encode a tree as preorder node and empty markers."""
    if tree is None:
        return ["E"]
    return ["N", tree[0], *wire_tree(tree[1]), *wire_tree(tree[2])]


def encode_spark(cases):
    """Frame each tree, query and optional candidate for the native judge."""
    lines = []
    for case in cases:
        candidate = case["candidate"]
        lines.extend([case["id"], case["input"]["p"], case["input"]["q"],
                      *wire_tree(case["input"]["tree"]), "E" if candidate is None else "N"])
        if candidate is not None:
            lines.append(candidate)
    return "\n".join(lines) + ("\n" if lines else "")
