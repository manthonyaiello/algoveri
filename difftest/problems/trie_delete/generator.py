"""Generate sparse owned tries and preserve the original Lean match grouping."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Keys use Lean Int and SPARK Byte (0 through 255). "
                      "Sparse trees retain terminal markers and child-list lengths. "
                      "SPARK child arrays have exactly 256 slots.",
    "control": "The weakened control retains the original input predicate and exact "
               "view difference, dropping output well-formedness and pruning.",
}


def node(end=False, children=(), count=256):
    """Construct one sparse node with its concrete child-list length."""
    return [end, str(count), [[str(i), child] for i, child in children]]


def build(words):
    """Construct the unique pruned byte trie for a finite collection of keys."""
    words = set(map(tuple, words))
    if not words:
        return None
    heads = sorted({word[0] for word in words if word})
    return node(() in words, [(i, build([w[1:] for w in words if w and w[0] == i]))
                             for i in heads])


def view(tree):
    """Compute stored keys independently by traversing sparse child slots."""
    if tree is None:
        return set()
    return ({()} if tree[0] else set()) | {
        (int(i), *suffix) for i, child in tree[2] for suffix in view(child)}


def valid(tree):
    """Check concrete list lengths and eager pruning at every present node."""
    return tree is None or (int(tree[1]) == 256 and
                           (tree[0] or any(c is not None for _, c in tree[2])) and
                           all(valid(c) for _, c in tree[2]))


def lean_post(tree, key, candidate):
    """Evaluate the original branch-sensitive postcondition as an independent oracle."""
    return valid(candidate) if candidate is not None else not (view(tree) - {tuple(key)})


def smoke_cases():
    """Exercise acceptance, pruning rejection, input rejection and parser recovery."""
    initial = {"tree": build([(), (0,)]), "key": ["0"]}
    correct = build([()])
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": node()},
            {"id": "smoke-pre", "input": {"tree": node(), "key": []}, "candidate": correct},
            {"id": "smoke-malformed", "input": initial, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=220):
    """Yield eighty inputs covering each input conjunct and both output branches."""
    rng = random.Random(seed)
    fixtures = [(None, [], "empty"), (build([()]), [], "delete-empty-key"),
                (build([(0,)]), [0], "prune-root"),
                (build([(), (0,), (0, 255)]), [0], "prefix-key"),
                (build([(255, 0), (255, 1)]), [255, 0], "shared-prefix"),
                (build([(0,), (255,)]), [1], "absent-key"),
                (node(), [], "empty-root"),
                (node(True, [(0, node())]), [0], "empty-child"),
                (node(True, count=255), [], "short-children"),
                (node(True, count=257), [], "long-children"),
                (node(True, [(0, node(True, count=255))]), [], "nested-short-children"),
                (build([()]), [-1], "negative-key"),
                (build([()]), [256], "large-key"),
                (build([()]), [0, -1], "negative-suffix"),
                (build([()]), [0, 256], "large-suffix"),
                (build([(255, 255, 255, 255)]), [255] * 4, "deep-pruning")]
    inputs = list(fixtures)
    for _ in range(64):
        words = {tuple(rng.choice([0, 1, 2, 254, 255]) for _ in range(rng.randrange(4)))
                 for _ in range(rng.randrange(1, 5))}
        key = list(rng.choice(sorted(words))) if rng.randrange(2) else [rng.randrange(256)]
        inputs.append((build(words), key, "generated"))
    for index, (tree, key, origin) in enumerate(inputs):
        expected_pre = valid(tree) and all(0 <= k < 256 for k in key)
        remaining = view(tree) - {tuple(key)}
        correct = build(remaining)
        extra = next((i,) for i in range(256) if (i,) not in remaining)
        candidates = [(correct, "exact-deletion"), (tree, "unchanged"),
                      (None, "none-result"), (node(), "empty-root"),
                      (build(remaining | {extra}), "extra-key"),
                      (build([()]), "terminal-root"),
                      (build(remaining - {next(iter(sorted(remaining)))}) if remaining else None,
                       "lost-key"),
                      (node(True, count=255), "short-output-children")]
        unpruned = copy.deepcopy(correct) if correct is not None else node()
        free = next(i for i in range(256) if str(i) not in {p[0] for p in unpruned[2]})
        unpruned[2].append([str(free), node()])
        candidates.append((unpruned, "empty-output-child"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = lean_post(tree, key, candidate)
            yield {"schema": 1, "problem": "trie_delete", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"tree": tree, "key": list(map(str, key))},
                   "candidate": candidate, "correct": correct, "expected_pre": expected_pre,
                   "expected_post": accepted, "tags": [origin, *tags]}


def tree_fields(tree, path):
    """Locate concrete child-list lengths and slot indices for representation checks."""
    if tree is not None:
        yield path + "[1]", int(tree[1]), "Child_Count"
        for index, (slot, child) in enumerate(tree[2]):
            yield f"{path}[2][{index}][0]", int(slot), "Byte"
            yield from tree_fields(child, f"{path}[2][{index}][1]")


def machine_bounds(case, bounds):
    """Separate byte and fixed-array representation exclusions from contract differences."""
    fields = [(f"input.key[{i}]", int(k), "Byte") for i, k in enumerate(case["input"]["key"])]
    fields += list(tree_fields(case["input"]["tree"], "input.tree"))
    fields += list(tree_fields(case["candidate"], "candidate"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_tree(tree):
    """Frame sparse trees for independent owned allocation by the native judge."""
    if tree is None:
        return ["E"]
    return ["N", str(tree[0]).upper(), tree[1], str(len(tree[2])),
            *[line for slot, child in tree[2] for line in [slot, *wire_tree(child)]]]


def encode_spark(cases):
    """Serialize keys and sparse trees without sharing candidate ownership."""
    lines = []
    for case in cases:
        key = case["input"]["key"]
        lines += [case["id"], str(len(key)), *key, *wire_tree(case["input"]["tree"]),
                  *wire_tree(case["candidate"])]
    return "\n".join(lines) + ("\n" if lines else "")
