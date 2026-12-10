"""Generate finite rank-ordered forests and candidate lookup results."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat parents, ranks, query and root map to Usize (Unsigned_64). "
                      "Vector lengths map to the nonnegative base range of Index. "
                      "Values above the compiler-observed limits are listed separately.",
    "control": "The weakened contract retains input validity, output validity, length and "
               "ranks, dropping representative and set stability.",
}


def valid(uf):
    """Check every original forest invariant on finite lists."""
    parent, rank = uf["parent"], uf["rank"]
    n = len(parent)
    return len(rank) == n and all(
        p < n and rank[j] < n and (p == j or rank[j] < rank[p])
        for j, p in enumerate(parent))


def representative(uf, i):
    """Follow exactly the original guarded increasing-rank model."""
    parent, rank = uf["parent"], uf["rank"]
    while i < len(parent) and (rank[i] if i < len(rank) else 0) < len(parent):
        p = parent[i]
        ri = rank[i] if i < len(rank) else 0
        rp = rank[p] if p < len(rank) else 0
        if p == i or p >= len(parent) or ri >= rp:
            break
        i = p
    return i


def accepts(uf, i, output):
    """Independently compute the conjunction used as the Lean output oracle."""
    return (valid(output) and output["root"] == representative(uf, i)
            and all(representative(output, j) == representative(uf, j)
                    for j in range(len(uf["parent"])))
            and len(output["parent"]) == len(uf["parent"])
            and output["rank"] == uf["rank"])


def encoded(value):
    """Preserve arbitrary natural values as decimal strings in the wire records."""
    if isinstance(value, dict):
        return {key: encoded(item) for key, item in value.items()}
    if isinstance(value, list):
        return [str(item) for item in value]
    return str(value)


def smoke_cases():
    """Exercise contract rejection, malformed values and recovery."""
    initial = encoded({"parent": [1, 1], "rank": [0, 1], "i": 0})
    correct = encoded({"parent": [1, 1], "rank": [0, 1], "root": 1})
    wrong = {**correct, "root": "0"}
    malformed = {**correct, "root": "invalid"}
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": wrong},
            {"id": "smoke-pre", "input": {**initial, "i": "2"}, "candidate": correct},
            {"id": "smoke-malformed", "input": initial, "candidate": malformed},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=202, include_pre_misses=True):
    """Yield deterministic valid forests and optional misses at every input clause."""
    rng = random.Random(seed)
    inputs = [([0], [0], 0), ([1, 1], [0, 1], 0),
              ([1, 2, 3, 3], [0, 1, 2, 3], 0),
              ([0, 1, 2], [0, 0, 0], 1),
              ([2, 2, 2, 4, 4], [0, 1, 2, 0, 1], 0),
              ([2, 2, 2], [0, 0, 2], 0)]
    for _ in range(58):
        n = rng.randrange(1, 9)
        parent = [rng.randrange(j, n) for j in range(n)]
        inputs.append((parent, list(range(n)), rng.randrange(n)))
    population = [({"parent": p, "rank": r, "i": i}, "valid-input") for p, r, i in inputs]
    if include_pre_misses:
        population.extend([
            ({"parent": [], "rank": [], "i": 0}, "empty-query"),
            ({"parent": [0], "rank": [], "i": 0}, "rank-length"),
            ({"parent": [0], "rank": [0, 0], "i": 0}, "extra-rank-length"),
            ({"parent": [1], "rank": [0], "i": 0}, "parent-bound"),
            ({"parent": [0], "rank": [1], "i": 0}, "rank-bound"),
            ({"parent": [1, 1], "rank": [0, 0], "i": 0}, "rank-monotonicity"),
            ({"parent": [0], "rank": [0], "i": 1}, "query-bound"),
            ({"parent": [2**64], "rank": [0], "i": 0}, "parent-machine-bound"),
            ({"parent": [0], "rank": [2**64], "i": 0}, "rank-machine-bound"),
            ({"parent": [0], "rank": [0], "i": 2**64}, "query-machine-bound"),
        ])
    for index, (uf, origin) in enumerate(population):
        n, i = len(uf["parent"]), uf["i"]
        expected_pre = valid(uf) and i < n
        root = representative(uf, i)
        correct = {"parent": uf["parent"][:], "rank": uf["rank"][:], "root": root}
        candidates = [(correct, "unchanged-correct")]
        if expected_pre:
            compressed = {**correct, "parent": [representative(uf, j) for j in range(n)]}
            candidates.append((compressed, "compressed-correct"))
            partial = copy.deepcopy(correct)
            partial["parent"][i] = root
            candidates.append((partial, "single-compression-correct"))
            candidates.append(({**correct, "root": (root + 1) % (n + 1)}, "wrong-root"))
            candidates.append(({**correct, "root": 2**64}, "root-machine-bound"))
            bad_parent = copy.deepcopy(correct)
            bad_parent["parent"][i] = n
            candidates.append((bad_parent, "invalid-parent"))
            bad_rank = copy.deepcopy(correct)
            bad_rank["rank"][i] = n
            candidates.append((bad_rank, "invalid-rank"))
            bad_rank = copy.deepcopy(correct)
            bad_rank["rank"][i] = 2**64
            candidates.append((bad_rank, "rank-machine-bound"))
            candidates.append(({**correct, "parent": list(range(n)), "rank": [0] * n},
                               "changed-sets-and-ranks"))
            for j in range(n):
                for rank in range(n):
                    changed_rank = copy.deepcopy(compressed)
                    changed_rank["rank"][j] = rank
                    if rank != uf["rank"][j] and valid(changed_rank):
                        candidates.append((changed_rank, "changed-rank"))
                        break
                else:
                    continue
                break
            if n > 1:
                bad_edge = copy.deepcopy(correct)
                top = max(range(n), key=lambda j: uf["rank"][j])
                bad_edge["parent"][top] = (top + 1) % n
                candidates.append((bad_edge, "invalid-rank-monotonicity"))
            candidates.append(({**correct, "rank": uf["rank"][:-1]}, "output-rank-length"))
            candidates.append(({**correct, "parent": uf["parent"] + [n]}, "output-parent-length"))
            candidates.append(({"parent": [], "rank": [], "root": root}, "empty-output"))
            candidates.append(({"parent": uf["parent"] + [n], "rank": uf["rank"] + [0],
                                "root": root}, "changed-length"))
            detached = {**correct, "parent": list(range(n))}
            candidates.append((detached, "changed-sets"))
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate, sort_keys=True)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = accepts(uf, i, candidate)
            yield {"schema": 1, "problem": "unionfind_find", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": encoded(uf),
                   "candidate": encoded(candidate), "correct": encoded(correct),
                   "expected_pre": expected_pre, "expected_post": accepted,
                   "tags": [origin, *tags, ("correct" if accepted else "wrong")
                            if expected_pre else "pre-rejected"]}


def machine_bounds(case, bounds):
    """List each scalar and vector length outside its compiler-observed range."""
    fields = [("input.i", int(case["input"]["i"]), "Usize"),
              ("candidate.root", int(case["candidate"]["root"]), "Usize")]
    for label, value in (("input", case["input"]), ("candidate", case["candidate"])):
        for key in ("parent", "rank"):
            fields.append((f"{label}.{key}.length", len(value[key]), "Length"))
            fields.extend((f"{label}.{key}[{j}]", int(item), "Usize")
                          for j, item in enumerate(value[key]))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame the query, input vectors, candidate root and candidate vectors."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["input"]["i"]])
        for key in ("parent", "rank"):
            values = case["input"][key]
            lines.extend([str(len(values)), *values])
        lines.append(case["candidate"]["root"])
        for key in ("parent", "rank"):
            values = case["candidate"][key]
            lines.extend([str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")
