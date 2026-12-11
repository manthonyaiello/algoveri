"""Generate small ranked forests and candidate root links."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat parents, ranks and root indices map to Verus usize "
                      "and SPARK Usize. Vector positions are shifted by one. "
                      "Vector lengths map to Index'Last. Modeled difference: Lean stores len "
                      "independently; SPARK stores only the two vectors. The adapter passes "
                      "those vectors directly, omitting len on inputs and candidates, so "
                      "length-only mutations can produce predicate disagreements.",
    "control": "The weakened variant keeps input validity, output validity, length and "
               "the root frame, dropping equality of the two output representatives.",
}


TOTAL_PRECONDITION_ARMS = frozenset()


def forest(parent, rank, length=None):
    """Serialize both vectors and the independent length as decimal strings."""
    return {"parent": list(map(str, parent)), "rank": list(map(str, rank)),
            "len": str(len(parent) if length is None else length)}


def valid(uf):
    """Check bounds and strictly increasing ranks on every nonroot edge."""
    parent, rank, size = list(map(int, uf["parent"])), list(map(int, uf["rank"])), int(uf["len"])
    return (len(parent) == len(rank) == size and
            all(0 <= p < size and 0 <= rank[k] < size and
                (p == k or rank[k] < rank[p]) for k, p in enumerate(parent)))


def pre(uf, i, j):
    """Check the generator's independent input oracle."""
    size = int(uf["len"])
    return (valid(uf) and 0 <= i < size and 0 <= j < size
            and int(uf["parent"][i]) == i and int(uf["parent"][j]) == j)


def representative(uf, index):
    """Follow the original guarded model, including its default list values."""
    parent, rank, size = list(map(int, uf["parent"])), list(map(int, uf["rank"])), int(uf["len"])
    while index < size:
        current_rank = rank[index] if index < len(rank) else 0
        if current_rank >= size:
            break
        p = parent[index] if index < len(parent) else 0
        parent_rank = rank[p] if p < len(rank) else 0
        if p == index or p >= size or current_rank >= parent_rank:
            break
        index = p
    return index


def post_clauses(uf, i, j, result):
    """Evaluate validity, length, merged representatives and frame independently."""
    old, new = uf["parent"], result["parent"]
    frame = all(k in (i, j) or int(old[k] if k < len(old) else 0) != k
                or int(new[k] if k < len(new) else 0) == k
                for k in range(int(uf["len"])))
    return (valid(result), result["len"] == uf["len"],
            representative(result, i) == representative(result, j), frame)


def ranked(parent):
    """Assign ranks from root distances in a finite acyclic parent vector."""
    depths = []
    for index in range(len(parent)):
        depth = 0
        while parent[index] != index:
            depth += 1
            index = parent[index]
        depths.append(depth)
    return forest(parent, [max(depths) - depth for depth in depths])


def linked(uf, i, j):
    """Construct one valid link, allowing equal roots without changing the forest."""
    result = copy.deepcopy(uf)
    if i != j:
        if int(result["rank"][i]) > int(result["rank"][j]):
            i, j = j, i
        result["parent"][i] = str(j)
        if result["rank"][i] == result["rank"][j]:
            result["rank"][j] = str(int(result["rank"][j]) + 1)
    return result


def smoke_cases():
    """Exercise valid links, both contract rejections, decoding and recovery."""
    uf = forest([0, 1, 2], [0, 0, 0])
    data = {"uf": uf, "i": "0", "j": "1"}
    good = linked(uf, 0, 1)
    return [{"id": "smoke-accept", "input": data, "candidate": good},
            {"id": "smoke-post", "input": data, "candidate": uf},
            {"id": "smoke-pre", "input": {**data, "i": "3"}, "candidate": good},
            {"id": "smoke-malformed", "input": data,
             "candidate": forest(["invalid"], [0])},
            {"id": "smoke-after-malformed", "input": data, "candidate": good},
            {"id": "smoke-ambient", "input": data, "candidate": good}]


def pre_misses():
    """Construct near misses for lengths, index invariants, bounds and root equalities."""
    uf = forest([0, 0, 2, 2], [1, 0, 1, 0])
    for field, value, tag in [("parent", ["0", "0", "2"], "parent-length"),
                              ("rank", ["1", "0", "1"], "rank-length"),
                              ("parent", ["0", "4", "2", "2"], "parent-bound"),
                              ("rank", ["1", "4", "1", "0"], "rank-bound"),
                              ("rank", ["0", "0", "1", "0"], "rank-edge")]:
        yield {**uf, field: value}, 0, 2, tag
    yield uf, 4, 2, "i-bound"
    yield uf, 0, 4, "j-bound"
    yield uf, 1, 2, "i-root"
    yield uf, 0, 3, "j-root"
    yield {**uf, "len": "3"}, 0, 2, "input-len-only-short"
    yield {**uf, "len": "5"}, 0, 2, "input-len-only-long"
    yield forest([], []), 0, 0, "empty-root-bounds"
    for value in (2**64 - 1, 2**64):
        yield uf, value, 2, "i-machine-edge"
        yield uf, 0, value, "j-machine-edge"
        for field in ("parent", "rank"):
            changed = copy.deepcopy(uf)
            changed[field][1] = str(value)
            yield changed, 0, 2, field + "-machine-edge"


def generate(seed=203, include_pre_misses=True):
    """Yield eighty valid inputs and optional conjunct-specific input near misses."""
    rng = random.Random(seed)
    inputs = [(forest([0], [0]), 0, 0, "singleton"),
              (forest([0, 1], [0, 0]), 0, 1, "distinct-roots"),
              (forest([0, 1, 2], [0, 0, 0]), 0, 1, "frame-root"),
              (forest([0, 0, 1, 3], [2, 1, 0, 0]), 0, 3, "rank-chain"),
              (forest([1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 0]), 4, 5, "deep-chain"),
              (forest([1, 2, 2, 4, 5, 5, 6], [0, 1, 2, 0, 1, 2, 0]),
               2, 5, "two-chains-and-frame")]
    for _ in range(74):
        size = rng.randrange(2, 9)
        parent = [rng.randrange(k, size) for k in range(size)]
        uf = forest(parent, list(range(size)))
        roots = [k for k in range(size) if parent[k] == k]
        i, j = rng.choice(roots), rng.choice(roots)
        inputs.append((uf, i, j, "generated"))
    valid_input_count = len(inputs)
    if include_pre_misses:
        inputs.extend(pre_misses())
    for index, (uf, i, j, origin) in enumerate(inputs):
        accepted = pre(uf, i, j)
        assert accepted == (index < valid_input_count)
        good = linked(uf, i, j) if accepted else forest([0], [0])
        candidates = [(good, "link-forward")] if accepted else [(good, "pre-near-miss")]
        if accepted:
            size = int(uf["len"])
            candidates.extend([(linked(uf, j, i), "link-reverse"),
                               (ranked(list(map(int, good["parent"]))), "reranked-correct")])
            if i != j:
                assert post_clauses(uf, i, j, uf) == (True, True, False, True)
                candidates.append((uf, "representatives-only"))
            wrong_rank = copy.deepcopy(good)
            wrong_rank["rank"][0] = uf["len"]
            candidates.append((wrong_rank, "output-validity"))
            bad_parent = copy.deepcopy(good)
            bad_parent["parent"][0] = uf["len"]
            candidates.append((bad_parent, "output-parent-bound"))
            candidates.append(({**good, "rank": good["rank"][:-1]}, "output-rank-length"))
            candidates.append(({**good, "parent": [*good["parent"], str(size)]}, "output-parent-length"))
            longer = forest([*map(int, good["parent"]), size], [*map(int, good["rank"]), 0])
            assert post_clauses(uf, i, j, longer) == (True, False, True, True)
            candidates.append((longer, "output-length"))
            candidates.append(({**good, "len": str(size + 1)}, "candidate-len-only"))
            outside = copy.deepcopy(good)
            outside["rank"][0] = str(2**64)
            candidates.append((outside, "machine-bound-rank"))
            other = next((k for k, p in enumerate(uf["parent"])
                          if k not in (i, j) and int(p) == k), None)
            if other is not None:
                moved = copy.deepcopy(good)
                root = representative(good, i)
                moved["parent"][other] = str(root)
                moved = ranked(list(map(int, moved["parent"])))
                assert post_clauses(uf, i, j, moved) == (True, True, True, False)
                candidates.append((moved, "frame-root-moved"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            expected = accepted and all(post_clauses(uf, i, j, candidate))
            yield {"schema": 1, "problem": "unionfind_linkroots", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"uf": uf, "i": str(i), "j": str(j)},
                   "candidate": candidate, "correct": good,
                   "expected_pre": accepted, "expected_post": expected,
                   "tags": [origin, *tags, ("correct" if expected else "wrong")
                            if accepted else "pre-rejected"]}


def machine_bounds(case, bounds):
    """List native vector lengths and scalars outside their compiler-observed bounds."""
    fields = [("input.i", int(case["input"]["i"]), "Usize"),
              ("input.j", int(case["input"]["j"]), "Usize")]
    for path, uf in [("input.uf", case["input"]["uf"]), ("candidate", case["candidate"])]:
        for field in ("parent", "rank"):
            fields.append((f"{path}.{field}.length", len(uf[field]), "Length"))
            fields.extend((f"{path}.{field}[{k}]", int(value), "Usize")
                          for k, value in enumerate(uf[field]))
    return [{"field": path, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for path, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame both vectors separately for the native candidate-transfer judge."""
    lines = []
    for case in cases:
        data = case["input"]
        lines.extend([case["id"], data["i"], data["j"]])
        for uf in (data["uf"], case["candidate"]):
            for field in ("parent", "rank"):
                lines.extend([str(len(uf[field])), *uf[field]])
    return "\n".join(lines) + ("\n" if lines else "")
