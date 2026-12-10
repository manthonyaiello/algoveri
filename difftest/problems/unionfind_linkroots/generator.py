"""Generate small ranked forests and candidate root links."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat parents, ranks and root indices map to Verus usize "
                      "and SPARK Usize. Vector positions are shifted by one. "
                      "The independently stored Lean length equals both vector lengths on valid inputs.",
    "control": "The weakened variant keeps input validity, output validity, length and "
               "the root frame, dropping equality of the two output representatives.",
}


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
    """Follow strictly increasing ranks in a valid forest."""
    while int(uf["parent"][index]) != index:
        index = int(uf["parent"][index])
    return index


def post(uf, i, j, result):
    """Check each output conjunct with an independent finite oracle."""
    return (valid(result) and result["len"] == uf["len"]
            and representative(result, i) == representative(result, j)
            and all(k in (i, j) or int(p) != k or int(result["parent"][k]) == k
                    for k, p in enumerate(uf["parent"])))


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


def generate(seed=203, include_pre_misses=False):
    """Yield eighty valid inputs and optional conjunct-specific input near misses."""
    rng = random.Random(seed)
    inputs = [(forest([0], [0]), 0, 0, "singleton"),
              (forest([0, 1], [0, 0]), 0, 1, "distinct-roots"),
              (forest([0, 1, 2], [0, 0, 0]), 0, 1, "frame-root"),
              (forest([0, 0, 1, 3], [2, 1, 0, 0]), 0, 3, "rank-chain")]
    for _ in range(76):
        size = rng.randrange(2, 9)
        parent = [rng.choice([k, size - 1]) for k in range(size)]
        uf = forest(parent, list(range(size)))
        roots = [k for k in range(size) if parent[k] == k]
        i, j = rng.choice(roots), rng.choice(roots)
        inputs.append((uf, i, j, "generated"))
    if include_pre_misses:
        inputs.extend(pre_misses())
    for index, (uf, i, j, origin) in enumerate(inputs):
        accepted = pre(uf, i, j)
        good = linked(uf, i, j) if accepted else forest([0], [0])
        candidates = [(good, "link-forward"), (uf, "unchanged")]
        if accepted:
            candidates.append((linked(uf, j, i), "link-reverse"))
            wrong_rank = copy.deepcopy(good)
            wrong_rank["rank"][0] = uf["len"]
            candidates.append((wrong_rank, "output-validity"))
            candidates.append((forest([0], [0]) if int(uf["len"]) != 1
                               else forest([0, 0], [1, 0]), "output-length"))
            outside = copy.deepcopy(good)
            outside["rank"][0] = str(2**64)
            candidates.append((outside, "machine-bound-rank"))
            other = next((k for k, p in enumerate(uf["parent"])
                          if k not in (i, j) and int(p) == k), None)
            if other is not None:
                moved = copy.deepcopy(good)
                root = representative(good, i)
                moved["parent"][other] = str(root)
                moved["rank"] = ["0"] * int(uf["len"])
                moved["rank"][root] = "1"
                candidates.append((moved, "frame-root-moved"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            expected = accepted and post(uf, i, j, candidate)
            yield {"schema": 1, "problem": "unionfind_linkroots", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"uf": uf, "i": str(i), "j": str(j)},
                   "candidate": candidate, "correct": good, "expected_post": expected,
                   "tags": [origin, *tags, "correct" if expected else "wrong"]}


def machine_bounds(case, bounds):
    """List every scalar outside the native unsigned machine range."""
    fields = [("input.i", case["input"]["i"]), ("input.j", case["input"]["j"])]
    for path, uf in [("input.uf", case["input"]["uf"]), ("candidate", case["candidate"])]:
        fields.append((path + ".len", uf["len"]))
        for field in ("parent", "rank"):
            fields.extend((f"{path}.{field}[{k}]", value) for k, value in enumerate(uf[field]))
    low, high = bounds["Usize"]
    return [{"field": path, "value": str(value), "type": "Usize",
             "first": str(low), "last": str(high)}
            for path, value in fields if not low <= int(value) <= high]


def encode_spark(cases):
    """Frame both vectors separately for the native candidate-transfer judge."""
    lines = []
    for case in cases:
        data = case["input"]
        lines.extend([case["id"], data["i"], data["j"]])
        for uf in (data["uf"], case["candidate"]):
            lines.append(uf["len"])
            for field in ("parent", "rank"):
                lines.extend([str(len(uf[field])), *uf[field]])
    return "\n".join(lines) + ("\n" if lines else "")
