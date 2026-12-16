"""Generate directed graphs and candidate reachability decisions."""

import random


DESCRIPTION = {
    "representation": "Lean Nat vertices and endpoints map to Usize (unsigned 64-bit); "
                      "adjacency lengths map to Count. Storage indices are one-based. "
                      "The path adapter enumerates simple paths, including singletons, "
                      "and supplies the first connecting path to the original ghost contracts.",
    "control": "The weakened control retains the input predicate and positive-result "
               "path witness, dropping Lemma_Reachable's completeness obligation.",
}


def connecting_path(adj, start, target):
    """Enumerate simple paths in adjacency order, retaining singleton reachability."""
    pending = [[start]]
    while pending:
        path = pending.pop()
        if path[-1] == target:
            return path
        if 0 <= path[-1] < len(adj):
            pending.extend(path + [v] for v in adj[path[-1]] if v not in path)
    return []


def valid_input(adj, start, target):
    """Check the three original input conjuncts independently of either judge."""
    return (all(0 <= v < len(adj) for row in adj for v in row)
            and 0 <= start < len(adj) and 0 <= target < len(adj))


def smoke_cases():
    """Exercise both contract rejections, malformed input and recovery."""
    valid = {"adj": [["1"], []], "start": "0", "target": "1"}
    return [{"id": "smoke-accept", "input": valid, "candidate": True},
            {"id": "smoke-post", "input": valid, "candidate": False},
            {"id": "smoke-pre", "input": {**valid, "start": "2"}, "candidate": True},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": True},
            {"id": "smoke-ambient", "input": valid, "candidate": True}]


def scalar_cases(seed=227):
    """Yield small cyclic graphs, boundary exclusions and each input near miss."""
    high = 2**64 - 1
    fixtures = [([[]], 0, 0, "singleton"), ([[0]], 0, 0, "self-loop"),
                ([[1], []], 0, 1, "edge"), ([[1], []], 1, 0, "reverse"),
                ([[1], [0]], 0, 1, "cycle"), ([[1, 1], [2], []], 0, 2, "duplicates"),
                ([[1], [2], [0], []], 0, 3, "disconnected"),
                ([[1], [2], [3], []], 0, 3, "long-path"),
                ([], 0, 0, "empty-pre"), ([[1], []], 2, 1, "start-pre"),
                ([[1], []], 0, 2, "target-pre"), ([[2], []], 0, 1, "edge-pre"),
                ([[high]], 0, 0, "usize-last"), ([[high + 1]], 0, 0, "edge-bounds"),
                ([[]], high + 1, 0, "start-bounds"), ([[]], 0, high + 1, "target-bounds")]
    rng = random.Random(seed)
    inputs = list(fixtures)
    for index in range(112):
        size = rng.randrange(1, 6)
        adj = [[v for v in range(size) if rng.random() < 0.32] for _ in range(size)]
        start, target = rng.randrange(size), rng.randrange(size)
        tag = "generated"
        if index % 8 == 0:
            adj[rng.randrange(size)].append(size)
            tag = "edge-pre"
        elif index % 8 == 1:
            start, tag = size, "start-pre"
        elif index % 8 == 2:
            target, tag = size, "target-pre"
        inputs.append((adj, start, target, tag))
    for index, (adj, start, target, tag) in enumerate(inputs):
        accepted = valid_input(adj, start, target)
        correct = bool(connecting_path(adj, start, target)) if accepted else False
        for candidate in (False, True):
            yield {"schema": 1, "problem": "dfs", "id": f"i{index:03d}-c{int(candidate)}",
                   "input_index": index, "seed": seed,
                   "input": {"adj": [[str(v) for v in row] for row in adj],
                             "start": str(start), "target": str(target)},
                   "candidate": candidate, "correct": correct, "expected_pre": accepted,
                   "tags": [tag, "correct" if candidate == correct else "wrong"]}


def scalar_bounds(case, bounds):
    """List every scalar exclusion using compiler-observed machine limits."""
    data = case["input"]
    fields = [("input.start", int(data["start"]), "Usize"),
              ("input.target", int(data["target"]), "Usize"),
              ("input.adj.length", len(data["adj"]), "Count")]
    for u, row in enumerate(data["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Count"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "Usize") for i, v in enumerate(row))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame graph storage and a derived connecting path for the ghost contracts."""
    lines = []
    for case in cases:
        data = case["input"]
        adj = [[int(v) for v in row] for row in data["adj"]]
        start, target = int(data["start"]), int(data["target"])
        path = connecting_path(adj, start, target) if valid_input(adj, start, target) else []
        candidate = case["candidate"]
        lines.extend([case["id"], str(candidate), str(start), str(target), str(len(adj))])
        for row in adj:
            lines.extend([str(len(row)), *map(str, row)])
        lines.extend([str(len(path)), *map(str, path)])
    return "\n".join(lines) + ("\n" if lines else "")


from difftest.harness.path_certificates import (
    certificate_cases, path_bounds, path_checks, replace_path,
)

EXTRA_SOURCES = ("difftest/harness/path_certificates.py",)
"""Shared supplied-path generation and encoding inputs."""

DESCRIPTION["representation"] = "Scalar cases: " + DESCRIPTION["representation"] + (
    " Supplied-certificate cases independently vary the original path conjuncts. "
    "They compare the supplied path rather than the original existential result.")
DESCRIPTION["control"] += (
    " Each supplied-certificate control drops only its named conjunct; every named "
    "target must be detected separately.")


def generate(seed=227):
    """Retain scalar cases and append isolated supplied-certificate failures."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    adj = [[0, 1], [1, 2], [2]]
    data = {"adj": [[str(v) for v in row] for row in adj], "start": "0", "target": "2"}
    probes = []
    for path, target in [([0, 1, 2], None), ([1, 2], 'start'), ([0, 1], 'end'), ([0, 2], 'steps')]:
        probes.append({"input": data, "candidate": True, "path": path,
                       "target": target, "checks": path_checks(adj, path, 0, 2)})
    yield from certificate_cases("dfs", seed, first, probes)


def machine_bounds(case, bounds):
    """Check scalar fields and every supplied certificate vertex."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "Usize")


def encode_spark(cases):
    """Preserve scalar framing and substitute explicitly supplied path certificates."""
    lines = []
    for case in cases:
        data = case["input"]
        adj = [[int(v) for v in row] for row in data["adj"]]
        start, target = int(data["start"]), int(data["target"])
        path = connecting_path(adj, start, target) if valid_input(adj, start, target) else []
        lines.append(replace_path(scalar_wire([case]), path, case))
    return "".join(lines)

CERTIFICATE_THEOREMS = ("DiffTest.supplied_equiv",)
"""Equivalence roots for supplied-path comparisons."""

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 128
"""First input index included in certificate and boundary smokes."""
