"""Generate small directed graphs and optional ordering candidates."""

import itertools
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat vertices map to Usize (unsigned 64-bit); vector lengths "
                      "map to Count. Adjacency and order storage is one-based. A finite "
                      "simple-cycle search supplies Witness_Cycle and a counterexample "
                      "to Lemma_No_Cycle, including self-loops. Lean decides cycles by "
                      "finite closed vertex subsets, proved equivalent to original paths.",
    "control": "The weakened control keeps Sort's input and ordering contracts, "
               "dropping Witness_Cycle and Lemma_No_Cycle's cycle obligations.",
}


def valid_input(adj):
    """Check adjacency well-formedness independently of either judge."""
    return all(0 <= v < len(adj) for row in adj for v in row)


def cycle_path(adj):
    """Find a closed simple path, retaining length-two self-loop certificates."""
    for start in range(len(adj)):
        pending = [[start]]
        while pending:
            path = pending.pop()
            for v in adj[path[-1]]:
                if v == start:
                    return path + [start]
                if 0 <= v < len(adj) and v not in path:
                    pending.append(path + [v])
    return []


def ordered(adj, order):
    """Check size, coverage, distinctness and absence of backward edges."""
    return (len(order) == len(adj) and set(order) == set(range(len(adj)))
            and len(set(order)) == len(order)
            and all(order[j] not in adj[order[i]]
                    for i in range(len(order)) for j in range(i)))


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed input and recovery."""
    valid = {"adj": [["1"], []]}
    good = ["0", "1"]
    return [{"id": "smoke-accept", "input": valid, "candidate": good},
            {"id": "smoke-post", "input": valid, "candidate": None},
            {"id": "smoke-pre", "input": {"adj": [["2"], []]}, "candidate": good},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": good},
            {"id": "smoke-ambient", "input": valid, "candidate": good}]


def scalar_cases(seed=230):
    """Yield eighty graph inputs with multiple orders and targeted near misses."""
    high = 2**64 - 1
    inputs = [([], "empty"), ([[]], "singleton"), ([[0]], "self-loop"),
              ([[1], []], "edge"), ([[], []], "independent"),
              ([[1], [0]], "two-cycle"), ([[1], [2], [0]], "three-cycle"),
              ([[1, 1], [2], []], "duplicate-edges"),
              ([[1], [], [3], [2]], "disconnected-cycle"),
              ([[1], [2], [3], [4], []], "chain"),
              ([[1, 2], [3], [3], []], "diamond"),
              ([[0], [], []], "disconnected-self-loop"),
              ([[1]], "edge-pre"), ([[high]], "usize-last"),
              ([[high + 1]], "edge-bounds"), ([[], [2]], "edge-pre")]
    rng = random.Random(seed)
    for index in range(64):
        size = rng.randrange(1, 6)
        adj = [[v for v in range(size) if rng.random() < 0.25] for _ in range(size)]
        tag = "generated"
        if index % 8 == 0:
            adj[rng.randrange(size)].append(size)
            tag = "edge-pre"
        elif index % 8 == 1:
            adj = [[v for v in row if v > u] for u, row in enumerate(adj)]
            tag = "generated-dag"
        inputs.append((adj, tag))
    for index, (adj, tag) in enumerate(inputs):
        valid = valid_input(adj)
        cyclic = bool(cycle_path(adj)) if valid else False
        orders = [list(p) for p in itertools.permutations(range(len(adj)))
                  if valid and not cyclic and ordered(adj, p)]
        correct = None if cyclic or not valid else orders[0]
        candidates = [(None, "none-cycle-clause"), ([], "size"),
                      (list(range(len(adj))), "identity"),
                      (list(reversed(range(len(adj)))), "backward-edges"),
                      (list(range(max(0, len(adj) - 1))), "missing-vertex"),
                      (list(range(len(adj))) + [0], "extra-vertex"),
                      ([0] * len(adj), "duplicates-coverage"),
                      (list(range(max(0, len(adj) - 1))) + [len(adj)], "coverage"),
                      ([high], "usize-last-output"), ([high + 1], "output-bounds")]
        candidates.extend((p, "correct-order") for p in orders[:3])
        unique = {}
        for candidate, label in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(label)
        for number, (candidate, labels) in enumerate(unique.values()):
            accepted = cyclic if candidate is None else not cyclic and ordered(adj, candidate)
            yield {"schema": 1, "problem": "topological_sort", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"adj": [[str(v) for v in row] for row in adj]},
                   "candidate": None if candidate is None else list(map(str, candidate)),
                   "correct": None if correct is None else list(map(str, correct)),
                   "expected_pre": valid, "expected_post": accepted,
                   "tags": [tag, *labels, "correct" if accepted else "wrong"]}


def scalar_bounds(case, bounds):
    """List scalar and length exclusions against compiler-observed bounds."""
    adj = case["input"]["adj"]
    fields = [("input.adj.length", len(adj), "Count")]
    for u, row in enumerate(adj):
        fields.append((f"input.adj[{u}].length", len(row), "Count"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "Usize") for i, v in enumerate(row))
    if case["candidate"] is not None:
        fields.append(("candidate.length", len(case["candidate"]), "Count"))
        fields.extend((f"candidate[{i}]", int(v), "Usize")
                      for i, v in enumerate(case["candidate"]))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame each graph, candidate order and independently found cycle certificate."""
    lines = []
    for case in cases:
        adj = [[int(v) for v in row] for row in case["input"]["adj"]]
        candidate = case["candidate"]
        path = cycle_path(adj) if valid_input(adj) else []
        lines.extend([case["id"], str(candidate is not None), str(len(adj))])
        for row in adj:
            lines.extend([str(len(row)), *map(str, row)])
        order = [] if candidate is None else candidate
        lines.extend([str(len(order)), *order, str(len(path)), *map(str, path)])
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


def generate(seed=230):
    """Retain scalar cases and append isolated supplied-certificate failures."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    adj = [[1], [0], []]
    data = {"adj": [[str(v) for v in row] for row in adj]}
    probes = []
    for path, target in [([0, 1, 0], None), ([0, 2, 0], "steps"),
                         ([0], "length"), ([0, 1], "closed")]:
        probes.append({"input": data, "candidate": None, "path": path,
                       "target": target, "kind": "cycle",
                       "checks": path_checks(adj, path, cycle=True)})
    yield from certificate_cases("topological_sort", seed, first, probes)


def machine_bounds(case, bounds):
    """Check scalar fields and every supplied certificate vertex."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "Usize")


def encode_spark(cases):
    """Preserve scalar framing and substitute explicitly supplied path certificates."""
    lines = []
    for case in cases:
        adj = [[int(v) for v in row] for row in case["input"]["adj"]]
        path = cycle_path(adj) if valid_input(adj) else []
        lines.append(replace_path(scalar_wire([case]), path, case))
    return "".join(lines)

CERTIFICATE_THEOREMS = ("DiffTest.supplied_equiv",)
"""Equivalence roots for supplied-path comparisons."""

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
