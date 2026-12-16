"""Generate small directed graphs and Boolean cycle candidates."""

import random


DESCRIPTION = {
    "representation": "Lean adjacency entries are Nat; SPARK vertices are Usize (unsigned 64-bit), "
                      "with Count-sized functional vectors and one-based storage. The finite Lean "
                      "decision enumerates transitive irreflexive relation tables extending the edges. "
                      "Graphs have at most three vertices. For the Skolem SPARK contract, the adapter "
                      "finds a cycle by finite simple-path search: a true candidate calls Witness_Cycle; "
                      "a false candidate calls Lemma_No_Cycle on that cycle, or the empty path when "
                      "none exists. The original contracts check the supplied path.",
    "control": "The weakened control retains Well_Formed and accepts either Boolean, omitting "
               "the witness and universal path obligations.",
}


def cycle(graph):
    """Find a closed simple directed path, including a self-loop, or return an empty path."""
    def visit(path):
        """Extend a simple path until it closes or exhausts its outgoing edges."""
        for target in graph[path[-1]]:
            if target == path[0]:
                return path + [target]
            if 0 <= target < len(graph) and target not in path:
                found = visit(path + [target])
                if found:
                    return found
        return []

    for start in range(len(graph)):
        found = visit([start])
        if found:
            return found
    return []


def smoke_cases():
    """Exercise accepted and rejected contracts, invalid graphs, and decoding recovery."""
    valid = {"adj": [["0"]]}
    return [{"id": "smoke-accept", "input": valid, "candidate": True},
            {"id": "smoke-post", "input": valid, "candidate": False},
            {"id": "smoke-pre", "input": {"adj": [["1"]]}, "candidate": False},
            {"id": "smoke-malformed", "input": {"adj": [["invalid"]]}, "candidate": True},
            {"id": "smoke-after-malformed", "input": valid, "candidate": True},
            {"id": "smoke-ambient", "input": valid, "candidate": True}]


def scalar_cases(seed=229):
    """Yield both Boolean outputs for valid graphs and adjacent invalid destinations."""
    fixtures = [[], [[]], [[0]], [[0, 0]], [[1], []], [[1], [0]],
                [[1, 1], []], [[], [1]], [[1], [2], []], [[1], [2], [0]],
                [[1], [0], []], [[], [2], [1]], [[1, 2], [2], []],
                [[0, 1], [2], []], [[1], [2], [2]], [[], [], []]]
    inputs = [(graph, "fixture") for graph in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        size = rng.randrange(4)
        graph = [[v for v in range(size) if rng.randrange(3) == 0] for _ in range(size)]
        if size and rng.randrange(3) == 0:
            graph[rng.randrange(size)].extend([rng.randrange(size)] * 2)
        inputs.append((graph, "generated"))
    for graph in [[[1]], [[2], []], [[], [3], []], [[2**64 - 1]], [[2**64]], [[2**64 + 1]]]:
        inputs.append((graph, "invalid-destination"))
    for index, (graph, origin) in enumerate(inputs):
        valid = all(0 <= v < len(graph) for row in graph for v in row)
        correct = bool(cycle(graph)) if valid else False
        for number, candidate in enumerate([False, True]):
            yield {"schema": 1, "problem": "cycle_detection", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"adj": [[str(v) for v in row] for row in graph]},
                   "candidate": candidate, "correct": correct, "expected_pre": valid,
                   "tags": [origin, "cyclic" if correct else "acyclic",
                            "correct" if candidate == correct else "wrong"]}


def scalar_bounds(case, bounds):
    """List unrepresentable adjacency entries and vector lengths independently of Pre."""
    graph = case["input"]["adj"]
    fields = [("input.adj.length", len(graph), "Count")]
    for u, row in enumerate(graph):
        fields.append((f"input.adj[{u}].length", len(row), "Count"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "Usize") for i, v in enumerate(row))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Encode graph rows, the Boolean candidate, and an independently found cycle path."""
    lines = []
    for case in cases:
        graph = case["input"]["adj"]
        lines.extend([case["id"], str(len(graph))])
        for row in graph:
            lines.extend([str(len(row)), *row])
        lines.append(str(case["candidate"]).lower())
        try:
            numeric = [[int(v) for v in row] for row in graph]
            path = cycle(numeric) if all(v < len(graph) for row in numeric for v in row) else []
        except ValueError:
            path = []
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


def generate(seed=229):
    """Retain scalar cases and append isolated supplied-certificate failures."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    adj = [[1], [0], []]
    data = {"adj": [[str(v) for v in row] for row in adj]}
    probes = []
    for path, target in [([0, 1, 0], None), ([0, 2, 0], "steps"),
                         ([0], "length"), ([0, 1], "closed")]:
        probes.append({"input": data, "candidate": True, "path": path,
                       "target": target, "kind": "cycle",
                       "checks": path_checks(adj, path, cycle=True)})
    yield from certificate_cases("cycle_detection", seed, first, probes)


def machine_bounds(case, bounds):
    """Check scalar fields and every supplied certificate vertex."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "Usize")


def encode_spark(cases):
    """Preserve scalar framing and substitute explicitly supplied path certificates."""
    lines = []
    for case in cases:
        adj = [[int(v) for v in row] for row in case["input"]["adj"]]
        path = cycle(adj) if all(v < len(adj) for row in adj for v in row) else []
        lines.append(replace_path(scalar_wire([case]), path, case))
    return "".join(lines)

CERTIFICATE_THEOREMS = ("DiffTest.supplied_equiv",)
"""Equivalence roots for supplied-path comparisons."""

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 86
"""First input index included in certificate and boundary smokes."""
