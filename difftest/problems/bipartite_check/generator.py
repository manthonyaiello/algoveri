"""Generate finite directed graphs and optional two-coloring candidates."""

import itertools
import json
import random


DESCRIPTION = {
    "representation": "Adjacency lists preserve direction, duplicates and self-loops. "
                      "Lean Nat vertex identifiers map to Usize (unsigned 64-bit). "
                      "Graph and adjacency lengths use Index storage. Colors are Boolean. "
                      "None is checked by calling the original ghost lemma on every "
                      "Boolean coloring of the graph's size; every valid coloring has that length.",
    "control": "The weakened control retains Well_Formed and the original Some-coloring "
               "contract, dropping the universal rejection contract for None.",
}


def valid(adj, colors):
    """Check a coloring independently by traversing the stored edges."""
    return (len(colors) == len(adj)
            and all(colors[u] != colors[int(v)] for u, row in enumerate(adj) for v in row))


def colorings(adj):
    """Enumerate every valid Boolean coloring of a small graph."""
    return [list(c) for c in itertools.product((False, True), repeat=len(adj)) if valid(adj, c)]


def smoke_cases():
    """Exercise acceptance, both contract failures, decoding recovery and ambient isolation."""
    graph = {"adj": [["1"], []]}
    colors = [False, True]
    return [{"id": "smoke-accept", "input": graph, "candidate": colors},
            {"id": "smoke-post", "input": graph, "candidate": None},
            {"id": "smoke-pre", "input": {"adj": [["1"]]}, "candidate": [False]},
            {"id": "smoke-malformed", "input": {"adj": [["invalid"]]}, "candidate": colors},
            {"id": "smoke-after-malformed", "input": graph, "candidate": colors},
            {"id": "smoke-ambient", "input": graph, "candidate": colors}]


def generate(seed=228):
    """Yield eighty inputs with exhaustive small-graph oracles and targeted near misses."""
    fixtures = [[], [[]], [[0]], [[], []], [[1], []], [[], [0]], [[1], [0]],
                [[1, 1], []], [[1], [2], []], [[1], [2], [0]],
                [[1], [2], [3], [0]], [[1], [2], [3], [4], [0]],
                [[1], [0], [3], [2]], [[1], [], [2]], [[], [], [], []],
                [[1, 2], [], []], [[2], [2], []], [[1, 2], [2], []],
                [[1], [2], [3], [4], [5], []], [[1], [], [], [], [], []],
                [[0, 0]], [[1, 1], [0, 0]], [[1], [2], [0], []],
                [[1], [2], [3], [4], [5], [0]]]
    inputs = [(adj, "fixture") for adj in fixtures]
    rng = random.Random(seed)
    for _ in range(48):
        n = rng.randrange(7)
        adj = [[v for v in range(n) if rng.random() < 0.22] for _ in range(n)]
        if n and rng.random() < 0.4:
            u = rng.randrange(n)
            if adj[u]:
                adj[u].append(rng.choice(adj[u]))
        inputs.append((adj, "generated"))
    inputs.extend((adj, "pre-near-miss") for adj in
                  [[[1]], [[2], []], [[], [2]], [[1], [3], []],
                   [[2**64 - 1]], [[2**64]], [[], [2**64]], [[0, 1]]])
    for index, (adj, origin) in enumerate(inputs):
        well_formed = all(0 <= v < len(adj) for row in adj for v in row)
        solutions = colorings(adj) if well_formed else []
        correct = solutions[0] if solutions else None
        candidates = [(None, "none"), ([False] * len(adj), "constant-false"),
                      ([True] * len(adj), "constant-true")]
        candidates.extend((c, "valid-coloring") for c in solutions[:3])
        if solutions:
            candidates.append(([not b for b in correct], "complement-coloring"))
            for vertex in range(len(adj)):
                flipped = correct.copy()
                flipped[vertex] = not flipped[vertex]
                candidates.append((flipped, "flipped-vertex"))
        if adj:
            candidates.append(((correct if solutions else [False] * len(adj))[:-1], "short-coloring"))
        candidates.append(((correct if solutions else [False] * len(adj)) + [False], "long-coloring"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = well_formed and (not solutions if candidate is None else valid(adj, candidate))
            yield {"schema": 1, "problem": "bipartite_check", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"adj": [[str(v) for v in row] for row in adj]},
                   "candidate": candidate, "correct": correct, "expected_pre": well_formed,
                   "expected_post": accepted,
                   "tags": [origin, *tags, "correct" if accepted else "wrong"]}


def machine_bounds(case, bounds):
    """List vertex and storage-length representation exclusions separately from contracts."""
    adj = case["input"]["adj"]
    fields = [("input.adj.length", len(adj), "Length")]
    for u, row in enumerate(adj):
        fields.append((f"input.adj[{u}].length", len(row), "Length"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "Usize") for i, v in enumerate(row))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame each graph and optional Boolean sequence for its native process."""
    lines = []
    for case in cases:
        adj = case["input"]["adj"]
        lines.extend([case["id"], str(len(adj))])
        for row in adj:
            lines.extend([str(len(row)), *row])
        colors = case["candidate"]
        lines.append("False" if colors is None else "True")
        if colors is not None:
            lines.extend([str(len(colors)), *(str(b) for b in colors)])
    return "\n".join(lines) + ("\n" if lines else "")
