"""Generate signed weighted graphs and shortest-distance candidates."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Vertices and start map from Lean Nat to Usize; weights and "
                      "present distances map from Lean Int to I64. Adjacencies retain "
                      "duplicate entries. Null denotes an absent result or distance. "
                      "Attaining paths and negative cycles use at most n+1 vertices; "
                      "lower-bound checks include every walk of at most n+2 vertices. "
                      "The Lean equivalence proof justifies both finite budgets.",
    "control": "The weakened control retains the original input predicate and result "
               "length, dropping the path and negative-cycle contracts.",
}


def paths(graph):
    """Enumerate nonempty walks of at most n+1 vertices with their weights."""
    frontier = [([u], 0) for u in range(len(graph))]
    result = list(frontier)
    for _ in range(len(graph)):
        frontier = [(p + [v], w + weight) for p, w in frontier
                    for v, weight in graph[p[-1]]]
        result.extend(frontier)
    return result


def oracle(graph, start, candidate):
    """Decide finite shortest-path and reachable-negative-cycle conditions."""
    walks = paths(graph)
    negative = [(p, w) for p, w in walks if len(p) > 1 and p[0] == p[-1] and w < 0]
    if candidate is None:
        return bool(negative)
    if len(candidate) != len(graph):
        return False
    reachable = {p[-1] for p, _ in walks if p[0] == start}
    if any(p[0] in reachable for p, _ in negative):
        return False
    for v, distance in enumerate(candidate):
        weights = [w for p, w in walks if p[0] == start and p[-1] == v]
        if distance != (str(min(weights)) if weights else None):
            return False
    return True


def encoded(graph, start):
    """Preserve adjacency order and multiplicity with decimal-string scalars."""
    return {"graph": [[[str(v), str(w)] for v, w in row] for row in graph], "start": str(start)}


def smoke_cases():
    """Exercise native and interpreted contract decisions and decoding recovery."""
    valid = encoded([[(1, -2)], []], 0)
    good = ["0", "-2"]
    return [{"id": "smoke-accept", "input": valid, "candidate": good},
            {"id": "smoke-post", "input": valid, "candidate": ["0"]},
            {"id": "smoke-pre", "input": encoded([[]], 1), "candidate": ["0"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": good},
            {"id": "smoke-ambient", "input": valid, "candidate": good}]


def generate(seed=233):
    """Yield eighty inputs spanning signed cycles, disconnected graphs and precondition edges."""
    fixtures = [([[]], 0, True, "singleton"),
                ([[(0, 0)]], 0, True, "zero-loop"),
                ([[(0, -1)]], 0, True, "negative-loop"),
                ([[(1, -2)], []], 0, True, "negative-edge"),
                ([[], [(1, -1)]], 0, True, "unreachable-negative-cycle"),
                ([[(1, 1)], [(0, -2)]], 0, True, "reachable-negative-cycle"),
                ([[(1, -2)], [(0, 2)]], 0, True, "zero-cycle"),
                ([[], []], 0, True, "unreachable-vertex"),
                ([[(1, -100000)], []], 0, True, "weight-lower-endpoint"),
                ([[(1, 100000)], []], 0, True, "weight-upper-endpoint"),
                ([[(0, 0), (0, 0)]], 0, True, "identical-duplicate"),
                ([[(0, 0), (0, 1)]], 0, False, "conflicting-target"),
                ([[(1, 0)]], 0, False, "target-out-of-range"),
                ([[]], 1, False, "start-out-of-range"),
                ([[(0, -100001)]], 0, False, "weight-below-bound"),
                ([[(0, 100001)]], 0, False, "weight-above-bound"),
                ([], 0, False, "empty-graph"),
                ([[(0, -(2**63) - 1)]], 0, False, "weight-below-I64"),
                ([[(0, 2**63)]], 0, False, "weight-above-I64"),
                ([[]], 2**64, False, "start-above-Usize"),
                ([[(2**64, 0)]], 0, False, "target-above-Usize"),
                ([[]] * 100001, 0, False, "size-above-bound")]
    rng = random.Random(seed)
    while len(fixtures) < 80:
        size = rng.randrange(1, 4)
        graph = [[(v, rng.randrange(-3, 4)) for v in range(size) if rng.randrange(3) == 0]
                 for _ in range(size)]
        fixtures.append((graph, rng.randrange(size), True, "generated"))
    for index, (graph, start, valid, tag) in enumerate(fixtures):
        if valid:
            walks = paths(graph)
            correct = [str(min(w for p, w in walks if p[0] == start and p[-1] == v))
                       if any(p[0] == start and p[-1] == v for p, _ in walks) else None
                       for v in range(len(graph))]
            if not oracle(graph, start, correct):
                correct = None
            candidates = [(correct, "correct"), (None, "negative-cycle-result"),
                          ([], "length-empty"), (["0"] * (len(graph) + 1), "length-extra")]
            for v in range(len(graph)):
                changed = copy.deepcopy(correct if correct is not None else ["0"] * len(graph))
                changed[v] = None
                candidates.append((changed, "distance-absent"))
                for delta in (-1, 1):
                    changed = copy.deepcopy(correct if correct is not None else ["0"] * len(graph))
                    changed[v] = str(int(changed[v] or "0") + delta)
                    candidates.append((changed, "distance-neighbor"))
            candidates.extend([([str(-(2**63) - 1)] * len(graph), "distance-below-I64"),
                               ([str(2**63)] * len(graph), "distance-above-I64")])
        else:
            correct = None
            candidates = [(None, "precondition-near-miss")]
        unique = {}
        for candidate, category in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(category)
        for number, (candidate, categories) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "bellman_ford", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": encoded(graph, start),
                   "candidate": candidate, "correct": correct, "expected_pre": valid,
                   "expected_post": oracle(graph, start, candidate) if valid else False,
                   "tags": [tag, *categories]}


def machine_bounds(case, bounds):
    """List scalar representation exclusions before building the native containers."""
    fields = [("input.start", case["input"]["start"], "Usize")]
    for u, row in enumerate(case["input"]["graph"]):
        for i, (v, w) in enumerate(row):
            fields.extend([(f"input.graph[{u}][{i}][0]", v, "Usize"),
                           (f"input.graph[{u}][{i}][1]", w, "I64")])
    if case["candidate"] is not None:
        fields.extend((f"candidate[{v}]", d, "I64")
                      for v, d in enumerate(case["candidate"]) if d is not None)
    return [{"field": path, "value": value, "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for path, value, kind in fields if not bounds[kind][0] <= int(value) <= bounds[kind][1]]


def encode_spark(cases):
    """Frame graphs and optional distances for one native case per process."""
    lines = []
    for case in cases:
        graph, candidate = case["input"]["graph"], case["candidate"]
        lines.extend([case["id"], case["input"]["start"], str(len(graph))])
        for row in graph:
            lines.append(str(len(row)))
            for v, w in row:
                lines.extend([v, w])
        lines.append("N" if candidate is None else "S")
        if candidate is not None:
            lines.append(str(len(candidate)))
            for distance in candidate:
                lines.append("N" if distance is None else "S")
                if distance is not None:
                    lines.append(distance)
    return "\n".join(lines) + ("\n" if lines else "")
