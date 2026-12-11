"""Generate directed graphs, SCC candidates and finite path challenges."""

from collections import deque
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat vertices map to the full Verus Usize range; "
                      "adjacency and component lengths use Natural. Within-component "
                      "duplicates are preserved. Paths use reflexive singleton witnesses. "
                      "The original Lean candidate is a component list, with existential "
                      "path quantifiers. A malformed selected certificate can accompany "
                      "a valid component candidate. The adapter supplies canonical paths "
                      "as judge-side existential evidence; comparing arbitrary certificates "
                      "would require a separate certificate contract and verdict. "
                      "The coverage here is component-predicate agreement under "
                      "canonical judge-side certificate implementations.",
    "control": "The weakened SPARK control retains partition, component validity and "
               "internal reachability. Its Weak_Maximal procedure uses the original "
               "lemma precondition and a forward-path validity postcondition.",
}


def paths(adj):
    """Find one shortest directed path per ordered vertex pair, including singletons."""
    table = []
    for start in range(len(adj)):
        found = {start: [start]}
        pending = deque([start])
        while pending:
            u = pending.popleft()
            for v in adj[u]:
                if v not in found:
                    found[v] = found[u] + [v]
                    pending.append(v)
        table.extend(found.get(target, []) for target in range(len(adj)))
    return table


def components(adj, table):
    """Partition vertices by mutual reachability without imposing output order."""
    remaining = set(range(len(adj)))
    result = []
    while remaining:
        u = min(remaining)
        comp = [v for v in sorted(remaining)
                if table[u * len(adj) + v] and table[v * len(adj) + u]]
        result.append(comp)
        remaining.difference_update(comp)
    return result


def accepted(adj, candidate, table):
    """Check the original partition, component and maximality clauses independently."""
    n = len(adj)
    if any(not c or any(v >= n for v in c) for c in candidate):
        return False
    if set().union(*(set(c) for c in candidate)) != set(range(n)):
        return False
    if any(set(c) & set(d) for i, c in enumerate(candidate)
           for j, d in enumerate(candidate) if i != j):
        return False
    if any(not table[u * n + v] for c in candidate for u in c for v in c):
        return False
    return all(not (any(table[u * n + v] for u in c for v in d)
                    and any(table[v * n + u] for u in c for v in d))
               for i, c in enumerate(candidate) for j, d in enumerate(candidate) if i != j)


def strings(rows):
    """Serialize every natural as a decimal string without a machine restriction."""
    return [[str(v) for v in row] for row in rows]


def smoke_cases():
    """Exercise both contract rejections and protocol recovery on a directed cycle."""
    valid = {"adj": [["1"], ["0"]]}
    correct = [["0", "1"]]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": [["0"], ["1"]]},
            {"id": "smoke-pre", "input": {"adj": [["1"]]}, "candidate": [["0"]]},
            {"id": "smoke-malformed", "input": valid, "candidate": [["invalid"]]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=231):
    """Generate small graph partitions and an inclusive size-boundary precondition probe."""
    fixtures = [[], [[]], [[0]], [[], []], [[1], [0]], [[1], []],
                [[1], [2], [0]], [[1], [0, 2], [3], [2]],
                [[0, 1, 1], [2], []], [[], [], [], []],
                [[1], [2], [3], [0]], [[1, 2, 3], [], [], []],
                [[1]], [[2], []], [[] for _ in range(1001)], [[2**64]]]
    inputs = [(adj, "fixture") for adj in fixtures]
    rng = random.Random(seed)
    for _ in range(64):
        n = rng.randrange(5)
        adj = [[v for v in range(n) if rng.randrange(3) == 0] for _ in range(n)]
        if n and adj[0] and rng.randrange(2):
            adj[0].append(adj[0][0])
        inputs.append((adj, "generated"))
    for index, (adj, origin) in enumerate(inputs):
        valid = len(adj) <= 1000 and all(v < len(adj) for row in adj for v in row)
        table = paths(adj) if valid else []
        correct = components(adj, table) if valid else []
        candidates = [(correct, "correct-order")]
        if valid:
            candidates.extend([(list(reversed([list(reversed(c)) for c in correct])), "correct-reversed"),
                               ([c + c[:1] for c in correct], "within-component-duplicate"),
                               (correct + [[]], "empty-component"),
                               (correct + [[len(adj)]], "outside-graph"),
                               (correct + [[2**64]], "outside-Usize")])
            if correct:
                candidates.extend([(correct[1:], "missing-coverage"),
                                   (correct + [correct[0]], "duplicate-component"),
                                   (correct + [correct[0][:1]], "overlap")])
                split = next((i for i, c in enumerate(correct) if len(c) > 1), None)
                if split is not None:
                    candidates.append((correct[:split] + [[v] for v in correct[split]]
                                       + correct[split + 1:], "split-maximal-component"))
                if len(correct) > 1:
                    candidates.append(([correct[0] + correct[1]] + correct[2:], "merge-disconnected"))
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "scc_tarjan", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": {"adj": strings(adj)},
                   "candidate": strings(candidate), "correct": strings(correct),
                   "expected_pre": valid,
                   "expected_post": accepted(adj, candidate, table) if valid else False,
                   "tags": [origin, *tags]}
    yield {"schema": 1, "problem": "scc_tarjan", "id": "i080-c0",
           "input_index": 80, "seed": seed, "input": {"adj": [[] for _ in range(1000)]},
           "candidate": [], "correct": [[str(v)] for v in range(1000)],
           "expected_pre": True, "expected_post": False,
           "tags": ["fixture", "size-1000", "missing-coverage"]}


def machine_bounds(case, bounds):
    """List vertex and container-length exclusions using the compiler's scalar limits."""
    fields = []
    for name, rows in [("input.adj", case["input"]["adj"]), ("candidate", case["candidate"])]:
        fields.append((name + ".length", len(rows), "Natural"))
        for i, row in enumerate(rows):
            fields.append((f"{name}[{i}].length", len(row), "Natural"))
            fields.extend((f"{name}[{i}][{j}]", int(v), "Usize") for j, v in enumerate(row))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def matrix_wire(rows):
    """Frame a nested vector with a length at each level."""
    result = [str(len(rows))]
    for row in rows:
        result.extend([str(len(row)), *[str(v) for v in row]])
    return result


def encode_spark(cases):
    """Supply canonical paths for component candidates with potential path obligations.

    Empty candidates on nonempty graphs fail coverage before ghost path calls, so
    their table is empty. This keeps the size-boundary probe linear in graph size.
    """
    lines = []
    for case in cases:
        adj = [[int(v) for v in row] for row in case["input"]["adj"]]
        valid = len(adj) <= 1000 and all(v < len(adj) for row in adj for v in row)
        table = paths(adj) if valid and case["candidate"] else []
        lines.extend([case["id"], *matrix_wire(adj), *matrix_wire(case["candidate"]),
                      *matrix_wire(table)])
    return "\n".join(lines) + ("\n" if lines else "")
