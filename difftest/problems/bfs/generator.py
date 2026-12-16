"""Generate directed graph distances and finite path certificates deterministically."""

from collections import deque
import random


DESCRIPTION = {
    "representation": "Lean Nat vertices and optional distances map to U64. "
                      "Adjacency counts map to Natural and row lengths to Edge_Count. "
                      "Repeated edges, self loops and the None/Some(0) distinction are retained.",
    "control": "The weakened contracts retain path existence and endpoints while "
               "dropping the witness length and shortest-distance inequality.",
}


def valid_input(data):
    """Check each original Lean precondition conjunct independently of the judges."""
    rows = data["adj"]
    return (len(rows) <= 10000 and 0 <= int(data["start"]) < len(rows)
            and 0 <= int(data["target"]) < len(rows)
            and all(0 <= int(v) < len(rows) for row in rows for v in row))


def shortest_vertices(data):
    """Find a minimum-length path certificate by enumerating breadth-first prefixes."""
    if not valid_input(data):
        return None
    start, target = int(data["start"]), int(data["target"])
    queue = deque([[start]])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == target:
            return path
        for raw in data["adj"][path[-1]]:
            vertex = int(raw)
            if vertex not in seen:
                seen.add(vertex)
                queue.append(path + [vertex])
    return None


def graph(rows, start, target):
    """Encode a directed adjacency array and zero-based endpoint pair."""
    return {"adj": [[str(v) for v in row] for row in rows],
            "start": str(start), "target": str(target)}


def smoke_cases():
    """Exercise valid, Pre/Post-rejected and malformed distances with recovery."""
    data = graph([[1], []], 0, 1)
    return [{"id": "smoke-accept", "input": data, "candidate": "1"},
            {"id": "smoke-post", "input": data, "candidate": "0"},
            {"id": "smoke-pre", "input": graph([[1]], 0, 0), "candidate": "0"},
            {"id": "smoke-malformed", "input": data, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": data, "candidate": "1"},
            {"id": "smoke-ambient", "input": data, "candidate": "1"}]


def scalar_cases(seed=226, include_pre_misses=True):
    """Yield eighty valid inputs and isolated precondition near misses."""
    fixtures = [([[]], 0, 0), ([[0]], 0, 0), ([[], []], 0, 1),
                ([[1], []], 0, 1), ([[1], []], 1, 0), ([[1], []], 1, 1),
                ([[1], [0]], 0, 1), ([[1, 1], [0, 1]], 0, 1),
                ([[1, 2], [2], []], 0, 2), ([[1], [2], []], 0, 2),
                ([[1], [2], [0]], 0, 2), ([[0, 1], [1, 2], [2]], 0, 2),
                ([[1], [], [3], []], 0, 3), ([[1], [2], [3], [4], []], 0, 4),
                ([[1, 2], [3], [3], []], 0, 3), ([[2], [0], [1]], 2, 0)]
    rng = random.Random(seed)
    inputs = [(graph(*item), "fixture") for item in fixtures]
    for _ in range(64):
        size = rng.randrange(1, 5)
        rows = [[rng.randrange(size) for _ in range(rng.randrange(size + 2))]
                for _ in range(size)]
        inputs.append((graph(rows, rng.randrange(size), rng.randrange(size)), "generated"))
    if include_pre_misses:
        inputs.extend([(graph([[1]], 0, 0), "pre-edge-range"),
                       (graph([[]] * 10001, 0, 0), "pre-size"),
                       (graph([[]], 1, 0), "pre-start"),
                       (graph([[]], 0, 1), "pre-target"),
                       (graph([[2**64]], 0, 0), "pre-edge-machine-range"),
                       (graph([[]], 2**64, 0), "pre-start-machine-range"),
                       (graph([[]], 0, 2**64), "pre-target-machine-range")])
    for index, (data, origin) in enumerate(inputs):
        path = shortest_vertices(data)
        correct = None if path is None else str(len(path) - 1)
        candidates = [(correct, "correct"), (None, "no-path"), ("0", "zero-distance"),
                      (str(len(data["adj"])), "vertex-count-distance"),
                      (str(2**64 - 1), "u64-last"), (str(2**64), "u64-overflow")]
        if correct is not None:
            distance = int(correct)
            candidates.append((str(distance + 1), "too-long"))
            if distance:
                candidates.append((str(distance - 1), "too-short"))
        else:
            candidates.append(("1", "spurious-path"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            yield {"schema": 1, "problem": "bfs", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": data,
                   "candidate": candidate, "correct": correct,
                   **({"expected_pre": False} if not valid_input(data) else {}),
                   "expected_post": valid_input(data) and candidate == correct,
                   "tags": [origin, "reachable" if path is not None else "unreachable", *tags]}


def scalar_bounds(case, bounds):
    """List scalar representation exclusions at each input and candidate field."""
    data = case["input"]
    fields = [("input.start", int(data["start"]), "U64"),
              ("input.target", int(data["target"]), "U64"),
              ("input.adj.length", len(data["adj"]), "Natural")]
    for u, row in enumerate(data["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Edge_Count"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "U64") for i, v in enumerate(row))
    if case["candidate"] is not None:
        fields.append(("candidate", int(case["candidate"]), "U64"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Send candidate distances and independently checked minimum-path certificates."""
    lines = []
    for case in cases:
        data = case["input"]
        lines.extend([case["id"], str(len(data["adj"]))])
        for row in data["adj"]:
            lines.extend([str(len(row)), *row])
        lines.extend([data["start"], data["target"],
                      "0" if case["candidate"] is None else "1"])
        if case["candidate"] is not None:
            lines.append(case["candidate"])
        path = shortest_vertices(data) or []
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


def generate(seed=226, include_pre_misses=True):
    """Retain scalar cases and append isolated supplied-certificate failures."""
    cases = list(scalar_cases(seed, include_pre_misses))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    adj = [[0, 1], [1, 2], [2]]
    data = {"adj": [[str(v) for v in row] for row in adj], "start": "0", "target": "2"}
    probes = []
    for path, target in [([0, 1, 2], None), ([1, 1, 2], 'start'), ([0, 1, 1], 'end'), ([0, 2, 2], 'steps'), ([0, 0, 1, 2], 'length')]:
        probes.append({"input": data, "candidate": '2', "path": path,
                       "target": target, "checks": path_checks(adj, path, 0, 2, 2)})
    yield from certificate_cases("bfs", seed, first, probes)


def machine_bounds(case, bounds):
    """Check scalar fields and every supplied certificate vertex."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "U64")


def encode_spark(cases):
    """Preserve scalar framing and substitute explicitly supplied path certificates."""
    lines = []
    for case in cases:
        path = shortest_vertices(case["input"]) or []
        lines.append(replace_path(scalar_wire([case]), path, case))
    return "".join(lines)

CERTIFICATE_THEOREMS = ("DiffTest.supplied_equiv",)
"""Equivalence roots for supplied-path comparisons."""

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 87
"""First input index included in certificate and boundary smokes."""
