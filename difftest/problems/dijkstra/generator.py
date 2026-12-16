"""Generate weighted graphs and candidate distance vectors deterministically."""

import json
import random


DESCRIPTION = {
    "representation": "Vertices map from Lean Nat to Usize, weights and distances from Int to I64; "
                      "adjacency and result lengths use Natural. Repeated adjacency pairs retain multiplicity.",
    "control": "The weakened variant retains the original input predicate and output length, "
               "omitting path attainment, minimality and unreachability checks.",
}


def accepted(graph, start):
    """Evaluate the original finite input clauses independently of Lean."""
    return (start < len(graph) <= 100000
            and all(0 <= v < len(graph) and 0 <= w <= 100000 for row in graph for v, w in row)
            and all(all(v != x or w == z for v, w in row for x, z in row) for row in graph))


def distances(graph, start):
    """Compute shortest distances using bounded relaxation on nonnegative graphs."""
    result = [None] * len(graph)
    result[start] = 0
    for _ in graph:
        for u, row in enumerate(graph):
            if result[u] is not None:
                for v, w in row:
                    value = result[u] + w
                    if result[v] is None or value < result[v]:
                        result[v] = value
    return [None if d is None else str(d) for d in result]


def encoded_input(graph, start):
    """Preserve adjacency order and repeated pairs in decimal-string JSON."""
    return {"graph": [[[str(v), str(w)] for v, w in row] for row in graph], "start": str(start)}


def smoke_cases():
    """Exercise both predicate failures, malformed distances and recovery."""
    valid = encoded_input([[], []], 0)
    correct = ["0", None]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": ["1", None]},
            {"id": "smoke-pre", "input": encoded_input([[]], 1), "candidate": ["0"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid", None]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def scalar_cases(seed=232):
    """Yield eighty graph inputs with contract-directed candidate mutations."""
    fixtures = [([[]], 0, "singleton"), ([[], []], 0, "unreachable"),
                ([[(1, 1)], []], 0, "edge"), ([[(1, 0)], [(0, 0)]], 0, "zero-cycle"),
                ([[(1, 1), (2, 1)], [(2, 0)], []], 0, "equal-paths"),
                ([[(1, 1), (2, 1)], [(2, 1)], []], 0, "longer-attained-path"),
                ([[(0, 100000)]], 0, "weight-upper-bound"),
                ([[(1, 1), (1, 1)], []], 0, "identical-duplicate"),
                ([[(1, 0), (1, 1)], []], 0, "conflicting-duplicate"),
                ([[(1, 0)]], 0, "target-out-of-range"),
                ([[]], 1, "start-out-of-range"), ([], 0, "empty"),
                ([[(0, -1)]], 0, "negative-weight"),
                ([[(0, 100001)]], 0, "weight-too-large"),
                ([[(0, -(2**63) - 1)]], 0, "weight-below-I64"),
                ([[(2**64, 0)]], 0, "target-above-Usize"),
                ([[]] * 100001, 0, "size-too-large"),
                ([[]], 2**64, "start-above-Usize"),
                ([[(0, 2**63)]], 0, "weight-above-I64")]
    rng = random.Random(seed)
    inputs = list(fixtures)
    for _ in range(80 - len(fixtures)):
        size = rng.randrange(1, 4)
        graph = [[(v, rng.randrange(2)) for v in range(size) if rng.random() < 0.35]
                 for _ in range(size)]
        inputs.append((graph, rng.randrange(size), "generated"))
    for index, (graph, start, tag) in enumerate(inputs):
        pre = accepted(graph, start)
        correct = distances(graph, start) if pre else []
        candidates = [(correct, "correct")]
        if pre:
            candidates.extend([(correct[:-1], "length-short"), (correct + [None], "length-long")])
            for v, value in enumerate(correct):
                wrong = list(correct)
                wrong[v] = None if value is not None else "0"
                candidates.append((wrong, "attainment-or-unreachable"))
                if value is not None:
                    for delta in (-1, 1):
                        wrong = list(correct)
                        wrong[v] = str(int(value) + delta)
                        candidates.append((wrong, "distance-neighbor"))
            for value in (-(2**63) - 1, 2**63):
                wrong = list(correct)
                wrong[start] = str(value)
                candidates.append((wrong, "distance-outside-I64"))
        unique = {}
        for candidate, kind in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(kind)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "dijkstra", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": encoded_input(graph, start),
                   "candidate": candidate, "correct": correct, "expected_pre": pre,
                   "expected_post": candidate == correct, "tags": [tag, *tags]}


def scalar_bounds(case, bounds):
    """List out-of-range vertices, weights, distances and container lengths."""
    data = case["input"]
    fields = [("input.start", int(data["start"]), "Usize"),
              ("input.graph.length", len(data["graph"]), "Natural"),
              ("candidate.length", len(case["candidate"]), "Natural")]
    for u, row in enumerate(data["graph"]):
        fields.append((f"input.graph[{u}].length", len(row), "Natural"))
        for i, (v, w) in enumerate(row):
            fields.extend([(f"input.graph[{u}][{i}][0]", int(v), "Usize"),
                           (f"input.graph[{u}][{i}][1]", int(w), "I64")])
    fields.extend((f"candidate[{i}]", int(d), "I64")
                  for i, d in enumerate(case["candidate"]) if d is not None)
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame graph rows and optional distance candidates for one-case native processes."""
    lines = []
    for case in cases:
        data = case["input"]
        lines.extend([case["id"], data["start"], str(len(data["graph"]))])
        for row in data["graph"]:
            lines.append(str(len(row)))
            for v, w in row:
                lines.extend([v, w])
        lines.append(str(len(case["candidate"])))
        for d in case["candidate"]:
            lines.append("N" if d is None else "S")
            if d is not None:
                lines.append(d)
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""


from difftest.harness.path_certificates import certificate_cases, path_bounds, path_checks

EXTRA_SOURCES = ("difftest/harness/path_certificates.py",)
"""Shared supplied-path generation and scalar bound checks."""
CERTIFICATE_THEOREMS = ("DiffTest.supplied_equiv", "DiffTest.supplied_lemma_equiv")
"""Audited bridges for attaining paths and competing-path conclusions."""

DESCRIPTION["representation"] = "Scalar cases: " + DESCRIPTION["representation"] + (
    " Separate supplied-path modes instantiate attaining-path and competing-path "
    "clauses from the original Lean predicate and execute the original SPARK "
    "witness or lemma on that same path.")
DESCRIPTION["control"] += (
    " Each supplied-path control omits only its named endpoint, step, weight, "
    "distance-presence or lower-bound conjunct.")


def generate(seed=232):
    """Retain scalar vectors and append isolated supplied-path obligations."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    rows = [[(0, 0), (1, 0), (2, 1)], [(1, 0), (2, 0)], [(2, 0)]]
    adj = [[v for v, _ in row] for row in rows]
    probes = []
    for path, target in [([0, 1, 2], None), ([1, 1, 2], "start"),
                         ([0, 1, 1], "end"), ([0, 1, 0, 1, 2], "steps"),
                         ([0, 2], "weight")]:
        checks = path_checks(adj, path, 0, 2)
        cost = sum(next((w for v, w in rows[u] if v == target), 0)
                   for u, target in zip(path, path[1:]))
        checks["weight"] = cost == 0
        probes.append({"input": encoded_input(rows, 0), "candidate": ["0", "0", "0"],
                       "path": path, "target": target, "checks": checks,
                       "fields": {"kind": "witness", "vertex": "2"}})
    for value, target in [(None, "present"), ("1", "bound")]:
        checks = {"present": value is not None, "bound": value is None or int(value) <= 0}
        probes.append({"input": encoded_input(rows, 0), "candidate": ["0", "0", value],
                       "path": [0, 1, 2], "target": target, "kind": "lemma", "checks": checks,
                       "fields": {"kind": "lemma", "vertex": "2"}})
    yield from certificate_cases("dijkstra", seed, first, probes)


def machine_bounds(case, bounds):
    """Check original scalars and every supplied path vertex."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "Usize")


def encode_spark(cases):
    """Append the explicit path after each retained graph and candidate frame."""
    output = []
    for case in cases:
        certificate = case.get("certificate")
        lines = scalar_wire([case]).splitlines()
        lines[1:1] = ([certificate["target"], certificate["kind"]] if certificate
                      else ["scalar", "scalar"])
        path = certificate["path"] if certificate else []
        lines.extend([certificate["vertex"] if certificate else "0", str(len(path)), *path])
        output.append("\n".join(lines) + "\n")
    return "".join(output)
