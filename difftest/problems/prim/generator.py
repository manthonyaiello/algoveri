"""Generate finite weighted graphs and candidate minimum spanning trees."""

import itertools
import json
import random


DESCRIPTION = {
    "representation": "Vertices are zero-based Nat/Usize (unsigned 64-bit); weights are Int/I64. "
                      "Adjacency and candidate lengths use Natural. Bounds are listed separately. "
                      "Adjacency order, identical duplicates, orientations and repeated candidate edges are preserved. "
                      "The empty_rows field encodes a graph of that many empty adjacency rows. "
                      "Lean connectivity uses finite undirected walks after the explicit symmetry check. "
                      "SPARK optimality is checked by invoking Lemma_Minimum for every stored-edge list "
                      "of length N-1 that satisfies Is_Spanning_Tree, including repetitions.\n\n"
                      "**Duplicate-entry precondition differences:** `i006-c0`, `i006-c1`, `i006-c2`, "
                      "`i006-c3`, `i006-c4`, `i006-c8` and `i006-c9` share a graph whose row 0 repeats "
                      "`(1,1)` twice and whose row 1 repeats `(0,1)` twice. "
                      "[Lean well_formed, lean_spec.lean:16-18]"
                      "(../../../algoveri_data/prim/lean_spec.lean#L16-L18) compares stored pair values: "
                      "equal targets must have equal pairs, so identical repeated entries satisfy it. "
                      "[SPARK Well_Formed, spark_spec.ada:61-70]"
                      "(../../../algoveri_data/prim/spark_spec.ada#L61-L70) compares distinct storage "
                      "positions and requires different targets, rejecting those same repetitions. "
                      "Thus Lean Pre is true and SPARK Pre is false for all seven cases. "
                      "For example, `i006-c0` supplies candidate `[(0,1,1)]`, which also satisfies Lean Post.\n\n"
                      "**Reverse-edge precondition differences:** `i013-c0` supplies the directed cycle "
                      "`0 -> 1 -> 2 -> 0` with every weight 1; `i014-c0` supplies `0 -> 1` with weight 0 "
                      "and `1 -> 0` with weight 1. "
                      "[Lean prim_mst_precond, lean_spec.lean:82]"
                      "(../../../algoveri_data/prim/lean_spec.lean#L82) requires every edge to have "
                      "a reverse edge of equal weight. Both graphs violate that clause. "
                      "[SPARK Prim_MST Pre, spark_spec.ada:193-197]"
                      "(../../../algoveri_data/prim/spark_spec.ada#L193-L197) requires well-formedness, "
                      "nonemptiness, bounded weights and directed connectivity. Both graphs satisfy "
                      "those requirements, so Lean Pre is false and SPARK Pre is true. Each candidate "
                      "is empty; SPARK Post is false and Lean Post is unevaluated, so these are "
                      "compared only on Pre.\n\n"
                      "These two original-contract differences account for all nine reported cases. "
                      "The audited pre_equiv theorem relates the finite Lean predicate to the unchanged "
                      "original, and the SPARK judge executes the unchanged declaration's Pre. "
                      "Machine-bound cases are listed separately.",
    "control": "The weakened variant keeps the original input predicate and candidate length "
               "and valid-edge checks, dropping connectivity and minimum weight.",
}


def graph(n, edges):
    """Build adjacency rows while preserving all supplied entries."""
    rows = [[] for _ in range(n)]
    for u, v, w in edges:
        rows[u].append([str(v), str(w)])
    return {"adj": rows}


def undirected(n, edges):
    """Store both orientations of each supplied non-loop edge."""
    return graph(n, [(a, b, w) for u, v, w in edges
                     for a, b in ([(u, v), (v, u)] if u != v else [(u, v)])])


def entries(data):
    """Enumerate oriented stored edges as integer triples."""
    return [(u, int(v), int(w)) for u, row in enumerate(data["adj"]) for v, w in row]


def connected(n, edges, directed=False):
    """Check every vertex pair using an independent iterative reachability oracle."""
    for start in range(n):
        seen = {start}
        while True:
            more = {v for u, v, _ in edges if u in seen}
            if not directed:
                more |= {u for u, v, _ in edges if v in seen}
            if more <= seen:
                break
            seen |= more
        if not set(range(n)) <= seen:
            return False
    return True


def valid_input(data):
    """Check the original Lean precondition without identifying repeated positions."""
    n = int(data.get("empty_rows", len(data["adj"])))
    if not 0 < n <= 100000:
        return False
    es = entries(data)
    for row in data["adj"]:
        for v, w in row:
            if not 0 <= int(v) < n or not -100000 <= int(w) <= 100000:
                return False
        if any(v == x and w != y for v, w in row for x, y in row):
            return False
    return (all((v, u, w) in es for u, v, w in es)
            and connected(n, es, directed=True))


def spanning(n, stored, candidate):
    """Check length, exact edge validity and undirected connectivity."""
    return (len(candidate) == n - 1 and all(e in stored for e in candidate)
            and connected(n, candidate))


def trees(data):
    """Enumerate spanning lists with repetition to construct independent output oracles."""
    n = len(data["adj"])
    es = entries(data)
    return [list(xs) for xs in itertools.product(es, repeat=max(0, n - 1))
            if spanning(n, es, xs)]


def wire_edges(es):
    """Represent each edge field as an exact decimal string."""
    return [[str(u), str(v), str(w)] for u, v, w in es]


def smoke_cases():
    """Exercise contract rejection and decoding recovery in each environment."""
    data = undirected(2, [(0, 1, 1)])
    good = [["0", "1", "1"]]
    return [{"id": "smoke-accept", "input": data, "candidate": good},
            {"id": "smoke-post", "input": data, "candidate": []},
            {"id": "smoke-pre", "input": graph(2, []), "candidate": good},
            {"id": "smoke-malformed", "input": data, "candidate": [["bad", "1", "1"]]},
            {"id": "smoke-after-malformed", "input": data, "candidate": good},
            {"id": "smoke-ambient", "input": data, "candidate": good}]


def scalar_cases(seed=234):
    """Yield eighty deterministic inputs with conjunct-directed candidate near misses."""
    fixtures = [
        (graph(1, []), "singleton"),
        (undirected(2, [(0, 1, 0)]), "zero-weight"),
        (undirected(3, [(0, 1, 1), (1, 2, 1), (0, 2, 8)]), "nonminimum-tree"),
        (undirected(3, [(0, 1, 0), (1, 2, 0), (0, 2, 0)]), "tied-minima"),
        (undirected(3, [(0, 1, -100000), (1, 2, 100000)]), "weight-endpoints"),
        (graph(1, [(0, 0, -1)]), "self-loop"),
        (undirected(2, [(0, 1, 1), (0, 1, 1)]), "identical-duplicates"),
        (graph(0, []), "empty-graph"),
        (graph(2, []), "disconnected"),
        (graph(1, [(0, 1, 0)]), "target-bound"),
        (undirected(2, [(0, 1, 0), (0, 1, 1)]), "parallel-weights"),
        (undirected(2, [(0, 1, -100001)]), "weight-below"),
        (undirected(2, [(0, 1, 100001)]), "weight-above"),
        (graph(3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)]), "asymmetric-cycle"),
        (graph(2, [(0, 1, 0), (1, 0, 1)]), "reverse-weight"),
        ({"adj": [], "empty_rows": "100001"}, "size-above"),
        (graph(1, [(0, 2**64, 0)]), "input-usize-above"),
        (graph(1, [(0, 0, -(2**63)-1)]), "input-i64-below"),
        (graph(1, [(0, 0, 2**63)]), "input-i64-above"),
    ]
    rng = random.Random(seed)
    inputs = list(fixtures)
    while len(inputs) < 80:
        n = rng.randrange(1, 4)
        es = [(v - 1, v, rng.randrange(-5, 6)) for v in range(1, n)]
        if n == 3 and rng.choice([True, False]):
            es.append((0, 2, rng.randrange(-5, 6)))
        if rng.randrange(4) == 0:
            u = rng.randrange(n)
            es.append((u, u, rng.randrange(-5, 6)))
        inputs.append((undirected(n, es), "generated"))
    for index, (data, origin) in enumerate(inputs):
        pre = valid_input(data)
        if not pre:
            candidates = [([], "pre-near-miss")]
            correct = []
            optimum = None
        else:
            ts = trees(data)
            optimum = min(sum(e[2] for e in t) for t in ts)
            best = [t for t in ts if sum(e[2] for e in t) == optimum]
            correct = wire_edges(best[0])
            candidates = [(wire_edges(t), "correct-alternative") for t in best[:3]]
            bad = next((t for t in ts if sum(e[2] for e in t) > optimum), None)
            if bad is not None:
                candidates.append((wire_edges(bad), "nonminimum"))
            candidates.extend([([], "length-short"),
                               (correct + [["0", "0", "0"]], "length-long"),
                               ([["0", "0", "0"]] * (len(data["adj"]) - 1), "disconnected-or-invalid"),
                               ([[str(2**64), "0", "0"]], "output-usize-above"),
                               ([["0", "0", str(-(2**63)-1)]], "output-i64-below"),
                               ([["0", "0", str(2**63)]], "output-i64-above")])
            if correct:
                wrong = [list(e) for e in correct]
                wrong[0][2] = str(int(wrong[0][2]) + 1)
                candidates.append((wrong, "wrong-weight"))
                wrong = [list(e) for e in correct]
                wrong[0][1] = str(len(data["adj"]))
                candidates.append((wrong, "invalid-target"))
                candidates.append(([correct[0]] * len(correct), "repeated-edge"))
                candidates.append(([list(reversed(e[:2])) + e[2:] for e in correct], "reversed-orientations"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            cs = [tuple(map(int, e)) for e in candidate]
            accepted = (pre and spanning(len(data["adj"]), entries(data), cs)
                        and sum(e[2] for e in cs) == optimum)
            yield {"schema": 1, "problem": "prim", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": data, "candidate": candidate,
                   "correct": correct, "expected_pre": pre, "expected_post": accepted,
                   "tags": [origin, *tags]}


def scalar_bounds(case, bounds):
    """List every field outside its compiler-observed machine representation."""
    data = case["input"]
    fields = [("input.size", int(data.get("empty_rows", len(data["adj"]))), "Natural"),
              ("candidate.length", len(case["candidate"]), "Natural")]
    for u, row in enumerate(data["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Natural"))
        for i, (v, w) in enumerate(row):
            fields.extend([(f"input.adj[{u}][{i}][0]", int(v), "Usize"),
                           (f"input.adj[{u}][{i}][1]", int(w), "I64")])
    for i, (u, v, w) in enumerate(case["candidate"]):
        fields.extend([(f"candidate[{i}][0]", int(u), "Usize"),
                       (f"candidate[{i}][1]", int(v), "Usize"),
                       (f"candidate[{i}][2]", int(w), "I64")])
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame a graph and its candidate edge list for each native invocation."""
    lines = []
    for case in cases:
        data = case["input"]
        n = int(data.get("empty_rows", len(data["adj"])))
        lines.extend([case["id"], str(n)])
        if "empty_rows" in data:
            lines.extend(["0"] * n)
        else:
            for row in data["adj"]:
                lines.append(str(len(row)))
                lines.extend(value for pair in row for value in pair)
        lines.append(str(len(case["candidate"])))
        lines.extend(value for edge in case["candidate"] for value in edge)
    return "\n".join(lines) + ("\n" if lines else "")


from difftest.harness.path_certificates import certificate_cases, path_bounds, path_checks

EXTRA_SOURCES = ("difftest/harness/path_certificates.py",)
"""Shared path-conjunct and native bound checks."""
CERTIFICATE_THEOREMS = ("DiffTest.graph_supplied_equiv", "DiffTest.tree_supplied_equiv")
"""Audited bridges for the original graph and tree path clauses."""

DESCRIPTION["representation"] = "Scalar cases: " + DESCRIPTION["representation"] + (
    " Separate graph-path and tree-path modes execute the corresponding original "
    "witnesses on supplied paths and compare their original Lean path clauses.")
DESCRIPTION["control"] += (
    " Each supplied-path control drops exactly one start, end or edge-step clause.")


def generate(seed=234):
    """Retain every scalar tree case and independently vary both path witnesses."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    data = undirected(3, [(0, 1, 1), (1, 2, 1), (0, 0, 0), (1, 1, 0), (2, 2, 0)])
    data["adj"] = [[["0", "0"], ["1", "1"]],
                   [["0", "1"], ["1", "0"], ["2", "1"]],
                   [["1", "1"], ["2", "0"]]]
    tree = [["0", "1", "1"], ["1", "2", "1"]]
    probes = []
    for kind, adj, paths in [
            ("graph", [[0, 1], [0, 1, 2], [1, 2]],
             [([0, 1, 2], None), ([1, 1, 2], "start"), ([0, 1, 1], "end"), ([0, 2], "steps")]),
            ("tree", [[1], [0, 2], [1]],
             [([0, 1, 2], None), ([2, 1, 2], "start"), ([0, 1, 0], "end"), ([0, 2], "steps")])]:
        for path, target in paths:
            probes.append({"input": data, "candidate": tree, "path": path, "target": target,
                           "kind": kind, "checks": path_checks(adj, path, 0, 2),
                           "fields": {"kind": kind, "start": "0", "end": "2"}})
    yield from certificate_cases("prim", seed, first, probes)


def machine_bounds(case, bounds):
    """Check scalar graph/tree fields and supplied path vertices."""
    return scalar_bounds(case, bounds) + path_bounds(case, bounds, "Usize")


def encode_spark(cases):
    """Frame a path mode and append its endpoints and independently supplied vertices."""
    output = []
    for case in cases:
        certificate = case.get("certificate")
        lines = scalar_wire([case]).splitlines()
        lines[1:1] = ([certificate["target"], certificate["kind"]] if certificate
                      else ["scalar", "scalar"])
        path = certificate["path"] if certificate else []
        lines.extend([certificate["start"] if certificate else "0",
                      certificate["end"] if certificate else "0", str(len(path)), *path])
        output.append("\n".join(lines) + "\n")
    return "".join(output)

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
