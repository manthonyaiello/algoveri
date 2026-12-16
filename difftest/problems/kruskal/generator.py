"""Generate small directed weighted graphs and exhaustive tree competitors."""

import itertools
import json
import random
from collections import deque


CERTIFICATE_SMOKE = True
CERTIFICATE_THEOREMS = ("DiffTest.graph_certificate_equiv", "DiffTest.tree_certificate_equiv",
                        "DiffTest.graph_witness_pre_equiv", "DiffTest.tree_witness_pre_equiv")


DESCRIPTION = {
    "representation": "Lean Nat vertices map to Usize and Int weights to I64. "
    "Vector lengths map to Index'Base. Directed adjacency and undirected selected-edge "
    "connectivity are preserved. Lean's pair-based simplicity permits repeated identical "
    "adjacency pairs; SPARK's target uniqueness rejects them. The unchanged Lean "
    "well_formed definition is at lines 13-18, SPARK Well_Formed at lines 74-82. "
    "Verus lines 27-32 and Dafny lines 28-34 also require distinct targets at "
    "distinct indices. The counterexample i007-c00 has adjacency "
    "[[(1,1),(1,1)],[(0,1)]] and candidate [(0,1,1)]: Lean accepts its Pre "
    "and Post while SPARK rejects Pre. All disagreements share this input. "
    "Tree cases execute Kruskal_MST and Lemma_Optimal against every enumerated "
    "spanning-tree competitor, including repeated triples. Graph-path and tree-path "
    "cases test the corresponding Skolem witness contract against its original "
    "nonempty path, endpoint and step clauses, varying each certificate conjunct. "
    "Graph-path Pre includes the original graph predicate and both endpoint bounds. "
    "Tree-path Pre follows Witness_Tree_Path: bounded weights, well-formed graph, "
    "a spanning tree and both endpoint bounds. Its size is positive through "
    "Is_Spanning_Tree; directed graph connectivity and minimum tree weight are "
    "independent of this witness contract. Lean's value-based simplicity is retained "
    "in both witness expansions. The execution head identifies the tested code; "
    "a later results-only commit adds this report and its JSON evidence.",
    "control": "The weakened tree arm checks spanning-tree validity while dropping "
    "global optimality. Witness controls keep nonempty paths and endpoints while "
               "dropping edge-step validity for existing cases. Named controls each omit "
               "one endpoint equality or edge-step validity, retaining the other path clauses.",
}


def graph(rows):
    """Encode adjacency pairs as decimal strings."""
    return {"adj": [[[str(v), str(w)] for v, w in row] for row in rows]}


def triples(data):
    """Enumerate distinct directed input triples in storage order."""
    return list(dict.fromkeys((u, int(v), int(w))
                              for u, row in enumerate(data["adj"]) for v, w in row))


def route(size, steps, start, target):
    """Find a directed path by breadth-first search."""
    queue = deque([[start]])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == target:
            return path
        for v in steps.get(path[-1], []):
            if 0 <= v < size and v not in seen:
                seen.add(v)
                queue.append(path + [v])
    return None


def steps_for(edges, undirected=False):
    """Build directed or undirected adjacency from edge triples."""
    steps = {}
    for u, v, _ in edges:
        steps.setdefault(u, []).append(v)
        if undirected:
            steps.setdefault(v, []).append(u)
    return steps


def bounded_graph(data):
    """Check the finite weight, size and well-formedness input clauses."""
    rows = data["adj"]
    size = len(rows)
    if size > 100000:
        return False
    for row in rows:
        targets = {}
        for raw_v, raw_w in row:
            v, w = int(raw_v), int(raw_w)
            if not 0 <= v < size or not -100000 <= w <= 100000:
                return False
            if v in targets and targets[v] != w:
                return False
            targets[v] = w
    return True


def valid_input(data):
    """Check each original Lean input conjunct with an independent graph search."""
    size = len(data["adj"])
    if not size or not bounded_graph(data):
        return False
    steps = steps_for(triples(data))
    return all(route(size, steps, u, v) is not None
               for u in range(size) for v in range(size))


def spanning(data, edges):
    """Judge edge count, directed triple validity and undirected connectivity."""
    size = len(data["adj"])
    allowed = set(triples(data))
    if not size or len(edges) != size - 1 or any(e not in allowed for e in edges):
        return False
    steps = steps_for(edges, True)
    return all(route(size, steps, 0, v) is not None for v in range(size))


def trees(data):
    """Enumerate every length-N-1 list of stored triples, preserving repetitions."""
    if not valid_input(data):
        return []
    return [list(es) for es in itertools.product(triples(data), repeat=len(data["adj"]) - 1)
            if spanning(data, es)]


def encoded(edges):
    """Encode selected edge triples without changing their order."""
    return [[str(x) for x in e] for e in edges]


def candidate(edges, mode="tree", path=None, u=0, v=0):
    """Frame a main-result or Skolem-witness candidate."""
    return {"mode": mode, "edges": encoded(edges), "path": list(map(str, path or [])),
            "u": str(u), "v": str(v)}


def input_pre(data, output):
    """Judge the input predicate of the selected original declaration."""
    if output["mode"] == "tree":
        return valid_input(data)
    size = len(data["adj"])
    if not 0 <= int(output["u"]) < size or not 0 <= int(output["v"]) < size:
        return False
    if output["mode"] == "graph-path":
        return valid_input(data)
    edges = [tuple(map(int, e)) for e in output["edges"]]
    return bounded_graph(data) and spanning(data, edges)


def small_tree(data):
    """Find a spanning list in a small graph independently of its input precondition."""
    size = len(data["adj"])
    if not 0 < size <= 5:
        return []
    return next((list(es) for es in itertools.product(triples(data), repeat=size - 1)
                 if spanning(data, es)), [])


def path_post(data, output):
    """Check certificate nonemptiness, endpoints and original directed or undirected steps."""
    edges = [tuple(map(int, e)) for e in output["edges"]]
    path = list(map(int, output["path"]))
    steps = steps_for(triples(data) if output["mode"] == "graph-path" else edges,
                      output["mode"] == "tree-path")
    return bool(path) and path[0] == int(output["u"]) and path[-1] == int(output["v"]) \
        and all(b in steps.get(a, []) for a, b in zip(path, path[1:]))


def witness_probes(seed, first_index):
    """Vary witness input clauses and admit trees in a graph lacking directed connectivity."""
    data = graph([[(0, 0), (1, 1)], [(0, 1), (2, 1)], [(1, 1), (0, 2)]])
    best = [(0, 1, 1), (1, 2, 1)]
    options = []
    for mode in ("graph-path", "tree-path"):
        options.extend([(candidate(best, mode, [0, 1, 2], 0, 2), "witness-valid-input"),
                        (candidate(best, mode, [3, 2], 3, 2), "pre-witness-u-size"),
                        (candidate(best, mode, [0, 3], 0, 3), "pre-witness-v-size"),
                        (candidate(best, mode, [2**64-1, 2], 2**64-1, 2), "pre-witness-u-last"),
                        (candidate(best, mode, [0, 2**64-1], 0, 2**64-1), "pre-witness-v-last"),
                        (candidate(best, mode, [2**64, 2], 2**64, 2), "machine-witness-u"),
                        (candidate(best, mode, [0, 2**64], 0, 2**64), "machine-witness-v")])
    for edges, tag in [(best[:-1], "pre-tree-cardinality-low"),
                       (best + [(0, 0, 0)], "pre-tree-cardinality-high"),
                       ([(0, 2, 99), best[1]], "pre-tree-edge-validity"),
                       ([(0, 0, 0), best[1]], "pre-tree-spanning"),
                       ([best[0], best[0]], "pre-tree-repeated-edge")]:
        options.append((candidate(edges, "tree-path", [0, 1], 0, 1), tag))
    options.append((candidate([(0, 1, 1), (2, 0, 2)], "tree-path", [1, 0, 2], 1, 2),
                    "nonminimum-witness-tree"))
    chain = graph([[(1, 1)], [(2, 1)], []])
    groups = [(data, options),
              (chain, [(candidate(best, "tree-path", [0, 1, 2], 0, 2),
                        "tree-witness-directed-chain"),
                       (candidate(best, "tree-path", [2, 1, 0], 2, 0),
                        "tree-witness-reversed-chain"),
                       (candidate(best, "graph-path", [0, 1, 2], 0, 2),
                        "pre-graph-witness-connectivity")])]
    for index, (data, outputs) in enumerate(groups, first_index):
        for number, (output, tag) in enumerate(outputs):
            yield {"schema": 1, "problem": "kruskal", "id": f"i{index:03d}-c{number:02d}",
                   "input_index": index, "seed": seed, "input": data, "candidate": output,
                   "correct": outputs[0][0], "expected_pre": input_pre(data, output),
                   "expected_post": path_post(data, output), "tags": [output["mode"], tag]}


def smoke_cases():
    """Exercise both contract failures, malformed edges and recovery."""
    data = graph([[(1, 1)], [(0, 1)]])
    good = candidate([(0, 1, 1)])
    bad = candidate([])
    malformed = candidate([(0, 1, 1)])
    malformed["edges"][0][2] = "invalid"
    return [{"id": "smoke-accept", "input": data, "candidate": good},
            {"id": "smoke-post", "input": data, "candidate": bad},
            {"id": "smoke-pre", "input": graph([[] , []]), "candidate": good},
            {"id": "smoke-malformed", "input": data, "candidate": malformed},
            {"id": "smoke-after-malformed", "input": data, "candidate": good},
            {"id": "smoke-ambient", "input": data, "candidate": good}]


def generate(seed=235):
    """Yield valid graphs, precondition misses and targeted result/certificate mutations."""
    fixtures = [([[]], "singleton"), ([[(0, -3)]], "self-loop"),
                ([[(1, 1)], [(0, 1)]], "symmetric"),
                ([[(1, 7)], [(0, -2)]], "asymmetric-weight"),
                ([[(1, 1)], [(2, 2)], [(0, 3)]], "directed-cycle"),
                ([[(1, 0), (2, 0)], [(0, 0), (2, 0)], [(0, 0), (1, 0)]], "ties"),
                ([[(1, -100000)], [(2, 100000)], [(0, 0)]], "weight-extrema"),
                ([[(1, 1), (1, 1)], [(0, 1)]], "identical-adjacency-pairs"),
                ([[(1, 1)], [(2, 2)], [(3, 3)], [(4, 4)], [(0, 5)]], "five-cycle")]
    inputs = [(graph(rows), tag) for rows, tag in fixtures]
    rng = random.Random(seed)
    for _ in range(31):
        size = rng.randrange(3, 5)
        rows = [[((u + 1) % size, rng.randrange(-4, 5))] for u in range(size)]
        for u in range(size):
            if rng.random() < 0.6:
                v = rng.choice([v for v in range(size) if v != (u + 1) % size])
                rows[u].append((v, rng.randrange(-4, 5)))
        inputs.append((graph(rows), "generated"))
    inputs.extend([(graph([]), "pre-nonempty"),
                   (graph([[(1, 0)]]), "pre-target"),
                   (graph([[(1, 0), (1, 1)], [(0, 0)]]), "pre-simple"),
                   (graph([[], []]), "pre-connected"),
                   (graph([[(0, -100001)]]), "pre-weight-low"),
                   (graph([[(0, 100001)]]), "pre-weight-high"),
                   (graph([[((u + 1) % 100001, 0)] for u in range(100001)]), "pre-size"),
                   (graph([[(2**64, 0)]]), "machine-target"),
                   (graph([[(0, -(2**63)-1)]]), "machine-weight-low"),
                   (graph([[(0, 2**63)]]), "machine-weight-high")])
    for index, (data, origin) in enumerate(inputs):
        pre = valid_input(data)
        competitors = trees(data)
        competitors.sort(key=lambda es: sum(w for _, _, w in es))
        best = competitors[0] if competitors else []
        minimum = sum(w for _, _, w in best)
        options = [(candidate(es), "minimum-tree") for es in competitors[:3]
                   if sum(w for _, _, w in es) == minimum]
        options.extend([(candidate(best), "correct"), (candidate([]), "empty"),
                        (candidate(best + [(0, 0, 0)]), "extra-edge"),
                        (candidate([(0, 0, 0)] * max(0, len(data["adj"]) - 1)), "disconnected")])
        if best:
            options.extend([(candidate(best[:-1]), "missing-edge"),
                            (candidate([best[0]] * len(best)), "repeated-selected-edge"),
                            (candidate([(v, u, w) for u, v, w in best]), "reversed-selected-edges"),
                            (candidate([(best[0][0], best[0][1], best[0][2] + 1), *best[1:]]), "wrong-weight"),
                            (candidate([(2**64, best[0][1], best[0][2]), *best[1:]]), "machine-output-vertex"),
                            (candidate([(best[0][0], best[0][1], 2**63), *best[1:]]), "machine-output-weight")])
        worse = next((es for es in competitors if sum(w for _, _, w in es) > minimum), None)
        if worse is not None:
            options.append((candidate(worse), "nonminimum-tree"))
        if pre and origin != "identical-adjacency-pairs":
            size = len(data["adj"])
            u, v = 0, size - 1
            for mode, steps in [("graph-path", steps_for(triples(data))),
                                ("tree-path", steps_for(best, True))]:
                path = route(size, steps, u, v)
                for p, tag in [(path, "valid-path"), ([], "empty-path"),
                               ([v, *path[1:]], "wrong-start"),
                               ([*path[:-1], u], "wrong-end"),
                               ([u, size, v], "invalid-step"),
                               ([u, 2**64, v], "machine-path-vertex")]:
                    options.append((candidate(best, mode, p, u, v), tag))
        if not pre:
            options = [(candidate([]), "precondition-near-miss")]
            edges = small_tree(data)
            for mode in ("graph-path", "tree-path"):
                options.append((candidate(edges, mode, [0], 0, max(0, len(data["adj"]) - 1)),
                                "witness-" + origin))
        unique = {}
        for output, tag in options:
            key = json.dumps(output, sort_keys=True)
            unique.setdefault(key, (output, []))[1].append(tag)
        for number, (output, tags) in enumerate(unique.values()):
            es = [tuple(map(int, e)) for e in output["edges"]]
            if output["mode"] == "tree":
                accepted = spanning(data, es) and sum(w for _, _, w in es) == minimum
            else:
                accepted = path_post(data, output)
            yield {"schema": 1, "problem": "kruskal", "id": f"i{index:03d}-c{number:02d}",
                   "input_index": index, "seed": seed, "input": data, "candidate": output,
                   "correct": candidate(best), "expected_pre": input_pre(data, output),
                   "expected_post": accepted, "tags": [origin, output["mode"], *tags]}
    yield from witness_probes(seed, len(inputs))
    yield from individual_path_cases(seed, len(inputs) + 2)


def individual_path_cases(seed, first_index):
    """Fail each independent graph and tree path clause with a separate control."""
    data = graph([[(1, 1), (2, 2)], [(0, 1), (2, 1)], [(0, 2), (1, 1)]])
    edges = [(0, 1, 1), (1, 2, 1)]
    index = first_index
    for mode in ("graph-path", "tree-path"):
        steps = steps_for(triples(data) if mode == "graph-path" else edges, mode == "tree-path")
        for path, target in [([0, 1, 2], None), ([1, 2], "start"),
                             ([0, 1], "end"), ([0, 3, 2], "steps")]:
            checks = {"nonempty": bool(path), "start": path[0] == 0, "end": path[-1] == 2,
                      "steps": all(v in steps.get(u, []) for u, v in zip(path, path[1:]))}
            if target and [name for name, value in checks.items() if not value] != [target]:
                raise ValueError("path certificate does not isolate " + target)
            output = candidate(edges, mode, path, 0, 2)
            yield {"schema": 1, "problem": "kruskal", "id": f"i{index:03d}-certificate",
                   "input_index": index, "seed": seed, "input": data, "candidate": output,
                   "correct": candidate(edges, mode, [0, 1, 2], 0, 2),
                   "expected_pre": True, "expected_post": all(checks.values()),
                   "certificate_checks": checks,
                   **({"control_target": f"kruskal.{mode}.{target}"} if target else {}),
                   "tags": ["individual-certificate", mode, target or "valid"]}
            index += 1


def machine_bounds(case, bounds):
    """List scalar and vector representation exclusions with their JSON locations."""
    data, output = case["input"], case["candidate"]
    fields = [("input.adj.length", len(data["adj"]), "Count")]
    for u, row in enumerate(data["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Count"))
        for i, (v, w) in enumerate(row):
            fields.extend([(f"input.adj[{u}][{i}][0]", int(v), "Usize"),
                           (f"input.adj[{u}][{i}][1]", int(w), "I64")])
    fields.append(("candidate.edges.length", len(output["edges"]), "Count"))
    for i, edge in enumerate(output["edges"]):
        fields.extend((f"candidate.edges[{i}][{k}]", int(x), "I64" if k == 2 else "Usize")
                      for k, x in enumerate(edge))
    fields.extend((f"candidate.path[{i}]", int(v), "Usize") for i, v in enumerate(output["path"]))
    fields.extend(("candidate." + key, int(output[key]), "Usize") for key in ("u", "v"))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_edges(edges):
    """Frame a list of weighted edge triples."""
    return [str(len(edges)), *(str(x) for edge in edges for x in edge)]


def encode_spark(cases):
    """Encode candidates and every spanning competitor for original contract calls."""
    lines = []
    for case in cases:
        data, output = case["input"], case["candidate"]
        default_target = "kruskal." + output["mode"] + ".steps"
        lines.extend([case["id"], output["mode"], case.get("control_target", default_target),
                      str(len(data["adj"]))])
        for row in data["adj"]:
            lines.extend([str(len(row)), *(x for pair in row for x in pair)])
        lines.extend(wire_edges(output["edges"]))
        lines.extend([output["u"], output["v"], str(len(output["path"])), *output["path"]])
        competitors = trees(data) if output["mode"] == "tree" else []
        lines.append(str(len(competitors)))
        for other in competitors:
            lines.extend(wire_edges(other))
    return "\n".join(lines) + ("\n" if lines else "")

CERTIFICATE_SMOKE_START = 52
"""First input index included in certificate and boundary smokes."""
