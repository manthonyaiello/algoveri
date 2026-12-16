"""Generate finite bipartite graphs, scalar candidates and matching certificates."""

import itertools
import json
import random


CERTIFICATE_SMOKE = True
CERTIFICATE_THEOREMS = ("DiffTest.certificate_equiv",)


DESCRIPTION = {
    "representation": "Lean Nat metadata, neighbors and result map to Usize (unsigned 64-bit). "
                      "Adjacency storage uses Count; row lengths use Usize. Matching endpoints "
                      "are mathematical integers. Finite edge subsets decide the unchanged Lean "
                      "scalar Post. The SPARK judge executes Witness_Matching on the supplied "
                      "certificate and Lemma_No_Larger_Matching on every disjoint edge subset. "
                      "Valid scalar outputs have valid certificates; wrong scalars vary witness "
                      "edge validity, endpoint disjointness, cardinality and the universal bound. "
                      "Certificates are auxiliary judge data in scalar cases. Separate supplied "
                      "matching cases instantiate the original existential's validity and cardinality "
                      "body, interpreting both representations as sets of natural endpoint pairs.",
    "control": "The weakened control retains the graph precondition and witness matching/cardinality "
               "contracts, dropping the universal upper-bound lemma for scalar cases. Supplied "
               "matching cases instead weaken edge validity, left disjointness, right disjointness "
               "or cardinality individually, with a required detection for each target.",
}


def valid_input(left, right, adj):
    """Check all original precondition conjuncts independently of the judges."""
    return (0 <= left <= 1000 and 0 <= right <= 1000 and len(adj) == left
            and all(0 <= v < right for row in adj for v in row))


def matchings(left, adj):
    """Enumerate disjoint subsets of distinct stored edges."""
    edges = sorted({(u, v) for u, row in enumerate(adj[:left]) for v in row})
    return [list(subset) for size in range(min(left, len(edges)) + 1)
            for subset in itertools.combinations(edges, size)
            if len({u for u, _ in subset}) == size and len({v for _, v in subset}) == size]


def candidate(size, witness):
    """Serialize a scalar result and its auxiliary finite-set certificate."""
    return {"size": str(size), "witness": [[str(u), str(v)] for u, v in witness]}


def smoke_cases():
    """Exercise both contract rejections, malformed decoding and recovery."""
    graph = {"left": "1", "right": "1", "adj": [["0"]]}
    good = candidate(1, [(0, 0)])
    return [{"id": "smoke-accept", "input": graph, "candidate": good},
            {"id": "smoke-post", "input": graph, "candidate": candidate(0, [])},
            {"id": "smoke-pre", "input": {**graph, "right": "0"}, "candidate": good},
            {"id": "smoke-malformed", "input": graph,
             "candidate": {"size": "invalid", "witness": []}},
            {"id": "smoke-after-malformed", "input": graph, "candidate": good},
            {"id": "smoke-ambient", "input": graph, "candidate": good}]


def generate(seed=236):
    """Yield eighty inputs with bounded subset searches and targeted certificate failures."""
    high = 2**64 - 1
    inputs = [(0, 0, [], "empty"), (0, 4, [], "empty-left"),
              (3, 0, [[], [], []], "empty-right"), (1, 1, [[0]], "single-edge"),
              (2, 2, [[0, 1], [0, 1]], "complete-two"),
              (3, 3, [[0, 1], [0], [1, 2]], "augmenting-path"),
              (3, 3, [[0], [0], [0]], "shared-right"),
              (2, 3, [[0, 1, 2], []], "shared-left"),
              (3, 3, [[0, 0], [], [2, 2]], "duplicate-adjacency"),
              (5, 5, [[0], [1], [2], [3], [4]], "diagonal-five"),
              (1000, 0, [[] for _ in range(1000)], "left-limit"),
              (0, 1000, [], "right-limit"),
              (1, 1, [], "row-count-short"), (0, 1, [[]], "row-count-long"),
              (1, 1, [[1]], "neighbor-limit"), (1, 0, [[0]], "neighbor-zero-right"),
              (1001, 0, [[] for _ in range(1001)], "left-limit-plus-one"),
              (0, 1001, [], "right-limit-plus-one"),
              (1, 1, [[high]], "neighbor-usize-last"),
              (1, 1, [[high + 1]], "neighbor-machine-bound"),
              (0, high + 1, [], "metadata-machine-bound")]
    rng = random.Random(seed)
    for index in range(59):
        left, right = rng.randrange(1, 6), rng.randrange(1, 6)
        edge_pool = [(u, v) for u in range(left) for v in range(right)]
        chosen = rng.sample(edge_pool, rng.randrange(min(8, len(edge_pool)) + 1))
        adj = [[v for u2, v in chosen if u == u2] for u in range(left)]
        tag = "generated"
        if index % 10 == 0:
            adj[rng.randrange(left)].append(right)
            tag = "generated-neighbor-pre"
        elif index % 10 == 1:
            adj.append([])
            tag = "generated-row-count-pre"
        elif index % 10 == 2 and chosen:
            u, v = chosen[0]
            adj[u].append(v)
            tag = "generated-duplicate-edge"
        inputs.append((left, right, adj, tag))
    for index, (left, right, adj, tag) in enumerate(inputs):
        valid = valid_input(left, right, adj)
        matches = matchings(left, adj) if valid else [[]]
        maximum = max(map(len, matches))
        best = [m for m in matches if len(m) == maximum]
        choices = [(candidate(maximum, m), "correct-witness") for m in best[:3]]
        choices.extend([(candidate(maximum + 1, best[0]), "witness-cardinality"),
                        (candidate(maximum + 1, [(left, right)]), "witness-invalid-edge"),
                        (candidate(maximum + 1, [(-1, -1)]), "witness-negative-edge"),
                        (candidate(maximum + 1, [(0, 0), (0, 1)]), "witness-shared-left"),
                        (candidate(maximum + 1, [(0, 0), (1, 0)]), "witness-shared-right"),
                        (candidate(high + 1, []), "result-machine-bound")])
        if maximum:
            smaller = next(m for m in matches if len(m) == maximum - 1)
            choices.append((candidate(maximum - 1, smaller), "universal-upper-bound"))
        unique = {}
        for value, label in choices:
            unique.setdefault(json.dumps(value), (value, []))[1].append(label)
        for number, (value, labels) in enumerate(unique.values()):
            accepted = int(value["size"]) == maximum
            yield {"schema": 1, "problem": "max_matching", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"left": str(left), "right": str(right),
                             "adj": [[str(v) for v in row] for row in adj]},
                   "candidate": value, "correct": candidate(maximum, best[0]),
                   "expected_pre": valid, "expected_post": accepted,
                   "tags": [tag, *labels, "correct" if accepted else "wrong"]}
    yield from supplied_matching_cases(seed, len(inputs))


def supplied_matching_cases(seed, first_index):
    """Isolate each supplied matching obligation independently of scalar maximality."""
    graph = {"left": "2", "right": "2", "adj": [["0", "1"], ["0", "1"]]}
    options = [(2, [(0, 0), (1, 1)], None), (1, [(0, 0)], None),
               (1, [(2, 2)], "valid_edges"), (2, [(0, 0), (0, 1)], "left_disjoint"),
               (2, [(0, 0), (1, 0)], "right_disjoint"), (2, [(0, 0)], "cardinality")]
    allowed = {(u, int(v)) for u, row in enumerate(graph["adj"]) for v in row}
    for index, (size, witness, target) in enumerate(options, first_index):
        pairs = set(witness)
        checks = {"valid_edges": pairs <= allowed,
                  "left_disjoint": len({u for u, _ in pairs}) == len(pairs),
                  "right_disjoint": len({v for _, v in pairs}) == len(pairs),
                  "cardinality": len(pairs) == size}
        if target and [name for name, value in checks.items() if not value] != [target]:
            raise ValueError("matching certificate does not isolate " + target)
        yield {"schema": 1, "problem": "max_matching", "id": f"i{index:03d}-certificate",
               "input_index": index, "seed": seed, "input": graph,
               "candidate": candidate(size, witness), "correct": candidate(2, [(0, 0), (1, 1)]),
               "certificate": True, "certificate_checks": checks,
               "expected_pre": True, "expected_post": all(checks.values()),
               **({"control_target": "max_matching." + target} if target else {}),
               "tags": ["supplied-matching", target or "valid", "scalar-independent"]}


def machine_bounds(case, bounds):
    """List metadata, neighbor, row-length and scalar-result representation exclusions."""
    graph = case["input"]
    fields = [("input.left", int(graph["left"]), "Usize"),
              ("input.right", int(graph["right"]), "Usize"),
              ("input.adj.length", len(graph["adj"]), "Count"),
              ("candidate.size", int(case["candidate"]["size"]), "Usize")]
    for u, row in enumerate(graph["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Usize"))
        fields.extend((f"input.adj[{u}][{i}]", int(v), "Usize") for i, v in enumerate(row))
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame graph rows, the scalar and a mathematical-integer matching certificate."""
    lines = []
    for case in cases:
        graph, value = case["input"], case["candidate"]
        lines.extend([case["id"], "certificate" if case.get("certificate") else "scalar",
                      case.get("control_target", "-"),
                      graph["left"], graph["right"], str(len(graph["adj"]))])
        for row in graph["adj"]:
            lines.extend([str(len(row)), *row])
        lines.extend([value["size"], str(len(value["witness"]))])
        for u, v in value["witness"]:
            lines.extend([u, v])
    return "\n".join(lines) + ("\n" if lines else "")

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
