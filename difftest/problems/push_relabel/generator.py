"""Generate small capacity graphs and candidate maximum-flow values."""

import itertools
import random


DESCRIPTION = {
    "representation": "Adjacency lists preserve target order and repeated entries. "
                      "Lean Nat vertex indices map to Usize; Int capacities and results map to I64. "
                      "Finite flow tables assign bounded nonnegative amounts to vertex pairs "
                      "and zero elsewhere, retaining the original incoming and outgoing folds.\n\n"
                      "Genuine precondition disagreement: cases `i010-c1` through `i010-c5` use "
                      "adjacency `[[[1,1],[1,1]],[]]`, source 0 and sink 1. "
                      "The original [Lean well_formed, lines 13-17]"
                      "(../../../algoveri_data/push_relabel/lean_spec.lean#L13-L17) requires "
                      "`p1.1 = p2.1 → p1 = p2`, which accepts repeated identical edges. "
                      "The original [SPARK Well_Formed, lines 60-69]"
                      "(../../../algoveri_data/push_relabel/spark_spec.ada#L60-L69) requires "
                      "different targets whenever `I /= J`, rejecting these entries. "
                      "[Verus, lines 26-31]"
                      "(../../../algoveri_data/push_relabel/verus_spec.rs#L26-L31) and "
                      "[Dafny, lines 29-35]"
                      "(../../../algoveri_data/push_relabel/dafny_spec.dfy#L29-L35) both use "
                      "distinct storage indices and side with SPARK on this requirement. "
                      "Candidate 2 (`i010-c4`) has Lean `(pre=true, post=true)` and SPARK "
                      "`(pre=false, post=null)`; Lean's [outgoing fold, lines 34-39]"
                      "(../../../algoveri_data/push_relabel/lean_spec.lean#L34-L39) counts both copies. "
                      "This is reported as a genuine Lean-versus-SPARK disagreement; "
                      "neither specification was changed.",
    "control": "The weakened arm checks attainment by Witness_Flow but omits "
               "the universal Lemma_No_Larger_Flow checks, accepting feasible nonmaximum values.",
}


def graph(adj, s=0, t=1):
    """Serialize an adjacency graph with unbounded decimal scalar fields."""
    return {"adj": [[[str(v), str(c)] for v, c in row] for row in adj],
            "s": str(s), "t": str(t)}


def flow_values(adj, s, t):
    """Enumerate conserved flows independently using explicit integer matrices."""
    n = len(adj)
    capacities = {}
    for u, row in enumerate(adj):
        for v, c in row:
            capacities[u, v] = max(capacities.get((u, v), 0), c)
    edges = [(u, v, c) for (u, v), c in capacities.items()]
    values = set()
    for amounts in itertools.product(*(range(c + 1) for _, _, c in edges)):
        flow = {(u, v): amount for (u, v, _), amount in zip(edges, amounts)}
        outgoing = [sum(flow[u, v] for v, _ in row) for u, row in enumerate(adj)]
        incoming = [sum(flow.get((v, u), 0) for v in range(n)) for u in range(n)]
        if all(incoming[u] == outgoing[u] for u in range(n) if u not in (s, t)):
            values.add(outgoing[s] - incoming[s])
    return values


def smoke_cases():
    """Exercise acceptance, both contract rejections, malformed input and recovery."""
    good = graph([[(1, 1)], []])
    return [{"id": name, "input": value, "candidate": candidate}
            for name, value, candidate in [
                ("smoke-accept", good, "1"),
                ("smoke-post", good, "2"),
                ("smoke-pre", graph([[(1, 1)], []], 0, 0), "0"),
                ("smoke-malformed", good, "invalid"),
                ("smoke-after-malformed", good, "1"),
                ("smoke-ambient", good, "1")]]


def scalar_cases(seed=238):
    """Yield eighty inputs including each input-conjunct near miss and scalar bounds."""
    fixtures = [([[], []], 0, 1, "disconnected"),
                ([[(1, 1)], []], 0, 1, "single-edge"),
                ([[(1, 0)], []], 0, 1, "zero-capacity"),
                ([[(1, 2)], [(0, 2)]], 0, 1, "antiparallel"),
                ([[(0, 1), (1, 1)], [(1, 1)]], 0, 1, "self-loops"),
                ([[(1, 2)], [(2, 1)], []], 0, 2, "bottleneck"),
                ([[(1, 1), (2, 1)], [(2, 1)], []], 0, 2, "two-paths"),
                ([[], [(0, 2)]], 0, 1, "edge-into-source"),
                ([[(1, 1)], [(2, 1)], [(0, 1)]], 0, 2, "cycle"),
                ([[(2, 1), (1, 1)], [(0, 1)], []], 1, 2, "permuted-edges"),
                ([[(1, 1), (1, 1)], []], 0, 1, "duplicate-identical-edge")]
    inputs = [(adj, s, t, tag, True) for adj, s, t, tag in fixtures]
    rng = random.Random(seed)
    while len(inputs) < 64:
        n = rng.choice([2, 3])
        pairs = rng.sample(list(itertools.product(range(n), repeat=2)), rng.randrange(5))
        adj = [[] for _ in range(n)]
        for u, v in pairs:
            adj[u].append((v, rng.randrange(3)))
        s, t = rng.sample(range(n), 2)
        inputs.append((adj, s, t, "generated", True))
    invalid = [([[(2, 1)], []], 0, 1, "target-outside-graph"),
               ([[(1, 0), (1, 1)], []], 0, 1, "duplicate-target-distinct-capacities"),
               ([[]], 0, 1, "single-vertex"),
               ([[(1, -1)], []], 0, 1, "negative-capacity"),
               ([[(1, 100001)], []], 0, 1, "capacity-above-limit"),
               ([[] for _ in range(1001)], 0, 1, "size-above-limit"),
               ([[], []], 2, 1, "source-outside-graph"),
               ([[], []], 0, 2, "sink-outside-graph"),
               ([[], []], 0, 0, "equal-endpoints"),
               ([], 0, 1, "empty-graph"),
               ([[(1, -(2**63) - 1)], []], 0, 1, "capacity-below-i64"),
               ([[(1, 2**63)], []], 0, 1, "capacity-above-i64"),
               ([[(2**64, 1)], []], 0, 1, "target-above-usize"),
               ([[], []], 2**64, 1, "source-above-usize"),
               ([[], []], 0, 2**64, "sink-above-usize"),
               ([[(1, 100000)], []], 0, 0, "capacity-limit-invalid-endpoints")]
    inputs.extend((adj, s, t, tag, False) for adj, s, t, tag in invalid)
    for index, (adj, s, t, tag, accepted) in enumerate(inputs):
        values = flow_values(adj, s, t) if accepted else {0}
        correct = max(values)
        candidates = {correct, correct - 1, correct + 1, 0, -1, -(2**63) - 1, 2**63}
        candidates.add(min(values))
        for number, candidate in enumerate(sorted(candidates)):
            tags = [tag, "maximum" if candidate == correct else "wrong"]
            if candidate in values and candidate != correct:
                tags.append("attained-nonmaximum")
            if candidate not in values:
                tags.append("unattainable")
            yield {"schema": 1, "problem": "push_relabel", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": graph(adj, s, t),
                   "candidate": str(candidate), "correct": str(correct),
                   "expected_pre": accepted, "expected_post": candidate == correct,
                   "tags": tags}


def machine_bounds(case, bounds):
    """List all scalar representation exclusions using compiler-observed limits."""
    value = case["input"]
    fields = [("input.s", int(value["s"]), "Usize"),
              ("input.t", int(value["t"]), "Usize"),
              ("candidate", int(case["candidate"]), "I64")]
    for u, row in enumerate(value["adj"]):
        for i, (v, c) in enumerate(row):
            fields.extend([(f"input.adj[{u}][{i}][0]", int(v), "Usize"),
                           (f"input.adj[{u}][{i}][1]", int(c), "I64")])
    return [{"field": field, "value": str(number), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, number, kind in fields
            if not bounds[kind][0] <= number <= bounds[kind][1]]


def scalar_wire(cases):
    """Encode framed adjacency lists and one candidate per native invocation."""
    lines = []
    for case in cases:
        value = case["input"]
        lines.extend([case["id"], value["s"], value["t"], case["candidate"], str(len(value["adj"]))])
        for row in value["adj"]:
            lines.append(str(len(row)))
            for v, c in row:
                lines.extend([v, c])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_THEOREMS = ("DiffTest.certificate_equiv",)
"""Additional original-predicate equivalence root checked by the Lean auditor."""

DESCRIPTION["representation"] += (
    " Supplied-certificate modes additionally instantiate the original witness or competitor "
    "predicate, independently of the scalar existential. The README records conjunct dependencies."
)
DESCRIPTION["control"] += (
    " Supplied-certificate controls omit one named independent conjunct; "
    "each control_target must be caught separately."
)


def generate(seed=238):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 1,
         [["0", "1", "0"], ["0", "0", "1"], ["0", "0", "0"]], "witness", None),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 2,
         [["0", "2", "0"], ["0", "0", "2"], ["0", "0", "0"]], "witness", "capacity"),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 0,
         [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]], "witness", "edge_support"),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 1,
         [["0", "1", "0"], ["0", "0", "0"], ["0", "0", "0"]], "witness", "conservation"),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 0,
         [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "-1"]], "witness", "nonnegative"),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 0,
         [["0", "1", "0"], ["0", "0", "1"], ["0", "0", "0"]], "witness", "attainment"),
        ({"adj": [[["1", "1"]], [["2", "1"]], []], "s": "0", "t": "2"}, 0,
         [["0", "1", "0"], ["0", "0", "1"], ["0", "0", "0"]], "lemma", "upper_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        flow = [list(map(int, row)) for row in values]
        adj = [[(int(v), int(c)) for v, c in row] for row in data["adj"]]
        n, source, sink = len(adj), int(data["s"]), int(data["t"])
        incoming = [sum(flow[v][u] for v in range(n)) for u in range(n)]
        outgoing = [sum(flow[u][v] for v, _ in adj[u]) for u in range(n)]
        total = outgoing[source] - incoming[source]
        checks = {"edge_support": all(amount <= 0 or any(v == target for target, _ in adj[u])
                                      for u, row in enumerate(flow) for v, amount in enumerate(row)),
                  "capacity": all(amount <= 0 or not any(v == target for target, _ in adj[u])
                                  or any(v == target and amount <= cap for target, cap in adj[u])
                                  for u, row in enumerate(flow) for v, amount in enumerate(row)),
                  "conservation": all(incoming[u] == outgoing[u] for u in range(n) if u not in (source, sink)),
                  "nonnegative": all(amount >= 0 for row in flow for amount in row)}
        checks.update({"upper_bound": total <= candidate} if kind == "lemma"
                      else {"attainment": total == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "push_relabel",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "push_relabel." + target} if target else {}),
               "tags": ["supplied-certificate", kind, target or "diagnostic"]}


def encode_spark(cases):
    """Frame scalar cases separately from supplied-certificate comparisons."""
    lines = []
    for case in cases:
        if "certificate" not in case:
            framed = scalar_wire([case]).splitlines()
            lines.extend([framed[0], "scalar", *framed[1:]])
        else:
            data = case["input"]
            values = case["certificate"]
            lines.extend([case["id"], case.get("control_target", "certificate"),
                          case["certificate_kind"], case["candidate"]])
            lines.extend([data["s"], data["t"], str(len(data["adj"]))])
            for row in data["adj"]:
                lines.extend([str(len(row)), *(value for pair in row for value in pair)])
            lines.extend(value for row in values for value in row)
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 80
"""First input index included in certificate and boundary smokes."""
