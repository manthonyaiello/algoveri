"""Generate bounded flow graphs, predicate near misses, and scalar candidates."""

import itertools
import random


DESCRIPTION = {
    "representation": "Adjacency arrays retain order and identical repeated edges. "
    "Lean Nat vertex labels map to Usize (unsigned 64-bit); capacities and result "
    "map from Int to I64. Array lengths use Natural. Bounds are listed separately. "
    "Finite flows assign each stored coordinate a value from zero through its capacity; "
    "all other coordinates are zero. Both judges preserve the original flow folds.\n\n"
    "Identical repeated edges cause the precondition disagreements. The Lean uniqueness "
    "clause at [lean_spec.lean:17](../../../algoveri_data/edmond_karp/lean_spec.lean#L17) "
    "requires same-target pairs to be equal, permitting repeated copies of an identical "
    "pair. SPARK Well_Formed at "
    "[spark_spec.ada:65-69](../../../algoveri_data/edmond_karp/spark_spec.ada#L65-L69), "
    "Dafny at [dafny_spec.dfy:32-35](../../../algoveri_data/edmond_karp/dafny_spec.dfy#L32-L35), "
    "and Verus at [verus_spec.rs:26-31](../../../algoveri_data/edmond_karp/verus_spec.rs#L26-L31) "
    "require distinct storage positions to have distinct targets. Consequently, the "
    "identical-duplicate and duplicate-conservation fixtures pass Lean Pre and fail "
    "SPARK Pre. For example, adjacency [[[1,1],[1,1]],[]], source 0, sink 1, and "
    "candidate 2 give Lean (pre=true, post=true) and SPARK (pre=false, post=null). "
    "These values fit the machine types; the difference is in the input predicates.",
    "control": "The weakened control keeps the original input predicate and Witness_Flow "
    "attainment contract, omitting calls to the maximality lemma. A smaller attainable "
    "flow value exposes the weakening.",
}


def input_value(adj, s=0, t=1):
    """Serialize a capacity graph and its designated endpoints."""
    return {"adj": [[[str(v), str(c)] for v, c in row] for row in adj],
            "s": str(s), "t": str(t)}


def maximum(adj, s, t):
    """Enumerate feasible assignments using the originals' exact incoming and outgoing sums."""
    coordinates = {(u, v): c for u, row in enumerate(adj) for v, c in row}
    if len(adj) == 2:
        return sum(c * max(0, sum(v == target for v, _ in adj[s]) - (s == target))
                   for (u, target), c in coordinates.items() if u == s)
    best = 0
    for values in itertools.product(*(range(c + 1) for c in coordinates.values())):
        flow = dict(zip(coordinates, values))
        incoming = [sum(flow.get((v, u), 0) for v in range(len(adj))) for u in range(len(adj))]
        outgoing = [sum(flow.get((u, v), 0) for v, _ in row) for u, row in enumerate(adj)]
        if all(incoming[u] == outgoing[u] for u in range(len(adj)) if u not in (s, t)):
            best = max(best, outgoing[s] - incoming[s])
    return best


def smoke_cases():
    """Exercise attained maximum, unattainable value, rejected input, and decoding recovery."""
    valid = input_value([[(1, 1)], []])
    return [{"id": name, "input": source, "candidate": candidate}
            for name, source, candidate in [
                ("smoke-accept", valid, "1"), ("smoke-post", valid, "-1"),
                ("smoke-pre", input_value([[(1, -1)], []]), "0"),
                ("smoke-malformed", valid, "invalid"),
                ("smoke-after-malformed", valid, "1"), ("smoke-ambient", valid, "1")]]


def scalar_cases(seed=237):
    """Yield eighty inputs with a deterministic mix of graphs and conjunct-specific near misses."""
    fixtures = [
        ([[], []], 0, 1, True, "disconnected"),
        ([[(1, 0)], []], 0, 1, True, "zero-capacity"),
        ([[(1, 2)], []], 0, 1, True, "direct"),
        ([[(0, 2), (1, 1)], [(0, 1)]], 0, 1, True, "self-loop-reverse"),
        ([[(1, 1)], [(2, 1)], []], 0, 2, True, "conservation"),
        ([[(1, 2), (2, 1)], [(2, 1)], []], 0, 2, True, "bottleneck"),
        ([[(1, 1), (1, 1)], []], 0, 1, True, "identical-duplicate"),
        ([[(1, 1), (1, 1)], [(2, 2)], []], 0, 2, True, "duplicate-conservation"),
        ([[(1, 100000)], []], 0, 1, True, "capacity-upper-endpoint"),
        ([[(1, 1)], []], 1, 0, True, "reversed-endpoints"),
        ([[(2, 1)], []], 0, 1, False, "target-outside"),
        ([[(1, 0), (1, 1)], []], 0, 1, False, "conflicting-duplicate"),
        ([[(1, -1)], []], 0, 1, False, "negative-capacity"),
        ([[(1, 100001)], []], 0, 1, False, "capacity-above-limit"),
        ([[], []], 2, 1, False, "source-outside"),
        ([[], []], 0, 2, False, "sink-outside"),
        ([[], []], 0, 0, False, "equal-endpoints"),
        ([[] for _ in range(1001)], 0, 1, False, "size-above-limit"),
        ([[(1, 2**63)] , []], 0, 1, False, "capacity-above-i64"),
        ([[(1, -(2**63) - 1)], []], 0, 1, False, "capacity-below-i64"),
        ([[(2**64, 0)], []], 0, 1, False, "target-above-usize"),
        ([[], []], 2**64, 1, False, "source-above-usize"),
        ([[], []], 0, 2**64, False, "sink-above-usize"),
        ([[], [], []], 0, 2, True, "isolated-vertex"),
    ]
    rng = random.Random(seed)
    while len(fixtures) < 80:
        n = rng.choice([2, 3])
        pairs = rng.sample([(u, v) for u in range(n) for v in range(n)], rng.randrange(5))
        adj = [[] for _ in range(n)]
        for u, v in pairs:
            adj[u].append((v, rng.randrange(3)))
        s, t = rng.sample(range(n), 2)
        fixtures.append((adj, s, t, True, "generated"))
    for index, (adj, s, t, accepted, tag) in enumerate(fixtures):
        correct = maximum(adj, s, t) if accepted else 0
        candidates = [correct, correct - 1, correct + 1, 0, -1]
        if index == 0:
            candidates += [2**63 - 1, -(2**63), 2**63, -(2**63) - 1]
        for number, candidate in enumerate(dict.fromkeys(candidates)):
            yield {"schema": 1, "problem": "edmond_karp", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": input_value(adj, s, t),
                   "candidate": str(candidate), "correct": str(correct), "expected_pre": accepted,
                   "tags": [tag, "maximum" if candidate == correct else
                            "attainment-or-maximality-near-miss"]}


def machine_bounds(case, bounds):
    """Report every scalar and storage length excluded by the observed native types."""
    source = case["input"]
    fields = [("input.s", int(source["s"]), "Usize"),
              ("input.t", int(source["t"]), "Usize"),
              ("input.adj.length", len(source["adj"]), "Natural"),
              ("candidate", int(case["candidate"]), "I64")]
    for u, row in enumerate(source["adj"]):
        fields.append((f"input.adj[{u}].length", len(row), "Natural"))
        for i, (v, c) in enumerate(row):
            fields += [(f"input.adj[{u}][{i}][0]", int(v), "Usize"),
                       (f"input.adj[{u}][{i}][1]", int(c), "I64")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def scalar_wire(cases):
    """Frame endpoints, adjacency rows, and the scalar candidate for one native invocation."""
    lines = []
    for case in cases:
        source = case["input"]
        lines += [case["id"], source["s"], source["t"], case["candidate"], str(len(source["adj"]))]
        for row in source["adj"]:
            lines.append(str(len(row)))
            for v, c in row:
                lines += [v, c]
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


def generate(seed=237):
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
        yield {"schema": 1, "problem": "edmond_karp",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "edmond_karp." + target} if target else {}),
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
