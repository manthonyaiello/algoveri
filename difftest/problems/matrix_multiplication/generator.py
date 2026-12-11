"""Generate rectangular matrix products and candidates targeting each contract clause."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat cells map to Verus U64; candidate cells above U64'Last "
                      "are listed as machine-bound exclusions. List positions map to "
                      "one-based SPARKlib vector indices. Inputs have dimensions 1..10 "
                      "and cells 0..100. Each precondition conjunct has a distinct "
                      "near-miss input; coupled failures are recorded per case.",
    "control": "The weakened control retains the original input predicate and exact "
               "output dimensions, dropping only the dot-product cell equalities.",
}


def strings(matrix):
    """Preserve natural cells as decimal strings in JSON."""
    return [[str(value) for value in row] for row in matrix]


def product(a, b):
    """Compute the unique product independently with Python natural arithmetic."""
    return [[sum(x * b[k][j] for k, x in enumerate(row))
             for j in range(len(b[0]))] for row in a]


def pre_misses():
    """Target each conjunct with a distinct input and preserve dimension compatibility."""
    return [([], [], "a-nonempty"),
            ([[1]] * 11, [[1]], "a-row-limit"),
            ([[1], []], [[1]], "a-row-nonempty"),
            ([[1], [1] * 11], [[1]], "a-column-limit"),
            ([[1], [1, 1]], [[1]], "a-rectangular"),
            ([[101]], [[1]], "a-value-bound"),
            ([[1]], [[101]], "b-value-bound"),
            ([[]], [], "b-nonempty"),
            ([[1] * 11], [[1]] * 11, "b-row-limit"),
            ([[1]], [[]], "b-row-nonempty"),
            ([[1]], [[1] * 11], "b-column-limit"),
            ([[1, 1]], [[1], [1, 1]], "b-rectangular"),
            ([[1, 1]], [[1]], "compatible-dimensions"),
            ([[2**64]], [[1]], "a-machine-bound"),
            ([[1]], [[2**64]], "b-machine-bound")]


def pre_conjuncts(a, b):
    """Evaluate each original conjunct independently for near-miss coverage auditing."""
    return {"a-nonempty": len(a) > 0,
            "a-row-limit": len(a) <= 10,
            "a-row-nonempty": all(len(row) > 0 for row in a),
            "a-column-limit": all(len(row) <= 10 for row in a),
            "a-rectangular": len({len(row) for row in a}) <= 1,
            "a-value-bound": all(value <= 100 for row in a for value in row),
            "b-value-bound": all(value <= 100 for row in b for value in row),
            "b-nonempty": len(b) > 0,
            "b-row-limit": len(b) <= 10,
            "b-row-nonempty": all(len(row) > 0 for row in b),
            "b-column-limit": all(len(row) <= 10 for row in b),
            "b-rectangular": len({len(row) for row in b}) <= 1,
            "compatible-dimensions": len(a[0] if a else []) == len(b)}


def smoke_cases():
    """Exercise acceptance, both contract failures and malformed-cell recovery."""
    valid = {"a": [["2"]], "b": [["3"]]}
    correct = [["6"]]
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": [["7"]]},
            {"id": "smoke-pre", "input": {"a": [["101"]], "b": [["3"]]},
             "candidate": [["303"]]},
            {"id": "smoke-malformed", "input": valid, "candidate": [["invalid"]]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=186):
    """Yield eighty valid inputs plus conjunct-targeted and machine-bound near-misses."""
    fixtures = [([[0]], [[0]]), ([[1]], [[1]]), ([[100]], [[100]]),
                ([[2, 3]], [[4], [5]]), ([[1], [2]], [[3, 4]]),
                ([[1, 0], [0, 1]], [[7, 8], [9, 10]]),
                ([[100] * 10 for _ in range(10)], [[100] * 10 for _ in range(10)]),
                ([[0] * 10], [[100] * 10 for _ in range(10)]),
                ([[100] for _ in range(10)], [[0] * 10]),
                ([[1, 2, 3]], [[4, 5], [6, 7], [8, 9]]),
                ([[0, 100], [100, 0]], [[100, 0], [0, 100]]),
                ([[1] * 10], [[1] for _ in range(10)]),
                ([[1] for _ in range(10)], [[1]]),
                ([[100]], [[100] * 10]),
                ([[0, 1, 0]], [[0], [100], [0]]),
                ([[1, 1], [1, 1]], [[1, 1], [1, 1]])]
    rng = random.Random(seed)
    inputs = [(a, b, "fixture") for a, b in fixtures]
    for _ in range(64):
        rows, inner, cols = (rng.randint(1, 4) for _ in range(3))
        a = [[rng.choice([0, 1, 100, rng.randrange(101)]) for _ in range(inner)]
             for _ in range(rows)]
        b = [[rng.choice([0, 1, 100, rng.randrange(101)]) for _ in range(cols)]
             for _ in range(inner)]
        inputs.append((a, b, "generated"))
    for index, (a, b, origin) in enumerate(inputs):
        correct = product(a, b)
        changed = copy.deepcopy(correct)
        changed[-1][-1] += 1
        short = copy.deepcopy(correct)
        short[-1] = short[-1][:-1]
        wide = copy.deepcopy(correct)
        wide[-1].append(0)
        large = copy.deepcopy(correct)
        large[0][0] = 2**64
        candidates = [(correct, "correct"), (correct[:-1], "missing-row"),
                      (correct + [correct[0]], "extra-row"), (short, "short-row"),
                      (wide, "wide-row"), (changed, "wrong-cell"),
                      (large, "candidate-machine-bound")]
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(json.dumps(candidate), (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            yield {"schema": 1, "problem": "matrix_multiplication",
                   "id": f"i{index:03d}-c{number}", "input_index": index,
                   "seed": seed, "input": {"a": strings(a), "b": strings(b)},
                   "candidate": strings(candidate), "correct": strings(correct),
                   "tags": [origin, *tags]}
    for offset, (a, b, tag) in enumerate(pre_misses()):
        yield {"schema": 1, "problem": "matrix_multiplication",
               "id": f"pre-{offset:02d}", "input_index": len(inputs) + offset,
               "seed": seed, "input": {"a": strings(a), "b": strings(b)},
               "candidate": [[] for _ in a], "correct": [], "expected_pre": False,
               "failed_conjuncts": [name for name, holds in pre_conjuncts(a, b).items()
                                    if not holds],
               "tags": ["pre-near-miss", tag]}


def matrix_fields(matrix, path):
    """Associate each cell with its precise JSON location and machine scalar type."""
    for i, row in enumerate(matrix):
        for j, value in enumerate(row):
            yield f"{path}[{i}][{j}]", int(value), "U64"


def machine_bounds(case, bounds):
    """List every input or candidate cell excluded by the compiled U64 range."""
    fields = [*matrix_fields(case["input"]["a"], "input.a"),
              *matrix_fields(case["input"]["b"], "input.b"),
              *matrix_fields(case["candidate"], "candidate")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_matrix(matrix):
    """Frame row counts, individual widths and cells, preserving ragged candidates."""
    return [str(len(matrix)), *[value for row in matrix for value in [str(len(row)), *row]]]


def encode_spark(cases):
    """Frame each input and candidate independently for the native judge."""
    lines = []
    for case in cases:
        lines.extend([case["id"], *wire_matrix(case["input"]["a"]),
                      *wire_matrix(case["input"]["b"]), *wire_matrix(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
