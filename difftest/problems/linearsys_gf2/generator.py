"""Generate binary systems, ragged inputs and candidate assignments deterministically."""

import itertools
import json
import random


DESCRIPTION = {
    "representation": "Lean Nat entries map to Verus U64. Values above U64'Last "
                      "are listed as machine bounds. Ragged rows retain their lengths; "
                      "Lean getD supplies zeros at missing positions. Some outputs "
                      "retain arbitrary natural entries. None checks every binary "
                      "assignment through the original SPARK ghost lemma with assertions enabled."
                      "\n\n### Contract classification"
                      "\n\nRagged matrices are **(b) genuine Lean outliers**. "
                      "[Lean Pre](../../../algoveri_data/linearsys_gf2/lean_spec.lean#L7-L13) "
                      "checks the first row's width and each stored entry. "
                      "[Verus](../../../algoveri_data/linearsys_gf2/verus_spec.rs#L20-L25) "
                      "requires every row to have the same width, through its "
                      "[Pre](../../../algoveri_data/linearsys_gf2/verus_spec.rs#L84-L92). "
                      "[Dafny](../../../algoveri_data/linearsys_gf2/dafny_spec.dfy#L17-L23) "
                      "requires the same shape through its "
                      "[Pre](../../../algoveri_data/linearsys_gf2/dafny_spec.dfy#L83-L90). "
                      "[SPARK Pre](../../../algoveri_data/linearsys_gf2/spark_spec.ada#L74-L82) "
                      "uses its rectangular "
                      "[Is_Binary_Matrix](../../../algoveri_data/linearsys_gf2/spark_spec.ada#L27-L32). "
                      "The nested vectors preserve ragged rows; their lengths are representable, "
                      "so these Pre differences are contract disagreements. "
                      "For example, matrix=[[1,0],[]], b=[1,0], candidate=[1,0] "
                      "satisfies Lean Pre/Post and fails SPARK Pre."
                      "\n\nNonbinary successful outputs are **(b) genuine Lean outliers**. "
                      "[Lean is_solution](../../../algoveri_data/linearsys_gf2/lean_spec.lean#L16-L19) "
                      "checks length and equations over natural entries, and the "
                      "[some branch](../../../algoveri_data/linearsys_gf2/lean_spec.lean#L32-L36) "
                      "uses that predicate. "
                      "[Verus is_solution](../../../algoveri_data/linearsys_gf2/verus_spec.rs#L50-L56) "
                      "and its [Post](../../../algoveri_data/linearsys_gf2/verus_spec.rs#L93-L103), "
                      "and [Dafny is_solution](../../../algoveri_data/linearsys_gf2/dafny_spec.dfy#L44-L50) "
                      "and its [Post](../../../algoveri_data/linearsys_gf2/dafny_spec.dfy#L92-L97), "
                      "require binary entries. "
                      "[SPARK is_solution](../../../algoveri_data/linearsys_gf2/spark_spec.ada#L45-L54) "
                      "agrees with that majority. For matrix=[[0]], b=[0], candidate=[2], "
                      "both Pre decisions are true, Lean Post is true and SPARK Post is false. "
                      "The value 2 is representable as U64."
                      "\n\nValues above U64'Last are **(a) representation differences**, "
                      "recorded separately with their exact field paths and observed machine limits. "
                      "Precondition near misses exercise each original conjunct; their expected_pre "
                      "is false and comparison uses only Pre when Lean rejects. "
                      "The original contracts are preserved byte for byte.",
    "control": "The weakened variant checks only the original input predicate and "
               "returns each supplied candidate.",
}


def solution(matrix, b, x):
    """Evaluate length equality and default-zero dot products over natural outputs."""
    return (len(x) == len(matrix[0] if matrix else [])
            and all(sum(a * v for a, v in zip(row, x)) % 2 == rhs
                    for row, rhs in zip(matrix, b)))


def lean_pre(matrix, b):
    """Check all seven original input conjuncts, preserving ragged rows."""
    return (0 < len(matrix) <= 100 and 0 < len(matrix[0]) <= 100
            and len(matrix) == len(b)
            and all(v in (0, 1) for row in matrix for v in row)
            and all(v in (0, 1) for v in b))


def wire_vector(values):
    """Convert vector entries to exact decimal strings."""
    return [str(v) for v in values]


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed entries and recovery."""
    valid = {"matrix": [["1"]], "b": ["1"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": ["1"]},
            {"id": "smoke-post", "input": valid, "candidate": ["0"]},
            {"id": "smoke-pre", "input": {"matrix": [["2"]], "b": ["1"]},
             "candidate": ["1"]},
            {"id": "smoke-malformed", "input": valid, "candidate": ["invalid"]},
            {"id": "smoke-after-malformed", "input": valid, "candidate": ["1"]},
            {"id": "smoke-ambient", "input": valid, "candidate": ["1"]}]


def inputs(seed, include_pre_near_misses):
    """Yield eighty valid systems and optionally one near miss per precondition clause."""
    fixtures = [([[0]], [0]), ([[0]], [1]), ([[1]], [0]), ([[1]], [1]),
                ([[1, 0], [0, 1]], [0, 1]), ([[1], [1]], [0, 1]),
                ([[1, 1], [1, 1]], [1, 1]), ([[0, 0], [0, 0]], [0, 1]),
                ([[1, 0], []], [1, 0]), ([[1], [0, 1]], [1, 0]),
                ([[0, 1], [1]], [1, 1]), ([[0], []], [0, 1]),
                ([[1]] * 100, [1] * 100), ([[0] * 100], [0]),
                ([[1, 0, 0, 0, 0, 1]], [1]), ([[0, 0, 0, 0, 0, 0]], [0])]
    for matrix, b in fixtures:
        yield matrix, b, "fixture"
    rng = random.Random(seed)
    for number in range(64):
        rows, width = rng.randint(1, 4), rng.randint(1, 5)
        matrix = [[rng.randrange(2) for _ in range(width)] for _ in range(rows)]
        if number % 4 == 0 and rows > 1:
            matrix[-1] = [rng.randrange(2) for _ in range(rng.randrange(width + 2))]
        b = [rng.randrange(2) for _ in range(rows)]
        yield matrix, b, "generated"
    if include_pre_near_misses:
        yield [], [], "empty-matrix"
        yield [[]], [0], "empty-first-row"
        yield [[1]], [], "rhs-length"
        yield [[0]] * 101, [0] * 101, "row-limit"
        yield [[0] * 101], [0], "column-limit"
        yield [[2]], [0], "matrix-entry"
        yield [[0]], [2], "rhs-entry"
        yield [[2**64]], [0], "matrix-entry-above-u64"
        yield [[0]], [2**64], "rhs-entry-above-u64"


def generate(seed=189, include_pre_near_misses=True):
    """Yield several valid assignments and targeted wrong candidates for each system."""
    for index, (matrix, b, origin) in enumerate(inputs(seed, include_pre_near_misses)):
        valid_pre = lean_pre(matrix, b)
        width = len(matrix[0]) if matrix else 0
        assignments = ([list(x) for x in itertools.product(range(2), repeat=width)]
                       if width <= 6 else [[0] * width])
        solutions = [x for x in assignments if solution(matrix, b, x)] if valid_pre else []
        correct = solutions[0] if solutions else None
        candidates = [(x, "binary-solution") for x in solutions[:3]]
        if correct is not None:
            candidates.extend([([v + 2 for v in correct], "nonbinary-solution"),
                               ([v + 2**64 for v in correct], "above-u64-solution")])
            flipped = list(correct)
            flipped[0] ^= 1
            candidates.append((flipped, "flipped-bit"))
        if width <= 6:
            candidates.append((None, "none"))
            wrong = next((x for x in assignments if not solution(matrix, b, x)), None)
            if wrong is not None:
                candidates.append((wrong, "equation-mismatch"))
        candidates.extend([([], "short-length"), ([0] * (width + 1), "long-length"),
                           ([2] * width, "nonbinary-even"), ([3] * width, "nonbinary-odd"),
                           ([2**64 - 1] * width, "u64-last"),
                           ([2**64] * width, "above-u64")])
        unique = {}
        for candidate, tag in candidates:
            key = json.dumps(candidate)
            unique.setdefault(key, (candidate, []))[1].append(tag)
        for number, (candidate, tags) in enumerate(unique.values()):
            accepted = (solution(matrix, b, candidate) if candidate is not None else not solutions)
            yield {"schema": 1, "problem": "linearsys_gf2", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"matrix": [wire_vector(row) for row in matrix], "b": wire_vector(b)},
                   "candidate": None if candidate is None else wire_vector(candidate),
                   "correct": None if correct is None else wire_vector(correct),
                   **({"expected_pre": False} if not valid_pre else {}),
                   "expected_post": accepted if valid_pre else False,
                   "tags": [origin, *tags, "correct" if valid_pre and accepted else "wrong"]}


def machine_bounds(case, bounds):
    """List U64 representation exclusions for every matrix, RHS and output entry."""
    fields = [(f"input.matrix[{i}][{j}]", v) for i, row in enumerate(case["input"]["matrix"])
              for j, v in enumerate(row)]
    fields += [(f"input.b[{i}]", v) for i, v in enumerate(case["input"]["b"])]
    fields += [(f"candidate[{i}]", v) for i, v in enumerate(case["candidate"] or [])]
    return [{"field": field, "value": value, "type": "U64",
             "first": str(bounds["U64"][0]), "last": str(bounds["U64"][1])}
            for field, value in fields if not bounds["U64"][0] <= int(value) <= bounds["U64"][1]]


def encode_spark(cases):
    """Frame matrices with each row length and distinguish None from an empty vector."""
    lines = []
    for case in cases:
        lines.extend([case["id"], str(len(case["input"]["matrix"]))])
        for row in case["input"]["matrix"]:
            lines.extend([str(len(row)), *row])
        b, candidate = case["input"]["b"], case["candidate"]
        lines.extend([str(len(b)), *b, "none" if candidate is None else "some"])
        if candidate is not None:
            lines.extend([str(len(candidate)), *candidate])
    return "\n".join(lines) + ("\n" if lines else "")
