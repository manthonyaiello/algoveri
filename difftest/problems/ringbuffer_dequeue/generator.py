"""Generate abstract ring buffers, circular layouts and dequeue candidates."""

import copy
import json
import random


DESCRIPTION = {
    "representation": "Lean Int specializes generic elements to Interfaces.Integer_32. "
                      "Capacity, head and logical length map to Unsigned_64. "
                      "The adapter places the logical view into zero-filled backing storage "
                      "at the chosen circular head; storage length equals capacity. "
                      "Out-of-range elements and metadata are machine-bound exclusions.\n\n"
                      "For seed 199, the 120 disagreements comprise 109 capacity-preservation "
                      "Post cases from Lean's additional capacity equality (the Verus and Dafny "
                      "dequeue specifications lack this clause), plus 11 Pre cases from one "
                      "input with Head = Capacity. Lean's head-free model cannot express this "
                      "physical validity violation; SPARK's and Verus's validity rules require "
                      "Head < Capacity and reject that input.",
    "control": "The weakened SPARK control keeps input validity/nonemptiness, output "
               "validity and suffix length, dropping returned-value and pointwise suffix equality.",
}


def buffer(capacity, view, head=0):
    """Describe an abstract buffer and a chosen physical head with decimal scalars."""
    return {"capacity": str(capacity), "view": [str(value) for value in view], "head": str(head)}


def candidate(capacity, view, value, head=0):
    """Describe the returned element and complete candidate buffer state."""
    return {**buffer(capacity, view, head), "value": str(value)}


def valid(state):
    """Check precisely the original Lean buffer validity predicate."""
    return int(state["capacity"]) > 0 and len(state["view"]) <= int(state["capacity"])


def accepted(initial, result):
    """Compute an independent oracle for the original abstract postcondition."""
    return (valid(result) and result["capacity"] == initial["capacity"]
            and initial["view"] == [result["value"], *result["view"]])


def smoke_cases():
    """Exercise Pre/Post rejection, decoding failure and recovery on a wrapped input."""
    initial = buffer(3, [4, 7], 2)
    correct = candidate(3, [7], 4, 0)
    return [{"id": "smoke-accept", "input": initial, "candidate": correct},
            {"id": "smoke-post", "input": initial, "candidate": candidate(3, [7], 5)},
            {"id": "smoke-pre", "input": buffer(3, [], 2), "candidate": correct},
            {"id": "smoke-malformed", "input": initial,
             "candidate": candidate(3, [7], "invalid")},
            {"id": "smoke-after-malformed", "input": initial, "candidate": correct},
            {"id": "smoke-ambient", "input": initial, "candidate": correct}]


def generate(seed=199, include_pre_near_misses=True):
    """Yield seeded buffers and candidates across abstract and physical preconditions."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [(1, [0], 0), (1, [low], 0), (1, [high], 0),
                (2, [1, 2], 1), (3, [1, 2, 3], 2), (4, [9, 9, 9], 3),
                (5, [0], 4), (5, [low, high, 0], 4),
                (3, [low - 1], 2), (3, [high + 1], 1),
                (4, [0, low - 1], 3), (4, [0, high + 1], 3),
                (8, list(range(8)), 7), (8, list(reversed(range(7))), 2),
                (2**64, [0], 0), (3, [-1, 0, 1], 0)]
    rng = random.Random(seed)
    inputs = [(buffer(capacity, view, head), "fixture")
              for capacity, view, head in fixtures]
    for _ in range(48):
        capacity = rng.randrange(1, 9)
        view = [rng.choice([low, high, rng.randrange(-8, 9)])
                for _ in range(rng.randrange(1, capacity + 1))]
        inputs.append((buffer(capacity, view, rng.randrange(capacity)), "generated"))
    if include_pre_near_misses:
        inputs.extend([(buffer(0, []), "pre-capacity-positive"),
                       (buffer(2, [1, 2, 3], 1), "pre-length-capacity"),
                       (buffer(3, [], 2), "pre-nonempty"),
                       (buffer(3, [1, 2], 3), "pre-head-capacity")])
    for index, (initial, origin) in enumerate(inputs):
        capacity, head = int(initial["capacity"]), int(initial["head"])
        view = initial["view"]
        value = view[0] if view else "0"
        suffix = view[1:]
        correct = candidate(capacity, suffix, value, (head + 1) % capacity if capacity else 0)
        variants = [(correct, "correct-advance"),
                    (candidate(capacity, suffix, value), "correct-head-zero"),
                    (candidate(capacity, suffix, value, max(0, capacity - 1)), "correct-head-last"),
                    (candidate(capacity, suffix, int(value) + 1), "wrong-return-value"),
                    (candidate(capacity + 1, suffix, value), "changed-capacity-grow"),
                    (candidate(0, suffix, value), "invalid-output-capacity"),
                    (candidate(capacity, [*suffix, "13"], value), "wrong-length-extra"),
                    (candidate(capacity, ["0"] * (capacity + 1), value), "invalid-output-length")
                    ] if capacity < 100 else [(correct, "correct-advance")]
        if 1 < capacity < 100 and len(suffix) <= capacity - 1:
            variants.append((candidate(capacity - 1, suffix, value), "changed-capacity-shrink"))
        if suffix and capacity < 100:
            variants.extend([(candidate(capacity, suffix[:-1], value), "wrong-length-missing"),
                             (candidate(capacity, [str(int(suffix[0]) + 1), *suffix[1:]], value),
                              "wrong-suffix-element")])
            if suffix != list(reversed(suffix)):
                variants.append((candidate(capacity, list(reversed(suffix)), value), "wrong-suffix-order"))
        if index == 0:
            variants.extend([(candidate(capacity, suffix, low - 1), "candidate-below-int32"),
                             (candidate(capacity, suffix, high + 1), "candidate-above-int32"),
                             (candidate(2**64, suffix, value), "candidate-above-usize"),
                             (candidate(capacity, [str(high + 1)], value), "candidate-view-above-int32")])
        unique = {}
        for result, tag in variants:
            key = json.dumps(result, sort_keys=True)
            unique.setdefault(key, (result, []))[1].append(tag)
        for number, (result, tags) in enumerate(unique.values()):
            expected = accepted(initial, result)
            yield {"schema": 1, "problem": "ringbuffer_dequeue", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed, "input": copy.deepcopy(initial),
                   "candidate": result, "correct": correct,
                   "expected_pre": valid(initial) and bool(initial["view"]),
                   "expected_post": expected,
                   "tags": [origin, *tags, "correct" if expected else "wrong"]}


def scalar_fields(state, path):
    """Associate logical elements and circular metadata with their machine scalar types."""
    yield path + ".capacity", int(state["capacity"]), "Usize"
    yield path + ".head", int(state["head"]), "Usize"
    yield path + ".length", len(state["view"]), "Usize"
    for index, value in enumerate(state["view"]):
        yield f"{path}.view[{index}]", int(value), "Int32"


def machine_bounds(case, bounds):
    """List every out-of-range input/output element and metadata field."""
    fields = [*scalar_fields(case["input"], "input"),
              *scalar_fields(case["candidate"], "candidate"),
              ("candidate.value", int(case["candidate"]["value"]), "Int32")]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def wire_buffer(state):
    """Materialize a circular backing array while retaining invalid length metadata."""
    capacity, head = int(state["capacity"]), int(state["head"])
    data = ["0"] * capacity
    if capacity:
        for index, value in enumerate(state["view"]):
            data[(head + index) % capacity] = value
    return [state["capacity"], state["head"], str(len(state["view"])), str(len(data)), *data]


def encode_spark(cases):
    """Frame the candidate value followed by input and candidate physical buffers."""
    lines = []
    for case in cases:
        lines.extend([case["id"], case["candidate"]["value"],
                      *wire_buffer(case["input"]), *wire_buffer(case["candidate"])])
    return "\n".join(lines) + ("\n" if lines else "")
