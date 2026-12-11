"""Generate deterministic FIFO candidates and preserve every element in both judges."""

import json
import random


DESCRIPTION = {
    "representation": "Both generic queue specs are instantiated at integer elements: "
                      "Lean Int and Ada Interfaces.Integer_32. Values beyond compiler-observed Int32 "
                      "limits are machine-bound exclusions. List position i maps to "
                      "SPARKlib index i+1; queue lengths range from 0 through Index'Last (2**64-1).",
    "control": "The weakened control keeps nonempty input, returned-head equality and "
               "output length, dropping equality of the remaining elements.",
}


def candidate(value, queue):
    """Encode a returned element and the complete remaining queue."""
    return {"value": str(value), "queue": [str(x) for x in queue]}


def smoke_cases():
    """Exercise acceptance, both contract failures, malformed values and recovery."""
    valid = {"queue": ["1", "2", "3"]}
    correct = candidate(1, [2, 3])
    return [{"id": "smoke-accept", "input": valid, "candidate": correct},
            {"id": "smoke-post", "input": valid, "candidate": candidate(1, [3, 2])},
            {"id": "smoke-pre", "input": {"queue": []}, "candidate": candidate(0, [])},
            {"id": "smoke-malformed", "input": valid, "candidate": candidate("invalid", [])},
            {"id": "smoke-after-malformed", "input": valid, "candidate": correct},
            {"id": "smoke-ambient", "input": valid, "candidate": correct}]


def generate(seed=198, include_pre_misses=True):
    """Yield eighty nonempty inputs and the selectable empty-input boundary."""
    low, high = -(2**31), 2**31 - 1
    fixtures = [[0], [1], [-1], [low], [high], [low - 1], [high + 1],
                [0, 1], [1, 0], [1, 1], [low, high, 0], [0, low - 1],
                [high + 1, 0], [1, 2, 3], list(range(16)), [0] * 16]
    rng = random.Random(seed)
    inputs = [(q, "fixture") for q in fixtures]
    inputs += [([rng.choice([low, high, rng.randrange(-20, 21)])
                 for _ in range(rng.randrange(1, 17))], "generated") for _ in range(64)]
    for index, (q, origin) in enumerate(inputs):
        head, tail = q[0], q[1:]
        correct = candidate(head, tail)
        options = [(correct, "correct"),
                   (candidate(head + 1, tail), "wrong-returned-head"),
                   (candidate(head, tail + [head]), "extra-tail-element")]
        if tail:
            options.append((candidate(head, [tail[0] + 1, *tail[1:]]), "changed-tail-element"))
        options.extend([(candidate(high + 1, tail), "candidate-above-integer"),
                        (candidate(low - 1, tail), "candidate-below-integer")])
        if tail:
            options.append((candidate(head, tail[:-1]), "missing-tail-element"))
        if list(reversed(tail)) != tail:
            options.append((candidate(head, list(reversed(tail))), "reordered-tail"))
        unique = {}
        for output, tag in options:
            unique.setdefault(json.dumps(output), (output, []))[1].append(tag)
        for number, (output, tags) in enumerate(unique.values()):
            if output == correct:
                tags = ["correct"]
            yield {"schema": 1, "problem": "queue_dequeue", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"queue": [str(x) for x in q]}, "candidate": output,
                   "correct": correct, "tags": [origin, *tags]}
    if include_pre_misses:
        yield {"schema": 1, "problem": "queue_dequeue", "id": "i080-empty",
               "input_index": 80, "seed": seed, "input": {"queue": []},
               "candidate": candidate(0, []), "correct": None, "expected_pre": False,
               "tags": ["empty-input"]}


def machine_bounds(case, bounds):
    """List every element or sequence length outside its native scalar range."""
    fields = [("candidate.value", int(case["candidate"]["value"]), "Int32")]
    for path, values in [("input.queue", case["input"]["queue"]),
                         ("candidate.queue", case["candidate"]["queue"])]:
        fields.append((path + ".length", len(values), "Length"))
        fields += [(f"{path}[{i}]", int(value), "Int32") for i, value in enumerate(values)]
    return [{"field": field, "value": str(value), "type": kind,
             "first": str(bounds[kind][0]), "last": str(bounds[kind][1])}
            for field, value, kind in fields if not bounds[kind][0] <= value <= bounds[kind][1]]


def encode_spark(cases):
    """Frame the returned value, input queue and candidate queue independently."""
    lines = []
    for case in cases:
        given = case["candidate"]
        initial = case["input"]["queue"]
        lines += [case["id"], given["value"], str(len(initial)), *initial,
                  str(len(given["queue"])), *given["queue"]]
    return "\n".join(lines) + ("\n" if lines else "")
