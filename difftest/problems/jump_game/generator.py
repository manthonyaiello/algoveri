"""Generate bounded jump games with both Boolean candidates."""

import random


DESCRIPTION = {
    "representation": "Lean Nat elements map to U64, following Verus. Both originals "
    "require 1..10000 elements, each at most 10000, so every Lean-valid input "
    "is representable. The run enumerates increasing subsequences of indices "
    "at accepted lengths at most eight; Boolean candidates have no machine exclusions. "
    "Precondition near-misses independently violate nonemptiness (empty vector), "
    "length (10001 zero elements), and the element bound (10001). "
    "Their postconditions are skipped by both judges. The SPARK adapter checks "
    "true candidates through an enumerated witness and false candidates through "
    "every valid increasing path. The Boolean result is varied; witness-path "
    "fields are selected from that enumeration rather than independently mutated.",
    "control": "The weakened control keeps Can_Jump's original Pre but omits "
    "the Witness_Path and Lemma_Reachable contract checks.",
}


def reachable(nums):
    """Compute the independent forward-reachability oracle."""
    reached = {0}
    for index, jump in enumerate(nums):
        if index in reached:
            reached.update(range(index + 1, min(len(nums), index + jump + 1)))
    return bool(nums) and len(nums) - 1 in reached


def smoke_cases():
    """Cover acceptance, Pre/Post rejection, malformed input and recovery."""
    return [
        {"id": "smoke-accept", "input": {"nums": ["0"]}, "candidate": True},
        {"id": "smoke-post", "input": {"nums": ["0", "0"]}, "candidate": True},
        {"id": "smoke-pre", "input": {"nums": []}, "candidate": False},
        {"id": "smoke-malformed", "input": {"nums": ["0"]}, "candidate": "invalid"},
        {"id": "smoke-after-malformed", "input": {"nums": ["0"]}, "candidate": True},
        {"id": "smoke-ambient", "input": {"nums": ["0"]}, "candidate": True},
    ]


def scalar_cases(seed=175):
    """Yield 320 valid-input cases and both outputs for three Pre near-misses."""
    fixtures = [[0], [1], [10000], [0, 0], [1, 0], [10000, 0],
                [2, 0, 0], [1, 0, 1], [1, 1, 0], [0, 10000],
                [2, 3, 1, 1, 4], [3, 2, 1, 0, 4],
                [1] * 8, [0] * 8, [7] + [0] * 7, [6] + [0] * 7]
    rng = random.Random(seed)
    inputs = list(fixtures)
    for _ in range(144):
        size = rng.randrange(1, 9)
        inputs.append([rng.choice([0, 1, 2, 10000, rng.randrange(size + 1)])
                       for _ in range(size)])
    for index, nums in enumerate(inputs):
        correct = reachable(nums)
        for candidate in (False, True):
            yield {"schema": 1, "problem": "jump_game",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"nums": list(map(str, nums))},
                   "candidate": candidate, "correct": correct,
                   "tags": ["fixture" if index < len(fixtures) else "generated",
                            "correct" if candidate == correct else
                            ("false-positive" if candidate else "false-negative")]}
    for index, (tag, nums) in enumerate([
            ("pre-nonempty", []), ("pre-length", [0] * 10001),
            ("pre-element", [10001])], start=len(inputs)):
        for candidate in (False, True):
            yield {"schema": 1, "problem": "jump_game",
                   "id": f"i{index:03d}-r{int(candidate)}", "input_index": index,
                   "seed": seed, "input": {"nums": list(map(str, nums))},
                   "candidate": candidate, "correct": False, "expected_pre": False,
                   "tags": ["pre-near-miss", tag]}


def scalar_bounds(case, bounds):
    """List each input element outside the compiler-observed U64 range."""
    first, last = bounds["U64"]
    return [{"field": f"input.nums[{i}]", "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for i, raw in enumerate(case["input"]["nums"])
            for value in [int(raw)] if not first <= value <= last]


def scalar_wire(cases):
    """Encode each candidate Boolean, vector length and vector values."""
    lines = []
    for case in cases:
        candidate = case["candidate"]
        token = str(candidate).lower() if isinstance(candidate, bool) else candidate
        nums = case["input"]["nums"]
        lines.extend([case["id"], token, str(len(nums)), *nums])
    return "\n".join(lines) + ("\n" if lines else "")


from difftest.harness.path_certificates import certificate_cases

EXTRA_SOURCES = ("difftest/harness/path_certificates.py",)
"""Shared certificate framing and independent-clause isolation checks."""
CERTIFICATE_THEOREMS = ("DiffTest.valid_equiv", "DiffTest.direct_post_equiv")
"""Audited bridges for supplied paths and the accepting large-input witness."""

DESCRIPTION["representation"] = "Scalar cases: " + DESCRIPTION["representation"] + (
    " Supplied-path cases independently vary start, end, strictness and jump "
    "limits. A new exactly-10000-element scalar case uses a checked direct path "
    "and a proved reduction of the original existential instead of subset enumeration.")
DESCRIPTION["control"] += (
    " Supplied-path controls omit only their named conjunct while retaining "
    "all other original path checks, including the bounds.")


def jump_checks(nums, path):
    """Evaluate the original finite path clauses independently over a supplied list."""
    return {"nonempty": bool(path), "start": bool(path) and path[0] == 0,
            "end": bool(path) and path[-1] == len(nums) - 1,
            "bounds": all(0 <= value < len(nums) for value in path),
            "strict": all(a < b for a, b in zip(path, path[1:])),
            "jump": all(b <= a + (nums[a] if 0 <= a < len(nums) else 0)
                        for a, b in zip(path, path[1:]))}


def generate(seed=175):
    """Retain scalar games and append certificate and input-boundary challenges."""
    cases = list(scalar_cases(seed))
    yield from cases
    first = max(case["input_index"] for case in cases) + 1
    yield {"schema": 1, "problem": "jump_game", "id": f"i{first:03d}-boundary",
           "input_index": first, "seed": seed,
           "input": {"nums": ["9999"] + ["0"] * 9999},
           "candidate": True, "correct": True, "expected_pre": True,
           "expected_post": True, "direct_boundary": True,
           "direct_path": ["0", "9999"], "smoke_probe": True,
           "tags": ["pre-boundary-accept", "length-10000"]}
    for candidate in (False, True):
        yield {"schema": 1, "problem": "jump_game",
               "id": f"i{first+1:03d}-interior-{int(candidate)}",
               "input_index": first + 1, "seed": seed,
               "input": {"nums": ["0", "0", "10001", "0", "0", "0"]},
               "candidate": candidate, "correct": False, "expected_pre": False,
               "smoke_probe": True, "tags": ["pre-near-miss", "interior-element"]}
    probes = []
    for nums, path, target in [([2, 2, 0], [0, 2], None),
                               ([2, 2, 0], [1, 2], "start"),
                               ([2, 2, 0], [0, 1], "end"),
                               ([2, 2, 0], [0, 0, 2], "strict"),
                               ([1, 1, 0], [0, 2], "jump")]:
        probes.append({"input": {"nums": list(map(str, nums))}, "candidate": True,
                       "path": path, "target": target, "checks": jump_checks(nums, path)})
    yield from certificate_cases("jump_game", seed, first + 2, probes)


def machine_bounds(case, bounds):
    """Check native vector elements; certificate positions are mathematical integers."""
    return scalar_bounds(case, bounds)


def encode_spark(cases):
    """Frame scalar or supplied-path mode while preserving every vector element."""
    output = []
    for case in cases:
        certificate = case.get("certificate")
        mode = certificate["target"] if certificate else (
            "direct" if case.get("direct_boundary") else "scalar")
        path = certificate["path"] if certificate else case.get("direct_path", [])
        lines = scalar_wire([case]).splitlines()
        lines.insert(1, mode)
        lines.extend([str(len(path)), *path])
        output.append("\n".join(lines) + "\n")
    return "".join(output)

CERTIFICATE_SMOKE = True
"""Include isolated certificate probes in approved environment smokes."""

CERTIFICATE_SMOKE_START = 163
"""First input index included in certificate and boundary smokes."""
