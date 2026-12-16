"""Generate bounded robbery inputs and candidate amounts for both contract judges."""

import random


TOTAL_PRECONDITION_ARMS = set()


DESCRIPTION = {
    "representation": "Lean Nat maps to U64 for each house value and the candidate loot. "
                      "Candidates above U64'Last are listed as machine-bound exclusions. "
                      "Zero-based house indices map to one-based SPARKlib storage. "
                      "Accepted inputs have at most eight houses. Precondition probes "
                      "include a house value of 10001 and a list of length 101; each "
                      "declares expected_pre false. Both judges guard plan enumeration "
                      "with the input predicate. Tagged attainable suboptimal candidates "
                      "carry candidate_plan. The generator asserts increasing indices, "
                      "gaps of at least two, in-range indices and loot equal to the candidate.",
    "control": "The weakened control checks the original input predicate and every "
               "original upper-bound lemma contract. Excessive loot exposes it.",
}


def optimum(nums):
    """Compute an independent linear-time oracle for nonadjacent house values."""
    skip, take = 0, 0
    for value in nums:
        skip, take = max(skip, take), skip + value
    return max(skip, take)


def suboptimal_plan(nums, maximum):
    """Choose a singleton of positive suboptimal loot, or the empty plan."""
    return next(([index] for index, value in enumerate(nums) if 0 < value < maximum), [])


def check_candidate_plan(nums, plan, candidate):
    """Assert that the supplied plan is valid and attains the candidate loot."""
    assert all(0 <= index < len(nums) for index in plan)
    assert all(left < right for left, right in zip(plan, plan[1:]))
    assert all(right - left >= 2 for left, right in zip(plan, plan[1:]))
    assert sum(nums[index] for index in plan) == candidate


def smoke_cases():
    """Exercise acceptance, both rejection stages, malformed input and recovery."""
    valid = {"nums": ["2", "7", "9", "3", "1"]}
    return [{"id": "smoke-accept", "input": valid, "candidate": "12"},
            {"id": "smoke-post", "input": valid, "candidate": "11"},
            {"id": "smoke-pre", "input": {"nums": ["10001"]}, "candidate": "10001"},
            {"id": "smoke-malformed", "input": valid, "candidate": "invalid"},
            {"id": "smoke-after-malformed", "input": valid, "candidate": "12"},
            {"id": "smoke-ambient", "input": valid, "candidate": "12"}]


def scalar_cases(seed=174):
    """Yield valid inputs, Pre-boundary probes and deduplicated candidate amounts."""
    fixtures = [[], [0], [1], [10000], [0, 0], [1, 1], [2, 7, 9, 3, 1],
                [10000, 10000], [10000, 0, 10000], [1, 10000, 1],
                [0] * 8, [10000] * 8, [1] * 8, [9, 1, 1, 9],
                [0, 7, 0, 7, 0, 7, 0, 7], [8, 0, 8, 0, 8, 0, 8, 0]]
    rng = random.Random(seed)
    inputs = [(nums, "fixture") for nums in fixtures]
    for _ in range(64):
        nums = [rng.choice([0, 1, 10000, rng.randrange(10001)])
                for _ in range(rng.randrange(9))]
        inputs.append((nums, "generated"))
    inputs.extend([([10001], "value-precondition-probe"),
                   ([0] * 101, "length-precondition-probe")])
    for index, (nums, origin) in enumerate(inputs):
        accepted = len(nums) <= 100 and all(value <= 10000 for value in nums)
        if not accepted:
            for number, candidate in enumerate((0, 1)):
                yield {"schema": 1, "problem": "house_robber", "id": f"i{index:03d}-c{number}",
                       "input_index": index, "seed": seed,
                       "input": {"nums": [str(value) for value in nums]},
                       "candidate": str(candidate), "correct": None, "expected_pre": False,
                       "tags": [origin, "pre-rejected"]}
            continue
        correct = optimum(nums)
        plan = suboptimal_plan(nums, correct)
        plan_loot = sum(nums[index] for index in plan)
        candidates = [(correct, "correct")]
        candidates.extend((candidate, tag) for candidate, tag in
                          [(max(0, correct - 1), "upper-bound-miss"),
                           (correct + 1, "attainability-miss"), (0, "zero"),
                           (sum(nums), "adjacent-sum"), (2**64 - 1, "u64-last"),
                           (2**64, "above-u64")] if candidate != correct)
        if plan_loot < correct:
            candidates.append((plan_loot, "attainable-non-optimal"))
        unique = {}
        for candidate, tag in candidates:
            unique.setdefault(candidate, []).append(tag)
        for number, (candidate, tags) in enumerate(unique.items()):
            if "attainable-non-optimal" in tags:
                check_candidate_plan(nums, plan, candidate)
                assert candidate < correct
            yield {"schema": 1, "problem": "house_robber", "id": f"i{index:03d}-c{number}",
                   "input_index": index, "seed": seed,
                   "input": {"nums": [str(value) for value in nums]},
                   "candidate": str(candidate), "correct": str(correct), "expected_pre": True,
                   **({"candidate_plan": [str(i) for i in plan]}
                      if "attainable-non-optimal" in tags else {}),
                   "tags": [origin, *tags, "accepted" if candidate == correct else "wrong"]}


def machine_bounds(case, bounds):
    """List values excluded by compiler-observed unsigned machine bounds."""
    fields = [(f"input.nums[{i}]", int(value))
              for i, value in enumerate(case["input"]["nums"])]
    fields.append(("candidate", int(case["candidate"])))
    first, last = bounds["U64"]
    return [{"field": field, "value": str(value), "type": "U64",
             "first": str(first), "last": str(last)}
            for field, value in fields if not first <= value <= last]


def scalar_wire(cases):
    """Frame each candidate followed by its input length and house values."""
    lines = []
    for case in cases:
        nums = case["input"]["nums"]
        lines.extend([case["id"], case["candidate"], str(len(nums)), *nums])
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


def generate(seed=174):
    """Retain scalar cases and append independently perturbed witness certificates."""
    last = -1
    for case in scalar_cases(seed):
        last = max(last, case["input_index"])
        yield case
    yield from certificate_cases(seed, last + 1)


def certificate_cases(seed, first_index):
    """Supply isolated failures of the original witness or competitor conditions."""
    probes = [
        ({"nums": ["2", "3", "5"]}, 7, ["0", "2"], "witness", None),
        ({"nums": ["2", "3", "5"]}, 0, ["3"], "witness", "bounds"),
        ({"nums": ["2", "3", "5"]}, 5, ["0", "1"], "witness", "separation"),
        ({"nums": ["2", "3", "5"]}, 3, ["0"], "witness", "attainment"),
        ({"nums": ["2", "3", "5"]}, 0, ["0", "2"], "lemma", "upper_bound")
    ]
    for offset, (data, candidate, values, kind, target) in enumerate(probes):
        houses = list(map(int, values))
        total = sum(int(data["nums"][i]) if i < len(data["nums"]) else 0 for i in houses)
        checks = {"bounds": all(0 <= i < len(data["nums"]) for i in houses),
                  "separation": all(b >= a + 2 for a, b in zip(houses, houses[1:]))}
        checks.update({"upper_bound": total <= candidate} if kind == "lemma"
                      else {"attainment": total == candidate})
        failures = [name for name, passed in checks.items() if not passed]
        if target and failures != [target]:
            raise ValueError("certificate does not isolate " + target)
        yield {"schema": 1, "problem": "house_robber",
               "id": f"certificate-{offset:02d}", "input_index": first_index + offset,
               "seed": seed, "input": data, "candidate": str(candidate), "correct": "0",
               "expected_post": all(checks.values()), "certificate": values,
               "certificate_kind": kind, "certificate_checks": checks,
               **({"control_target": "house_robber." + target} if target else {}),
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
            lines.extend([str(len(data["nums"])), *data["nums"], str(len(values)), *values])
    return "\n".join(lines) + ("\n" if lines else "")


CERTIFICATE_SMOKE = True
"""Include supplied-certificate fixtures in environment smokes."""

CERTIFICATE_SMOKE_START = 82
"""First input index included in certificate and boundary smokes."""
