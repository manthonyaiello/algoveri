"""Frame isolated positional failures against the original value permutation."""


def permutation_cases(problem, seed, index, input_field, first_position):
    """Retain all permutation clauses except distinctness or element correspondence."""
    source = ["2", "1"]
    for offset, (output, positions, target) in enumerate([
            (["1", "2"], [first_position + 1, first_position], None),
            (["1", "1"], [first_position + 1, first_position + 1], "distinctness"),
            (["1", "1"], [first_position + 1, first_position], "element_match")]):
        checks = {"length": len(positions) == len(source),
                  "bounds": all(first_position <= i < first_position + len(source) for i in positions),
                  "distinctness": len(set(positions)) == len(positions),
                  "element_match": all(source[i - first_position] == value
                                       for i, value in zip(positions, output))}
        if target and [key for key, holds in checks.items() if not holds] != [target]:
            raise ValueError("permutation fixture does not isolate " + target)
        yield {"schema": 1, "problem": problem, "id": f"i{index + offset:03d}-positions",
               "input_index": index + offset, "seed": seed, "input": {input_field: source},
               "candidate": output, "correct": ["1", "2"], "expected_post": target is None,
               "certificate": list(map(str, positions)), "certificate_checks": checks,
               **({"control_target": problem + "." + target} if target else {}),
               "tags": ["supplied-index-certificate", target or "valid"]}
