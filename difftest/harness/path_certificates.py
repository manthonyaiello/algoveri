"""Frame supplied paths and record isolated failures of their original clauses."""


def path_checks(adj, path, start=None, target=None, distance=None, cycle=False):
    """Evaluate nonemptiness, directed steps and the requested original endpoint clauses."""
    checks = {"nonempty": bool(path), "steps": all(
        0 <= u < len(adj) and v in adj[u] for u, v in zip(path, path[1:]))}
    if cycle:
        checks.update(length=len(path) > 1,
                      closed=bool(path) and path[0] == path[-1])
    else:
        checks.update(start=bool(path) and path[0] == start,
                      end=bool(path) and path[-1] == target)
        if distance is not None:
            checks["length"] = len(path) == distance + 1
    return checks


def certificate_cases(problem, seed, first_index, probes):
    """Yield separately judged certificates and require each target to fail alone."""
    for index, probe in enumerate(probes, first_index):
        target = probe.get("target")
        checks = probe["checks"]
        if target and [key for key, value in checks.items() if not value] != [target]:
            raise ValueError("certificate does not isolate " + target)
        certificate = {"path": list(map(str, probe["path"])),
                       "target": target or "valid", **probe.get("fields", {})}
        yield {"schema": 1, "problem": problem, "id": f"i{index:03d}-certificate",
               "input_index": index, "seed": seed, "input": probe["input"],
               "candidate": probe["candidate"], "correct": probe["candidate"],
               "expected_pre": probe.get("pre", True),
               "expected_post": all(checks.values()), "certificate": certificate,
               "certificate_checks": checks,
               **({"control_target": problem + "." + probe.get("kind", "path") + "." + target}
                  if target else {}),
               "tags": ["supplied-certificate", probe.get("kind", "path"), target or "valid"]}


def replace_path(wire, old_path, case):
    """Frame a mode and substitute a supplied path in a trailing native sequence."""
    lines = wire.splitlines()
    certificate = case.get("certificate")
    if certificate is not None:
        path = certificate["path"]
        lines = lines[:-(len(old_path) + 1)] + [str(len(path)), *path]
    lines.insert(1, certificate["target"] if certificate else "scalar")
    return "\n".join(lines) + "\n"


def path_bounds(case, bounds, kind):
    """List supplied vertices outside their native scalar representation."""
    first, last = bounds[kind]
    return [{"field": f"certificate.path[{index}]", "value": value, "type": kind,
             "first": str(first), "last": str(last)}
            for index, value in enumerate(case.get("certificate", {}).get("path", []))
            if not first <= int(value) <= last]
