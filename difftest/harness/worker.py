"""Execute one independently collectible problem shard inside a grid action."""

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]


def adapter(problem):
    """Load the three-file problem's Python generation and wire adapter."""
    if not re.fullmatch(r"[a-z][a-z0-9_]*", problem):
        raise ValueError("invalid problem name")
    spec = importlib.util.spec_from_file_location(
        "problem_generator", ROOT / "difftest/problems" / problem / "generator.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(data):
    """Hash bytes for source and population provenance."""
    return hashlib.sha256(data).hexdigest()


def checked(argv, directory, payload=None, timeout=240):
    """Capture a bounded subprocess and preserve diagnostics on failure."""
    result = subprocess.run(argv, cwd=directory, input=payload, text=True,
                            capture_output=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(json.dumps({"command": argv, "exit": result.returncode,
                                       "stdout": result.stdout, "stderr": result.stderr}))
    return result.stdout + result.stderr


def verify_ids(cases, verdicts):
    """Reject missing, duplicate, unexpected or malformed verdicts."""
    expected = {case["id"] for case in cases}
    actual = [record["id"] for record in verdicts]
    if len(expected) != len(cases) or len(set(actual)) != len(actual) or set(actual) != expected:
        raise ValueError("case IDs differ or are duplicated")
    for record in verdicts:
        if record.get("bounds"):
            if record.get("pre") is not None or record.get("post") is not None:
                raise ValueError("machine-bound case has a contract verdict")
        elif type(record.get("pre")) is not bool or (
            record["pre"] and type(record.get("post")) is not bool
        ) or (not record["pre"] and record.get("post") is not None):
            raise ValueError("invalid precondition/postcondition protocol")


def lean(problem, cases):
    """Elaborate equivalence proofs and interpret all cases against finite predicates."""
    version = checked(["lean", "--version"], ROOT).strip()
    if "version 4.36.0" not in version or os.environ.get("GRID_MATHLIB_VERSION") != "v4.36.0":
        raise RuntimeError("Lean/Mathlib differs from 4.36.0")
    original = (ROOT / "algoveri_data" / problem / "lean_spec.lean").read_bytes()
    protocol = (ROOT / "difftest/harness/protocol.lean").read_bytes()
    restatement = (ROOT / "difftest/problems" / problem / "restatement.lean").read_bytes()
    source = original + b"\n" + protocol + b"\n" + restatement
    with tempfile.TemporaryDirectory() as directory:
        target = Path(directory) / "Judge.lean"
        target.write_bytes(source)
        output = checked(["lean", "--run", "Judge.lean"], directory,
                         "".join(json.dumps(case) + "\n" for case in cases))
    axioms = [line for line in output.splitlines() if "depends on axioms" in line
              or "does not depend on any axioms" in line]
    if len(axioms) != 2 or "sorryAx" in output:
        raise RuntimeError("equivalence axiom audit failed: " + output)
    if any("sorry" in line for line in restatement.decode().splitlines()):
        raise RuntimeError("restatement contains sorry")
    verdicts = [json.loads(line.removeprefix("VERDICT "))
                for line in output.splitlines() if line.startswith("VERDICT ")]
    verify_ids(cases, verdicts)
    return {"verdicts": verdicts, "lean_version": version,
            "mathlib_version": os.environ["GRID_MATHLIB_VERSION"],
            "equivalence_axioms": axioms, "original_sha256": digest(original),
            "combined_source_sha256": digest(source), "diagnostics": output.split("VERDICT ")[0]}


def spark(problem, cases, control):
    """Compile the original declaration with a candidate-returning body and run contracts."""
    module = adapter(problem)
    original = (ROOT / "algoveri_data" / problem / "spark_spec.ada").read_bytes()
    parts = re.split(rb"(?m)^package body ", original, maxsplit=1)
    if len(parts) != 2:
        raise ValueError("expected a package declaration followed by its body")
    declaration = parts[0]
    toolchain = checked(["gnatprove", "--version"], ROOT).splitlines()[0]
    if "16.1" not in toolchain or "FSF" not in toolchain:
        raise RuntimeError("expected FSF gnatprove 16.1")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "src").mkdir()
        (work / "units.ada").write_bytes(
            declaration + b"\n" + (ROOT / "difftest/harness/judge_io.ada").read_bytes()
            + b"\n" + (ROOT / "difftest/problems" / problem / "spark_judge.ada").read_bytes())
        (work / "original.ada").write_bytes(original)
        sparklib = ROOT / "sparklib"
        (work / "judge.gpr").write_text(
            'with "' + str(sparklib / "sparklib.gpr") + '";\n'
            'project Judge is\n for Source_Dirs use ("src");\n'
            ' for Object_Dir use "obj";\n for Exec_Dir use ".";\n'
            ' package Compiler is\n for Default_Switches ("Ada") use\n'
            ' ("-gnat2022", "-gnata", "-gnato");\n end Compiler;\nend Judge;\n')
        (work / "runtime.adc").write_text(
            "pragma Assertion_Policy (Loop_Invariant => Ignore, Loop_Variant => Ignore);\n")
        os.environ["SPARKLIB_INSTALLED"] = "False"
        checked(["gnatchop", "-w", "units.ada", "src"], work)
        build_started = time.monotonic()
        build_output = checked(["gprbuild", "-q", "-P", "judge.gpr", "-p", "-j1",
                                "src/judge.adb", "-cargs", "-gnatec=runtime.adc"], work)
        build_seconds = round(time.monotonic() - build_started, 3)
        argv = [str(work / "judge")] + (["control"] if control else [])
        bounds_output = checked(argv, work, "")
        values = bounds_output.strip().split()
        if len(values) != 5 or values[0] != "BOUNDS":
            raise ValueError("invalid scalar bounds protocol")
        bounds = {"Int32": list(map(int, values[1:3])), "Natural": list(map(int, values[3:5]))}
        eligible, verdicts = [], []
        for case in cases:
            exclusions = module.machine_bounds(case, bounds)
            if exclusions:
                verdicts.append({"id": case["id"], "pre": None, "post": None,
                                 "bounds": exclusions})
            else:
                eligible.append(case)
        output = checked(argv, work, module.encode_spark(eligible))
        for line in output.splitlines():
            if line.startswith("VERDICT "):
                _, case_id, pre, post = line.split()
                verdicts.append({"id": case_id, "pre": json.loads(pre), "post": json.loads(post)})
            elif not line.startswith("BOUNDS "):
                raise ValueError("unexpected SPARK judge output")
        verify_ids(cases, verdicts)
        original_build = None
        if cases and cases[0]["id"].startswith("smoke-"):
            (work / "original").mkdir()
            checked(["gnatchop", "-w", "original.ada", "original"], work)
            (work / "original.gpr").write_text((work / "judge.gpr").read_text()
                .replace('("src")', '("original")').replace('"obj"', '"original_obj"')
                .replace('project Judge is', 'project Original is').replace('end Judge;', 'end Original;'))
            original_build = checked(["gprbuild", "-q", "-P", "original.gpr", "-p", "-j1",
                                      "-c", "-u", problem + ".adb"], work)
    return {"verdicts": verdicts, "toolchain": toolchain, "scalar_bounds": bounds,
            "original_sha256": digest(original), "declaration_sha256": digest(declaration),
            "build_seconds": build_seconds, "build_diagnostics": build_output,
            "original_build": original_build, "sparklib_version": "16.1.0"}


def execute(problem, arm, shard, seed, smoke=False):
    """Run one environment smoke or one deterministic shard, returning portable evidence."""
    started = time.monotonic()
    module = adapter(problem)
    cases = module.smoke_cases() if smoke else [case for case in module.generate(seed)
                                               if case["input_index"] // 16 == shard]
    if arm == "lean":
        result = lean(problem, cases)
    else:
        result = spark(problem, cases, arm == "control")
    if smoke:
        actual = {v["id"]: (v["pre"], v["post"]) for v in result["verdicts"]}
        if actual != {"smoke-accept": (True, True), "smoke-post": (True, False),
                      "smoke-pre": (False, None)}:
            raise RuntimeError("environment smoke failed its contract controls")
    result.update(problem=problem, arm=arm, shard=shard, smoke=smoke,
                  population_sha256=digest(json.dumps(cases, sort_keys=True).encode()),
                  wall_seconds=round(time.monotonic() - started, 3), status="pass")
    return result
