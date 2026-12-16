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

from difftest.lean_baseline.check import COMPATIBILITY_PROBLEMS, PRELUDE, compatibility_source


ROOT = Path(__file__).resolve().parents[2]

RUNTIME_POLICY = (
    "pragma Assertion_Level (SPARKlib_Defensive);\n"
    "pragma Assertion_Level (SPARKlib_Logic);\n"
    "pragma Assertion_Level (SPARKlib_Full, Depends => SPARKlib_Logic);\n"
    "pragma Assertion_Level (Difftest_Library_Post, Depends => SPARKlib_Full);\n"
    "pragma Assertion_Policy (Difftest_Library_Post => Ignore);\n"
    "pragma Assertion_Policy (SPARKlib_Logic => Check, "
    "SPARKlib_Full => Check);\n"
    "pragma Assertion_Policy (Loop_Invariant => Ignore, Loop_Variant => Ignore);\n"
)
"""Execute contract model ghosts and ignore solver-only loop assertions."""

LIBRARY_OUTPUT_POLICY = (
    "pragma Assertion_Policy (Post => Ignore, Contract_Cases => Ignore, Refined_Post => Ignore);\n"
)
"""Suppress untagged library output contracts in source and project scope."""

LIBRARY_POLICY = RUNTIME_POLICY + LIBRARY_OUTPUT_POLICY
"""Execute library ghosts without rechecking proved library output contracts."""


def library_output_levels(source):
    """Scope tagged and untagged output suppression to temporary library compiler inputs."""
    masked = re.sub(r'--[^\n]*|"(?:[^"\n]|"")*"',
                    lambda match: " " * len(match[0]), source)
    pattern = r"\b(?:Post|Contract_Cases|Refined_Post)\s*=>\s*\(\s*(SPARKlib_\w+)\s*=>"
    edits = [(match.start(1), match.end(1), "Difftest_Library_Post")
             for match in re.finditer(pattern, masked, re.IGNORECASE)]
    untagged = any(not re.match(r"\s*\(\s*SPARKlib_\w+\s*=>", masked[match.end():], re.IGNORECASE)
                   for match in re.finditer(r"\b(?:Post|Contract_Cases|Refined_Post)\s*=>",
                                            masked, re.IGNORECASE))
    if untagged:
        package = re.search(r"^[ \t]*package\s+(?:body\s+)?[\w.]+\b.*?\bis\b", masked,
                            re.IGNORECASE | re.DOTALL | re.MULTILINE)
        if not package:
            raise ValueError("library output policy requires a package unit")
        edits.append((package.end(), package.end(), "\n" + LIBRARY_OUTPUT_POLICY))
    for start, end, replacement in sorted(edits, reverse=True):
        source = source[:start] + replacement + source[end:]
    return source


def axiom_audit(output, names=("DiffTest.pre_equiv", "DiffTest.post_equiv")):
    """Require both trusted audits and retain the original admission dependencies."""
    prefix = "DIFFTEST_AXIOM_AUDIT "
    audits = [json.loads(line.removeprefix(prefix)) for line in output.splitlines()
              if line.startswith(prefix)]
    if [record["theorem"] for record in audits] != list(names):
        raise RuntimeError("equivalence axiom audit failed: " + output)
    for record in audits:
        if "sorryAx" in record["axioms"] and not record["original_sorry_dependencies"]:
            raise RuntimeError("unattributed sorryAx: " + output)
    return audits


def runtime_library(work, sparklib):
    """Select executable library ghosts and scope output-contract suppression to library units."""
    original = (sparklib / "src/full/spark.ads").read_bytes()
    runtime = (sparklib / "src/spark__exec.ads").read_bytes()
    source_hashes, runtime_hashes = {}, {}
    for directory in (sparklib / "src", sparklib / "src/full"):
        destination = work / "library" / directory.relative_to(sparklib)
        destination.mkdir(parents=True)
        for path in sorted(directory.iterdir()):
            if path.suffix not in {".ads", ".adb"}:
                continue
            source = path.read_bytes()
            selected = library_output_levels(source.decode()).encode()
            (destination / path.name).write_bytes(selected)
            name = str(path.relative_to(ROOT))
            source_hashes[name], runtime_hashes[name] = digest(source), digest(selected)
    (work / "sparklib.adc").write_text(LIBRARY_POLICY)
    (work / "runtime_library.gpr").write_text(
        'project Runtime_Library is\n'
        ' for Source_Dirs use ("library/src", "library/src/full");\n'
        ' for Object_Dir use "runtime_obj";\n'
        ' package Naming is\n for Spec ("SPARK") use "spark__exec.ads";\n end Naming;\n'
        ' package Compiler is\n for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");\n'
        ' for Local_Configuration_Pragmas use "sparklib.adc";\n'
        ' end Compiler;\nend Runtime_Library;\n')
    return {"original_spark_ads_sha256": digest(original),
            "runtime_spark_ads_sha256": digest(runtime),
            "runtime_source": "sparklib/src/spark__exec.ads",
            "assertion_level": "SPARKlib_Full depends on SPARKlib_Logic",
            "assertion_policy": LIBRARY_POLICY,
            "policy_scope": "runtime_library.gpr source units only",
            "source_sha256": source_hashes,
            "runtime_source_sha256": runtime_hashes,
            "output_level_overlay": "SPARKlib-tagged Post/Contract_Cases/Refined_Post => Difftest_Library_Post",
            "untagged_output_overlay": "library packages with untagged output aspects contain LIBRARY_OUTPUT_POLICY",
            "source_selection": {"SPARK": "sparklib/src/spark__exec.ads"}}


def adapter(problem, root=None):
    """Load the three-file problem's Python generation and wire adapter."""
    if not re.fullmatch(r"[a-z][a-z0-9_]*", problem):
        raise ValueError("invalid problem name")
    spec = importlib.util.spec_from_file_location(
        "problem_generator", (ROOT if root is None else root) / "difftest/problems" / problem / "generator.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(data):
    """Hash bytes for source and population provenance."""
    return hashlib.sha256(data).hexdigest()


def total_precondition_arms(module):
    """Validate the adapter's opt-in set of arms with total input predicates."""
    arms = getattr(module, "TOTAL_PRECONDITION_ARMS", frozenset())
    if not isinstance(arms, (set, frozenset)) or not arms <= {"lean", "spark", "control"}:
        raise ValueError("TOTAL_PRECONDITION_ARMS must be a set of lean, spark or control")
    return arms


def checked(argv, directory, payload=None, timeout=240, env=None):
    """Capture a bounded subprocess and preserve diagnostics on failure."""
    result = subprocess.run(argv, cwd=directory, input=payload, text=True,
                            capture_output=True, timeout=timeout, env=env)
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
        if record.get("error"):
            if not isinstance(record["error"], str) or record.get("pre") is not None or record.get("post") is not None:
                raise ValueError("case error has a contract verdict")
        elif record.get("bounds"):
            if record.get("pre") is not None or record.get("post") is not None:
                raise ValueError("machine-bound case has a contract verdict")
        elif type(record.get("pre")) is not bool or (
            record["pre"] and type(record.get("post")) is not bool
        ) or (not record["pre"] and record.get("post") is not None):
            raise ValueError("invalid precondition/postcondition protocol")


def case_results(cases, judge):
    """Preserve every completed decision and turn one case's exception into its own record."""
    records = []
    for case in cases:
        try:
            record = judge(case)
            verify_ids([case], [record])
        except Exception as exc:
            record = {"id": case["id"], "pre": None, "post": None,
                      "error": type(exc).__name__}
        records.append(record)
    return records


def run_case(argv, directory, payload, case, smoke):
    """Invoke one Ada case, with an ambient-variable probe confined to smoke mode."""
    env = None
    if smoke and case["id"] == "smoke-ambient":
        env = {**os.environ, "DIFFTEST_FAULT_CASE": case["id"]}
    return checked(argv, directory, payload, timeout=30, env=env)


def lean_process(argv, directory, cases, timeout=280, env=None):
    """Decide a shard once, retaining completed records if its process exits or times out."""
    payload = "".join(json.dumps(case) + "\n" for case in cases)
    timed_out = False
    try:
        process = subprocess.run(argv, cwd=directory, input=payload, text=True,
                                 capture_output=True, timeout=timeout, env=env)
        output, errors, returncode = process.stdout, process.stderr, process.returncode
    except subprocess.TimeoutExpired as exc:
        def decoded(value):
            """Recover captured text from either subprocess timeout representation."""
            return value.decode(errors="replace") if isinstance(value, bytes) else value or ""
        output, errors, returncode = decoded(exc.stdout), decoded(exc.stderr), None
        timed_out = True
    expected = {case["id"]: case for case in cases}
    completed = {}
    protocol_errors = []
    for line in output.splitlines():
        if not line.startswith("VERDICT "):
            continue
        try:
            record = json.loads(line.removeprefix("VERDICT "))
            case_id = record["id"]
            if case_id not in expected:
                raise ValueError("unexpected case ID")
            if case_id in completed:
                record = {"id": case_id, "pre": None, "post": None, "error": "duplicate_verdict"}
            try:
                verify_ids([expected[case_id]], [record])
            except ValueError:
                record = {"id": case_id, "pre": None, "post": None, "error": "malformed_verdict"}
            completed[case_id] = record
        except (ValueError, TypeError, KeyError):
            protocol_errors.append("unreadable verdict record")
    unfinished = [case["id"] for case in cases if case["id"] not in completed]
    records = [completed.get(case["id"], {"id": case["id"], "pre": None, "post": None,
               "error": "process_unfinished", "unfinished": True}) for case in cases]
    verify_ids(cases, records)
    return {"verdicts": records, "unfinished_case_ids": unfinished,
            "process_returncode": returncode, "process_timed_out": timed_out,
            "process_timeout_seconds": timeout, "protocol_errors": protocol_errors,
            "process_stdout": output, "process_stderr": errors}


def exception_check(output, lean_format):
    """Require an executed non-contract exception between two successful fixture records."""
    lines = [line for line in output.splitlines() if line.startswith("VERDICT ")]
    records = [lean_record(line) if lean_format else spark_record(line) for line in lines]
    cases = [{"id": name} for name in ("check-before", "check-exception", "check-after")]
    verify_ids(cases, records)
    indexed = {record["id"]: record for record in records}
    error = "unexpected_exception" if lean_format else "PROGRAM_ERROR"
    if indexed["check-exception"].get("error") != error or any(
        indexed[name].get("post") is not True for name in ("check-before", "check-after")
    ):
        raise RuntimeError("non-contract exception boundary check failed")
    return {"passed": True, "records": records,
            "handler": "Lean per-case catch" if lean_format else "Ada Judge_IO.Failure"}


def lean_record(output):
    """Decode exactly one JSON verdict line."""
    lines = [line.removeprefix("VERDICT ") for line in output.splitlines()
             if line.startswith("VERDICT ")]
    if len(lines) != 1:
        raise ValueError("expected one Lean case record")
    return json.loads(lines[0])


def spark_record(output):
    """Decode exactly one attributed verdict or case error from an Ada invocation."""
    lines = [line.split() for line in output.splitlines() if line.startswith("VERDICT ")]
    if len(lines) != 1 or len(lines[0]) != 4:
        raise ValueError("expected one SPARK case record")
    _, case_id, pre, post = lines[0]
    if pre == "error":
        return {"id": case_id, "pre": None, "post": None, "error": post}
    return {"id": case_id, "pre": json.loads(pre), "post": json.loads(post)}


def scalar_bounds(output):
    """Decode legacy scalar pairs or named scalar ranges without narrowing integers."""
    fields = output.split()
    if not fields or fields.pop(0) != "BOUNDS":
        raise ValueError("invalid scalar bounds protocol")
    if len(fields) == 4 and re.fullmatch(r"-?\d+", fields[0]):
        return {"Int32": list(map(int, fields[:2])), "Natural": list(map(int, fields[2:]))}
    if not fields or len(fields) % 3:
        raise ValueError("invalid named scalar bounds protocol")
    bounds = {}
    for i in range(0, len(fields), 3):
        name, first, last = fields[i:i + 3]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in bounds or int(first) > int(last):
            raise ValueError("invalid scalar range")
        bounds[name] = [int(first), int(last)]
    return bounds


def lean(problem, cases, smoke=False, process_timeout=280):
    """Elaborate equivalence proofs and interpret all cases against finite predicates."""
    version = checked(["lean", "--version"], ROOT).strip()
    if "version 4.36.0" not in version or os.environ.get("GRID_MATHLIB_VERSION") != "v4.36.0":
        raise RuntimeError("Lean/Mathlib differs from 4.36.0")
    original = (ROOT / "algoveri_data" / problem / "lean_spec.lean").read_bytes()
    protocol = (ROOT / "difftest/harness/protocol.lean").read_bytes()
    restatement = (ROOT / "difftest/problems" / problem / "restatement.lean").read_bytes()
    if b"sorry" in restatement:
        raise RuntimeError("restatement contains sorry")
    checked_original = original
    compatibility = None
    if problem in COMPATIBILITY_PROBLEMS:
        prelude = (ROOT / PRELUDE).read_bytes()
        checked_original = compatibility_source(original, prelude)
        compatibility = {"path": PRELUDE, "sha256": digest(prelude),
                         "definition": "def List.Sorted := @List.Pairwise",
                         "insert_after": "import Mathlib"}
    audit = (ROOT / "difftest/harness/axiom_audit.lean").read_bytes()
    names = ["DiffTest.pre_equiv", "DiffTest.post_equiv"]
    if (ROOT / "difftest/problems" / problem / "generator.py").is_file():
        names.extend(getattr(adapter(problem), "CERTIFICATE_THEOREMS", ()))
    if len(set(names)) != len(names) or any(
            not re.fullmatch(r"DiffTest\.[A-Za-z][A-Za-z0-9_]*", name) for name in names):
        raise ValueError("invalid certificate audit roots")
    roots = ("#[" + ", ".join("``" + name for name in names) + "]").encode()
    source = (b"import DiffTestAudit\n" + checked_original
              + "\nrun_cmd DiffTestAudit.originalEnvironment.set (some (← Lean.getEnv))\n".encode()
              + protocol + b"\n" + restatement
              + b"\nrun_cmd DiffTestAudit.check " + roots + b"\n")
    with tempfile.TemporaryDirectory() as directory:
        (Path(directory) / "DiffTestAudit.lean").write_bytes(audit)
        checked(["lean", "-o", "DiffTestAudit.olean", "DiffTestAudit.lean"], directory)
        target = Path(directory) / "Judge.lean"
        target.write_bytes(source)
        env = {**os.environ, "LEAN_PATH": directory + os.pathsep + os.environ.get("LEAN_PATH", "")}
        if smoke:
            env["DIFFTEST_FAULT_CASE"] = "smoke-ambient"
        invocation = ["lean", "--run", "Judge.lean"]
        run = lean_process(invocation, directory, cases, process_timeout, env)
        output = run.pop("process_stdout")
        axioms = [line for line in output.splitlines() if "depends on axioms" in line
                  or "does not depend on any axioms" in line]
        if len(axioms) != 2:
            raise RuntimeError("equivalence axiom audit failed: " + output + run["process_stderr"])
        original_audits = axiom_audit(output + run["process_stderr"], names)
        boundary = None
        if smoke:
            fixture = Path(directory) / "ExceptionCheck.lean"
            fixture.write_bytes(b"import Mathlib\n" + protocol + b"\n" +
                (ROOT / "difftest/harness/exception_check.lean").read_bytes())
            payload = "".join(json.dumps({"id": name}) + "\n" for name in
                              ("check-before", "check-exception", "check-after"))
            boundary = exception_check(checked(["lean", "--run", "ExceptionCheck.lean"], directory, payload), True)
    return {**run, "lean_version": version, "lean_command": invocation,
            "non_contract_exception_check": boundary,
            "mathlib_version": os.environ["GRID_MATHLIB_VERSION"],
            "equivalence_axioms": axioms, "original_axiom_audit": original_audits,
            "original_sha256": digest(original),
            **({"compatibility_prelude": compatibility} if compatibility else {}),
            "combined_source_sha256": digest(source), "diagnostics": output.split("VERDICT ")[0]}


def spark(problem, cases, control, smoke=False):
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
        library_policy = runtime_library(work, sparklib)
        compiler_flags = ["-gnat2022", "-gnata", "-gnato"]
        (work / "judge.gpr").write_text(
            'with "runtime_library.gpr";\n'
            'project Judge is\n for Source_Dirs use ("src");\n'
            ' for Object_Dir use "obj";\n for Exec_Dir use ".";\n'
            ' package Compiler is\n for Default_Switches ("Ada") use\n'
            ' (' + ', '.join(json.dumps(flag) for flag in compiler_flags) + ');\n'
            ' for Local_Configuration_Pragmas use "runtime.adc";\n end Compiler;\nend Judge;\n')
        (work / "runtime.adc").write_text(RUNTIME_POLICY)
        os.environ["SPARKLIB_INSTALLED"] = "False"
        checked(["gnatchop", "-gnat2022", "-w", "units.ada", "src"], work)
        build_started = time.monotonic()
        build_output = checked(["gprbuild", "-q", "-P", "judge.gpr", "-p", "-j1",
                                "src/judge.adb"], work)
        build_seconds = round(time.monotonic() - build_started, 3)
        argv = [str(work / "judge")] + (["control"] if control else [])
        bounds_output = checked(argv, work, "")
        bounds = scalar_bounds(bounds_output)
        def judge(case):
            """Run one framed process so malformed Ada input cannot consume another case."""
            try:
                exclusions = module.machine_bounds(case, bounds)
            except (ValueError, TypeError, KeyError):
                exclusions = []
            if exclusions:
                return {"id": case["id"], "pre": None, "post": None, "bounds": exclusions}
            return spark_record(run_case(argv, work, module.encode_spark([case]), case, smoke))
        verdicts = case_results(cases, judge)
        verify_ids(cases, verdicts)
        original_build, boundary = None, None
        if smoke:
            (work / "original").mkdir()
            checked(["gnatchop", "-gnat2022", "-w", "original.ada", "original"], work)
            (work / "original.gpr").write_text((work / "judge.gpr").read_text()
                .replace('("src")', '("original")').replace('"obj"', '"original_obj"')
                .replace('project Judge is', 'project Original is').replace('end Judge;', 'end Original;'))
            original_build = checked(["gprbuild", "-q", "-P", "original.gpr", "-p", "-j1",
                                      "-c", "-u", problem + ".adb"], work)
            (work / "exception_check.ada").write_bytes((ROOT / "difftest/harness/exception_check.ada").read_bytes())
            checked(["gnatchop", "-gnat2022", "-w", "exception_check.ada", "src"], work)
            checked(["gprbuild", "-q", "-P", "judge.gpr", "-p", "-j1",
                     "src/exception_check.adb"], work)
            boundary = exception_check(checked([str(work / "exception_check")], work), False)
    return {"verdicts": verdicts, "toolchain": toolchain, "scalar_bounds": bounds,
            "compile_flags": compiler_flags,
            "assertion_policy": RUNTIME_POLICY,
            "runtime_library_policy": library_policy,
            "original_sha256": digest(original), "declaration_sha256": digest(declaration),
            "build_seconds": build_seconds, "build_diagnostics": build_output,
            "original_build": original_build, "sparklib_version": "16.1.0",
            "non_contract_exception_check": boundary}


def execute(problem, arm, shard, seed, smoke=False, case_ids=None, process_timeout=280):
    """Run one environment smoke or one deterministic shard, returning portable evidence."""
    started = time.monotonic()
    module = adapter(problem)
    total_arms = total_precondition_arms(module)
    cases = module.smoke_cases() if smoke else [case for case in module.generate(seed)
                                               if case["input_index"] // 16 == shard]
    probes = []
    if smoke and getattr(module, "CERTIFICATE_SMOKE", False):
        probes = [case for case in module.generate(seed)
                  if case.get("control_target") or case.get("smoke_probe")
                  or case["input_index"] >= getattr(module, "CERTIFICATE_SMOKE_START", float("inf"))]
        if not probes:
            raise ValueError("certificate smoke declared without target cases")
        cases += probes
    if smoke and arm in total_arms:
        cases = [case for case in cases if case["id"] != "smoke-pre"]
    if case_ids:
        cases = [case for case in cases if case["id"] in case_ids]
        if {case["id"] for case in cases} != set(case_ids):
            raise ValueError("retry case IDs differ from generated cases")
    if arm == "lean":
        result = lean(problem, cases, smoke, process_timeout)
    else:
        result = spark(problem, cases, arm == "control", smoke)
    if smoke:
        verify_ids(cases, result["verdicts"])
        actual = {v["id"]: (v["pre"], v["post"]) for v in result["verdicts"] if not v.get("error")}
        errors = {v["id"] for v in result["verdicts"] if v.get("error")}
        expected = {"smoke-accept": (True, True), "smoke-post": (True, False),
                    "smoke-after-malformed": (True, True), "smoke-ambient": (True, True)}
        if arm not in total_arms:
            expected["smoke-pre"] = (False, None)
        for case in probes:
            if case.get("expected_pre", True) and type(case.get("expected_post")) is not bool:
                raise ValueError("certificate smoke requires an explicit Post oracle")
            accepted = case.get("expected_pre", True)
            expected[case["id"]] = (accepted, (True if arm == "control" else case.get("expected_post"))
                                    if accepted else None)
        if actual != expected or errors != {"smoke-malformed"}:
            raise RuntimeError("environment smoke failed its contract controls")
        if (result.get("non_contract_exception_check") or {}).get("passed") is not True:
            raise RuntimeError("non-contract exception check was not executed")
        if arm in total_arms:
            result["precondition_rejection_skipped"] = True
    if total_arms:
        result["total_precondition_arms"] = sorted(total_arms)
    if result.get("unfinished_case_ids"):
        status = "process_incomplete"
    elif result.get("protocol_errors"):
        status = "protocol_error"
    elif not smoke and any(record.get("error") for record in result["verdicts"]):
        status = "case_errors"
    else:
        status = "pass"
    result.update(problem=problem, arm=arm, shard=shard, smoke=smoke,
                  population_sha256=digest(json.dumps(cases, sort_keys=True).encode()),
                  wall_seconds=round(time.monotonic() - started, 3),
                  status=status)
    return result
