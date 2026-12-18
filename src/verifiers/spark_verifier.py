"""Verify template-preserving SPARK candidates with GNATprove 16.1.0."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import yaml

from .base import BaseVerifier
from .spark_names import pad_units, reference_errors
from .spark_source import SLOTS, check_fragment, mask_ada, regions, source_errors


def proof_results(directory, units, generic_unit=None, instance_unit=None, source_directory=None):
    """Require complete proof results after the source gate excludes disabled SPARK.

    A generic placeholder requires its fixed instance's complete analysis.
    The analyzed declaration status `spec` is allowed; every `no` status fails.
    """
    checks, errors, instance_checks = 0, [], 0
    if generic_unit is not None and (generic_unit not in units or instance_unit not in units):
        errors.append("Missing generic unit or verification instance")
    for unit in sorted(units):
        paths = list(Path(directory).rglob(unit + ".spark"))
        if len(paths) != 1:
            errors.append(f"Missing or ambiguous results for {unit}")
            continue
        try:
            doc = json.loads(paths[0].read_text())
            status = doc["spark"]
            generic = unit == generic_unit and doc.get("stop_reason") == "STOP_REASON_GENERIC_UNIT"
            if generic:
                if status != {} or doc.get("progress") != "PROGRESS_NONE":
                    errors.append(f"Invalid generic placeholder in {unit}")
            elif not isinstance(status, dict) or not status or any(v not in {"all", "spec"} for v in status.values()):
                errors.append(f"Skipped or unanalyzed entities in {unit}")
            if doc.get("skip_proof") or doc.get("skip_flow_proof"):
                errors.append(f"Skipped proof or flow in {unit}")
            if not generic and doc.get("stop_reason", "STOP_REASON_NONE") != "STOP_REASON_NONE":
                errors.append(f"Incomplete analysis in {unit}")
            if unit == instance_unit and doc.get("progress") != "PROGRESS_PROOF":
                errors.append(f"Incomplete instance analysis in {unit}")
            if unit == instance_unit and source_directory is not None:
                if not status.keys() <= doc["entities"].keys():
                    errors.append(f"Incomplete instance entity coverage in {unit}")
                for key, entity in doc["entities"].items():
                    location = entity["sloc"][0]
                    filename = location["file"]
                    if Path(filename).name != filename or Path(filename).stem not in units:
                        continue
                    text = mask_ada((Path(source_directory) / filename).read_text())
                    lines = text.splitlines(keepends=True)
                    line = location["line"] - 1
                    # Reported columns count a tab as the next multiple of eight.
                    before = "".join(lines[:line]) + lines[line].expandtabs(8)[:location["column"] - 1]
                    if (re.search(r"\b(?:procedure|function)\s*$", before, re.I)
                            and status.get(key) != "all"):
                        errors.append(f"Skipped instance subprogram: {entity['name']}")
            if doc.get("pragma_assume"):
                errors.append(f"Assumptions in {unit}")
            if any(entry["severity"] == "error" for entry in doc.get("warn_error", [])):
                errors.append(f"Analysis error in {unit}")
            for kind in ("flow", "proof"):
                for entry in (doc.get(kind, []) if generic else doc[kind]):
                    severity = entry["severity"]
                    if "suppressed" in entry:
                        errors.append(f"Justified check in {unit}")
                    elif severity == "info":
                        checks += 1
                        if unit == instance_unit:
                            instance_checks += 1
                    elif severity in {"low", "medium", "high", "error"}:
                        errors.append(f"Unproved check in {unit}: {entry.get('rule', kind)}")
                    elif severity != "warning":
                        errors.append(f"Unknown check severity in {unit}: {severity}")
        except (OSError, ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
            errors.append(f"Invalid results for {unit}: {type(exc).__name__}")
    if not checks:
        errors.append("GNATprove proved no checks")
    if instance_unit is not None and not instance_checks:
        errors.append(f"GNATprove proved no checks in {instance_unit}")
    return checks, errors


def runtime_errors(output):
    """Report the front end's warnings that execution will raise an exception.

    GNATprove proves the code as if that exception did not occur.
    """
    return sorted({f"GNATprove warns: {match[0]}" for match in re.finditer(
        r"\b\w+_Error (?:will|would) (?:be|have been) raised[^\n\[]*\b", output)})


def warning_errors(output):
    """Reject warnings outside SPARKlib and retain unsafe-elaboration diagnostics.

    The primary location identifies the source unit. Instantiation locations
    describe callers and cannot exempt a warning whose primary unit is supplied
    by the benchmark or answer. Unlocated warnings fail closed.
    """
    levels = "warning|info|low|medium|high|error|style|check"
    classic = re.compile(rf"^(.*?):(\d+):(\d+):\s*({levels}):\s*(.*)$")
    pretty = re.compile(rf"^\s*(?:(?!(?:{levels}):)[^\s:]+:\s*)?({levels}):\s*(.*)$")
    arrow = re.compile(r"^\s*-->\s*(.*?):(\d+):(\d+)\s*$")
    blocks = [{"severity": "", "message": "", "location": None, "lines": []}]
    for line in output.splitlines():
        located, header = classic.match(line), pretty.match(line)
        if located:
            filename, number, column, severity, message = located.groups()
            blocks.append({"severity": severity, "message": message,
                           "location": (filename, number, column), "lines": [line]})
        elif header:
            blocks.append({"severity": header[1], "message": header[2],
                           "location": None, "lines": [line]})
        else:
            blocks[-1]["lines"].append(line)
            location = arrow.match(line)
            if location and blocks[-1]["location"] is None:
                blocks[-1]["location"] = location.groups()
    errors = set()
    for block in blocks:
        location = block["location"]
        if block["severity"] == "warning":
            name = Path(location[0]).name.lower() if location else ""
            if re.fullmatch(r"spark(?:-[a-z0-9_]+)*\.ad[bs]", name) or name == "spark__exec.ads":
                continue
            place = ":".join(location) + ": " if location else ""
            errors.add(f"GNATprove warning: {place}{block['message']}")
        errors.update(runtime_errors("\n".join(block["lines"])))
    return sorted(errors)


def state_errors(directory, source_directory, units):
    """Report package-level variables that elaboration leaves without a value.

    GNATprove assumes that each holds a value of its type. Its library files list
    every package's variables and those initialized. Constants without variable
    input are in the first list only, so the declaration settles those.
    """
    sources = []
    for path in Path(source_directory).glob("*.ad[sb]"):
        text, nested = mask_ada(path.read_text()), 1
        while nested:
            text, nested = re.subn(r"\([^()]*\)", " ", text)
        # A null record has no "end record"; every other record does.
        text = re.sub(r"\bnull\s+record\b", " ", text, flags=re.I)
        sources.append(re.sub(r"\brecord\b.*?\bend\s+record\b", " ", text, flags=re.I | re.S))
    text, errors = "\n".join(sources), []
    for unit in sorted(units):
        path = Path(directory) / (unit + ".ali")
        states = re.findall(r"^GG EK_GLOBALS (\S+) local FALSE E_PACKAGE .*? initializes (\d+)(.*?) "
                            r"refined_initializes .*? local_var (\d+)(.*)$",
                            path.read_text(encoding="latin-1") if path.is_file() else "", re.M)
        if unit not in {state[0] for state in states}:
            errors.append(f"Missing package state results for {unit}")
        for _, initialized, names, count, variables in states:
            missing = set(variables.split()[:int(count)]) - set(names.split()[:int(initialized)])
            for variable in missing:
                name = variable.rpartition("__")[2]
                declarations = re.findall(
                    rf"(?<![\w.]){name}\s*(?:,[\s\w,]*)?:(?!=)([^;]*);", text, re.I)
                if not declarations or any(not re.search(r":=|\bconstant\b", d, re.I) for d in declarations):
                    errors.append(f'Package-level variable "{name}" has no initial value')
    return sorted(set(errors))


def feedback_text(value, work):
    """Remove known submission prefixes while preserving diagnostic expressions."""
    if work:
        value = value.replace(str(work) + "/", "").replace(str(work), "<submission>")
    return value.replace("/work/", "")


class SparkVerifier(BaseVerifier):
    """Run GNATprove locally or through Apptainer in an isolated submission directory."""

    def __init__(self, config_path=None):
        """Load the SPARK execution settings and immutable problem location."""
        root = Path(__file__).resolve().parents[2]
        path = Path(config_path) if config_path else root / "config/config.yaml"
        config = yaml.safe_load(path.read_text()) if path.exists() else {}
        config = config or {}
        self.cfg = config.get("spark", {})
        self.timeout = self.cfg.get("timeout", 10800)
        self.method = self.cfg.get("method", "local")
        self.results_dir = Path(config.get("results_dir") or os.environ.get("RESULTS_DIR") or "results/spark")
        self.problems_dir = Path(self.cfg.get("problems_dir", root / "algoveri_data"))

    def _command(self, work, argv):
        """Map a tool invocation into the selected execution environment."""
        if self.method == "local":
            tool = self.cfg.get("local", {}).get(argv[0] + "_path", argv[0])
            return [str(tool), *argv[1:]]
        if self.method != "apptainer":
            raise ValueError(f"Unknown SPARK execution method: {self.method}")
        cfg = self.cfg.get("apptainer", {})
        image = Path(cfg["image_path"]).resolve()
        if not image.is_file():
            raise ValueError("SPARK Apptainer image does not exist")
        return ["apptainer", "exec", "--bind", f"{work}:/work", "--pwd", "/work",
                "--env", "SPARK_SOURCE_DIR=/work/src,SPARKLIB_INSTALLED=False",
                str(image), *argv]

    def verify(self, source, spec="", filename=None, keep_workdir=False, **kwargs):
        """Preserve the template and project, split Ada units, and gate actual proof results."""
        result = {"ok": False, "reason": "", "raw": None, "file": ""}
        work = None
        try:
            if not spec or Path(spec).name != spec or spec in {".", ".."}:
                raise ValueError("Provide a problem name as spec")
            problem = self.problems_dir / spec
            template = (problem / "spark_spec.ada").read_text()
            instance = problem / "spark_instance.ada"
            source = source.replace("\r\n", "\n")
            original, candidate = regions(template), regions(source)
            rebuilt = template
            for tag in sorted(SLOTS, key=lambda t: original[t][0], reverse=True):
                content = source[slice(*candidate[tag])]
                check_fragment(content)
                start, end = original[tag]
                rebuilt = rebuilt[:start] + content + rebuilt[end:]
            if rebuilt != source:
                raise ValueError("Only helpers, proofs and code may change")
            errors = source_errors(source, opaque_elements=instance.is_file())
            if errors:
                raise ValueError("Source check failed:\n" + "\n".join(errors))
            self.results_dir.mkdir(parents=True, exist_ok=True)
            work = Path(tempfile.mkdtemp(prefix="spark_", dir=self.results_dir.resolve()))
            result["file"] = str(work / "candidate.ada")
            (work / "candidate.ada").write_text(source)
            (work / "template.ada").write_text(template)
            shutil.copyfile(problem / "spark.gpr", work / "spark.gpr")
            env = {**os.environ, "SPARK_SOURCE_DIR": str(work / "src"), "SPARKLIB_INSTALLED": "False"}
            library = self.cfg.get("local", {}).get("sparklib_path")
            if self.method == "local":
                library = Path(library or "sparklib").resolve()
                if not re.search(r'^version\s*=\s*"16\.1\.0"\s*$',
                                 (library / "alire.toml").read_text(), re.M):
                    raise ValueError("SPARKlib 16.1.0 source directory is required")
                env["GPR_PROJECT_PATH"] = str(library) + os.pathsep + env.get("GPR_PROJECT_PATH", "")
            output, stderr = [], []

            def run(argv, require_success=True):
                """Capture one bounded tool invocation and retain its diagnostics."""
                proc = subprocess.run(self._command(work, argv), cwd=work, env=env,
                                      capture_output=True, text=True, timeout=self.timeout)
                output.append(proc.stdout)
                stderr.append(proc.stderr)
                result["raw"] = {"stdout": "\n".join(output), "stderr": "\n".join(stderr),
                                 "returncode": proc.returncode}
                if proc.returncode and require_success:
                    if argv[0] == "gnatchop" and "candidate.ada" in argv:
                        raise ValueError("Invalid Ada or separate compilation units; "
                                         "put nested packages inside helpers, proofs or code.")
                    raise ValueError(f"{argv[0]} exited with code {proc.returncode}")
                return proc.stdout

            for name, target in (("template", "expected"), ("candidate", "src")):
                (work / target).mkdir()
                run(["gnatchop", "-gnat2022", name + ".ada", target])
            expected = {p.name for p in (work / "expected").iterdir()}
            actual = {p.name for p in (work / "src").iterdir()}
            if not expected or actual != expected:
                raise ValueError("Separate compilation units are forbidden; put nested packages "
                                 "inside helpers, proofs or code.")
            generic_unit = instance_unit = None
            if instance.is_file():
                shutil.copyfile(instance, work / "instance.ada")
                run(["gnatchop", "-gnat2022", "instance.ada", "src"])
                actual = {p.name for p in (work / "src").iterdir()}
                generic_unit, instance_unit = spec, spec + "_verification"
            version = run(["gnatprove", "--version"])
            if not re_version(version):
                raise ValueError("FSF GNATprove 16.1.0 is required")
            for target in ("expected", "src"):
                names = work / "names" / target
                pad_units(work / target, names / "src")
                shutil.copyfile(problem / "spark.gpr", names / "spark.gpr")
                resolved = subprocess.run(
                    self._command(work, ["gnatprove", "-P", f"names/{target}/spark.gpr",
                                         "--mode=check", "-XSPARK_SOURCE_DIR=src"]),
                    cwd=work, env=env, capture_output=True, text=True, timeout=self.timeout).returncode == 0
                if not resolved and target == "expected":
                    raise ValueError("Cannot resolve the template's names")
            if resolved:
                errors = reference_errors(work / "expected", work / "src",
                                          *(work / "names" / target / "obj/gnatprove"
                                            for target in ("expected", "src")))
                if errors:
                    raise ValueError("The answer changes what the fixed text means:\n" + "\n".join(errors))
            run(["gnatprove", "-P", "spark.gpr", "--output-header", "--proof-warnings=on"],
                require_success=False)
            checks, errors = proof_results(work / "obj", {Path(p).stem for p in actual},
                                          generic_unit, instance_unit, work / "src")
            errors += state_errors(work / "obj/gnatprove", work / "src",
                                   {Path(p).stem for p in actual} - {generic_unit})
            for stream in ("stdout", "stderr"):
                errors += warning_errors(result["raw"][stream])
            if not resolved:
                errors.insert(0, "GNATprove cannot resolve the answer's names")
            if result["raw"]["returncode"]:
                errors.insert(0, f"GNATprove exited with code {result['raw']['returncode']}")
            result["checks"] = checks
            result["ok"] = not errors
            result["reason"] = "\n".join(errors) if errors else f"Verified {checks} checks"
        except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
            result["reason"] = str(exc)
        finally:
            result["reason"] = feedback_text(result["reason"], work)
            if result["raw"]:
                for stream in ("stdout", "stderr"):
                    result["raw"][stream] = feedback_text(result["raw"][stream], work)
            if work and not keep_workdir:
                shutil.rmtree(work)
                result["file"] = ""
        return result


def re_version(output):
    """Recognize the pinned FSF GNATprove release banner."""
    return bool(re.search(r"\bFSF\s+16\.1(?:\.0)?(?![\d.])\b", output))
