"""Regression checks for baseline failure recovery and result provenance."""

import argparse
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location("baseline", Path(__file__).with_name("check.py"))
baseline = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(baseline)


class BaselineTests(unittest.TestCase):
    """Exercise transport failures and retries without submitting Lean actions."""

    def test_major_environment_pin(self):
        """Accept resolved minor revisions while enforcing major-only requests."""
        self.assertEqual(baseline.major_tools("lean@1"), "lean@1")
        with patch.object(baseline.sys, "argv", ["check.py", "smoke", "--state", "checkpoint.json"]), \
                patch.object(baseline, "run", return_value=0) as run:
            self.assertEqual(baseline.main(), 0)
        self.assertEqual(run.call_args.args[0].tools, "lean@1")
        for value in ("lean@1.0.0", "lean@1.0", "lean"):
            with self.assertRaises(argparse.ArgumentTypeError):
                baseline.major_tools(value)
        for revision in ("1.0.0", "1.2.3"):
            self.assertTrue(baseline.environment_matches("lean@1", {
                "environment": "lean", "environment_revision": revision}))
        self.assertFalse(baseline.environment_matches("lean@1", {
            "environment": "lean", "environment_revision": "2.0.0"}))

    def test_warning_quotes_and_errors(self):
        """Accept observed sorry quoting while retaining other warnings and errors."""
        for quoted in ("`sorry`", "'sorry'", "‘sorry’"):
            self.assertEqual(baseline.diagnostic_status(0, "file:1:1: warning: declaration uses " + quoted),
                             "sorry_only")
        self.assertEqual(baseline.diagnostic_status(0, "warning: unused variable"), "warnings")
        self.assertEqual(baseline.diagnostic_status(1, "error: unknown identifier"), "elaboration_error")
        self.assertEqual(baseline.diagnostic_status(-9, ""), "crash")

    def test_compatibility_copy_preserves_original(self):
        """Apply the single prelude to a temporary copy of a failing original only."""
        original = b"import Mathlib\n\ndef example := List.Sorted\n"
        prelude = (baseline.ROOT / baseline.PRELUDE).read_bytes()
        combined = baseline.compatibility_source(original, prelude)
        self.assertEqual(combined.replace(prelude + b"\n", b"", 1), original)
        self.assertEqual(combined.count(b"def List.Sorted := @List.Pairwise"), 1)
        self.assertIsNone(baseline.compatibility("binary_search"))
        self.assertEqual(baseline.COMPATIBILITY_PROBLEMS,
                         {"bubble_sort", "insertion_sort", "k_smallest", "merge_sort", "quick_sort"})
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "algoveri_data/bubble_sort/lean_spec.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(original)
            target = root / baseline.PRELUDE
            target.parent.mkdir(parents=True)
            target.write_bytes(prelude)

            def lean(argv, timeout=None):
                """Inspect the temporary file supplied to the simulated Lean process."""
                if argv == ["lean", "--version"]:
                    return subprocess.CompletedProcess(argv, 0, "Lean (version 4.36.0)", "")
                self.assertEqual((root / argv[1]).read_bytes(), combined)
                return subprocess.CompletedProcess(argv, 0, "", "")

            with patch.object(baseline, "ROOT", root), patch.object(baseline, "command", side_effect=lean), \
                    patch.dict(baseline.os.environ, {"GRID_MATHLIB_VERSION": "v4.36.0",
                               "GRID_MATHLIB_ROOT": directory, "LEAN_PATH": directory}), \
                    redirect_stdout(io.StringIO()) as output:
                baseline.worker("bubble_sort", "4.36.0")
            result = json.loads(output.getvalue())
            self.assertEqual(result["status"], "pass")
            self.assertEqual(result["compatibility_prelude"]["definition"], "def List.Sorted := @List.Pairwise")
            self.assertEqual(source.read_bytes(), original)

    def test_terminal_vs_collection_failure(self):
        """Keep timeout, crash, malformed output and unfinished collection distinct."""
        record = {"sha": "actual-head", "dirty": False, "environment": "lean",
                  "environment_revision": "1.0.0", "collected": True, "exit_code": 0}
        cases = [({"status_code": 4}, "timeout"), ({"exit_code": 137}, "crash"),
                 ({"collected": False}, "uncollected"), ({}, "protocol_error")]
        for updates, expected in cases:
            with patch.object(baseline, "manifest", return_value={**record, **updates}), patch.object(
                    baseline, "command", return_value=subprocess.CompletedProcess([], 125, "", "failure")):
                result = baseline.collect("job-test", "problem")
            self.assertEqual(result["status"], expected)
            self.assertEqual(result["head_sha"], "actual-head")
        with patch.object(baseline, "manifest", side_effect=FileNotFoundError), patch.object(
                baseline, "command", return_value=subprocess.CompletedProcess([], 125, "", "failure")):
            self.assertEqual(baseline.collect("job-missing", "problem")["status"], "uncollected")

    def test_git_failure_is_not_clean(self):
        """Reject unavailable git evidence rather than claiming a clean worktree."""
        with patch.object(baseline, "command", return_value=subprocess.CompletedProcess([], 1, "", "git failed")):
            with self.assertRaisesRegex(RuntimeError, "git check failed"):
                baseline.provenance()

    def test_retry_and_collection_only(self):
        """Resubmit one failed item, preserve successes, and re-collect unfinished jobs."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for problem in ("good", "bad"):
                source = root / "algoveri_data" / problem / "lean_spec.lean"
                source.parent.mkdir(parents=True)
                source.write_text("sorry\n")
            hashes = {p: baseline.hashlib.sha256(b"sorry\n").hexdigest() for p in ("bad", "good")}
            state = {"schema": 2, "tools": "lean@1", "version": "4.36.0", "sources": hashes,
                     "smoke": {"result": {"status": "pass"}}, "steps": [], "jobs": {
                         "good": [{"job_id": "job-good", "result": {"status": "sorry_only",
                                  "head_sha": "old-head", "clean_worktree": True,
                                  "grid_environment": "lean", "grid_revision": "1.0.0"}}],
                         "bad": [{"job_id": "job-bad", "result": {"status": "timeout",
                                  "head_sha": "failed-head", "cause": "first timeout"}}]}}
            path = root / "state.json"
            baseline.save(path, state)
            args = argparse.Namespace(phase="batch", state=path, tools="lean@1", version="4.36.0",
                                      retry=["bad"])
            result = {"status": "sorry_only", "head_sha": "new-head", "clean_worktree": True,
                      "source_sha256": hashes["bad"]}
            checked = {"head_sha": "new-head", "clean_worktree": True, "git_status_porcelain": ""}
            with patch.object(baseline, "ROOT", root), patch.object(baseline, "provenance", return_value=checked), \
                    patch.object(baseline, "submit", return_value="job-retry") as submitted, \
                    patch.object(baseline, "collect", return_value=result), redirect_stdout(io.StringIO()):
                self.assertEqual(baseline.run(args), 0)
            submitted.assert_called_once()
            saved = json.loads(path.read_text())
            self.assertEqual(len(saved["jobs"]["bad"]), 2)
            self.assertEqual(saved["jobs"]["good"][0]["result"]["head_sha"], "old-head")
            report = root / "report.md"
            baseline.report(argparse.Namespace(state=path, output=report))
            self.assertIn("old-head", report.read_text())
            self.assertIn("new-head", report.read_text())
            self.assertIn("failed-head", report.read_text())
            self.assertIn("first timeout", report.read_text())
            self.assertIn("bad: attempt 2", report.read_text())
            self.assertIn("Grid environment selector: `lean@1`", report.read_text())
            self.assertIn("Recorded environment resolutions: `lean` revision `1.0.0`", report.read_text())
            saved["jobs"]["bad"][-1]["result"] = {"status": "uncollected"}
            baseline.save(path, saved)
            args.retry = []
            with patch.object(baseline, "ROOT", root), patch.object(baseline, "provenance", return_value=checked), \
                    patch.object(baseline, "submit") as submitted, \
                    patch.object(baseline, "collect", return_value={"status": "uncollected", "clean_worktree": True}), \
                    patch.object(baseline.time, "monotonic", side_effect=[0, 12]), \
                    patch.object(baseline, "command", return_value=subprocess.CompletedProcess([], 0, "", "")) as cost, \
                    redirect_stdout(io.StringIO()) as output:
                self.assertEqual(baseline.run(args), 1)
            submitted.assert_not_called()
            self.assertIn('"uncollected": 1', output.getvalue())
            self.assertEqual(cost.call_args.args[0][4], "0 actions submitted; 0 collected")

    def test_missing_item_does_not_abort_collection_pool(self):
        """Collect an independent successful result when another item raises."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for problem in ("bad", "good"):
                source = root / "algoveri_data" / problem / "lean_spec.lean"
                source.parent.mkdir(parents=True)
                source.write_text("sorry\n")
            state = {"schema": 2, "tools": "lean@1", "version": "4.36.0", "steps": [],
                     "smoke": {"result": {"status": "pass"}},
                     "sources": {p: baseline.hashlib.sha256(b"sorry\n").hexdigest() for p in ("bad", "good")},
                     "jobs": {p: [{"job_id": "job-" + p}] for p in ("bad", "good")}}
            path = root / "state.json"
            baseline.save(path, state)

            def collect(job, problem):
                """Simulate one missing manifest and one completed action."""
                if problem == "bad":
                    raise FileNotFoundError
                return {"status": "pass", "clean_worktree": True}

            args = argparse.Namespace(phase="batch", state=path, tools="lean@1", version="4.36.0", retry=[])
            with patch.object(baseline, "ROOT", root), patch.object(baseline, "provenance", return_value={
                    "head_sha": "collect-head", "clean_worktree": True}), \
                    patch.object(baseline, "collect", side_effect=collect), redirect_stdout(io.StringIO()):
                self.assertEqual(baseline.run(args), 1)
            saved = json.loads(path.read_text())
            self.assertEqual(saved["jobs"]["bad"][-1]["result"]["status"], "uncollected")
            self.assertEqual(saved["jobs"]["good"][-1]["result"]["status"], "pass")

    def test_cost_failure_preserves_primary_error(self):
        """Keep the original run exception when final cost logging also fails."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "state.json"
            args = argparse.Namespace(phase="batch", state=path, tools="lean@1", version="4.36.0", retry=[])
            with patch.object(baseline, "provenance", return_value={"head_sha": "head", "clean_worktree": True}), \
                    patch.object(baseline.time, "monotonic", side_effect=[0, 12]), \
                    patch.object(baseline, "command", return_value=subprocess.CompletedProcess([], 1, "", "ledger failure")), \
                    redirect_stderr(io.StringIO()) as errors:
                with self.assertRaisesRegex(RuntimeError, "successful bounded smoke required"):
                    baseline.run(args)
            self.assertIn("ledger failure", errors.getvalue())
            self.assertEqual(json.loads(path.read_text())["steps"][-1]["cost_error"], "ledger failure")

    def test_smoke_uses_submission_provenance_and_logs_own_cost(self):
        """Generate smoke timing metadata at the submitting head and log it once."""
        state = {"steps": [{"phase": "smoke", "head_sha": "collector", "clean_worktree": True}],
                 "smoke": {"result": {"head_sha": "submitter", "clean_worktree": True,
                                      "submission_wall_seconds": 18.215}}}
        step = baseline.smoke_step(state)
        self.assertEqual(state["steps"][0]["head_sha"], "submitter")
        self.assertEqual(state["steps"][0]["collection_head_sha"], "collector")
        self.assertEqual(step["timing"], "grid manifest created to worker_completed")
        with patch.object(baseline, "command", return_value=subprocess.CompletedProcess([], 0, "", "")) as cost:
            for unused in range(2):
                self.assertIsNone(baseline.log_cost(step, "lean-baseline-smoke-action", "1 action", 18.215))
        cost.assert_called_once_with(["cost-row", "-r", "algoveri", "lean-baseline-smoke-action", "1 action", "18.215"])

    def test_report_exports_are_reproducible(self):
        """Regenerate both committed artifact formats without changing evidence."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            first_md, first_json = root / "first.md", root / "first.json"
            second_md, second_json = root / "second.md", root / "second.json"
            baseline.report(argparse.Namespace(state=baseline.ROOT / "difftest/lean_baseline/results.json",
                                              output=first_md, json_output=first_json))
            baseline.report(argparse.Namespace(state=first_json, output=second_md, json_output=second_json))
            self.assertEqual(first_md.read_bytes(), second_md.read_bytes())
            self.assertEqual(first_json.read_bytes(), second_json.read_bytes())
            self.assertIn("bubble_sort: attempt 1", first_md.read_text())
            self.assertEqual(first_md.read_bytes(), (baseline.ROOT / "difftest/lean_baseline/results.md").read_bytes())
            self.assertEqual(first_json.read_bytes(), (baseline.ROOT / "difftest/lean_baseline/results.json").read_bytes())


if __name__ == "__main__":
    unittest.main()
