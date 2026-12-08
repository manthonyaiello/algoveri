"""Regression checks for baseline failure recovery and result provenance."""

import argparse
from contextlib import redirect_stdout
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
                         "bad": [{"job_id": "job-bad", "result": {"status": "timeout"}}]}}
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
            self.assertEqual(cost.call_args.args[0][4], "0 submitted 0 collected")


if __name__ == "__main__":
    unittest.main()
