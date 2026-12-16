"""Check explicit reruns retain earlier evidence while satisfying clean-head gates."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from difftest.harness.run import collect, gate_record, run, submit


class SmokeRetryTests(unittest.TestCase):
    """Exercise the driver without submitting external actions."""

    def setUp(self):
        """Build passed smokes whose executable sources survive a head change."""
        self.result = {"status": "pass", "head_sha": "before", "clean_worktree": True,
                       "action_wall_seconds": 1, "action_deadline_seconds": 300,
                       "non_contract_exception_check": {"passed": True}}
        self.jobs = {"smoke-" + arm: [{"arm": arm, "smoke": True, "shard": 0,
                     "sources": {"source": "unchanged"}, "result": copy.deepcopy(self.result)}]
                     for arm in ("lean", "spark")}

    def drive(self, state, phase, retries):
        """Run checkpoint orchestration with bounded in-memory submission and collection."""
        args = Namespace(state=state, phase=phase, problem="binary_search", seed=157, tick=239,
                         action_deadline=300, deadline_reason=None, sparklib=Path("sparklib"),
                         retry=retries, rerun_batch=False)
        def collected(job):
            """Return the selected environment's successful current-head action evidence."""
            return {**self.result, "head_sha": "after",
                    "environment": "lean" if job in {"lean", "tests"} else "spark-fsf",
                    "revision": "1.0.0" if job in {"lean", "tests"} else "1.1.0"}
        with patch("difftest.harness.run.provenance", return_value={"head_sha": "after", "clean_worktree": True}), \
             patch("difftest.harness.run.sources", return_value={"source": "unchanged"}), \
             patch("difftest.harness.run.library_payload", return_value="payload"), \
             patch("difftest.harness.run.submit", side_effect=lambda args, arm, *rest, **options: arm) as submit, \
             patch("difftest.harness.run.collect", side_effect=collected):
            status = run(args)
            self.submissions = submit.call_args_list
        return status, submit.call_count

    def test_lost_operation_is_explicitly_retryable_without_losing_attempts(self):
        """A permanently missing operation can be resubmitted while its evidence remains visible."""
        self.jobs["smoke-lean"][-1]["result"].update(status="operation_lost", head_sha="after", action_wall_seconds=None)
        original = copy.deepcopy(self.jobs)
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory) / "state.json"
            state.write_text(json.dumps({"problem": "binary_search", "seed": 157, "jobs": self.jobs, "steps": []}))
            self.assertEqual(self.drive(state, "smoke", ["smoke-lean", "smoke-spark"]), (0, 2))
            jobs = json.loads(state.read_text())["jobs"]
        for key, attempts in jobs.items():
            self.assertEqual(len(attempts), 2)
            self.assertEqual(attempts[0], original[key][0])
            self.assertEqual(attempts[-1]["result"]["status"], "pass")

    def test_lost_batch_and_unit_items_resubmit_without_cache(self):
        """Lost judge and unit actions request fresh execution while ordinary failures keep their cache policy."""
        smokes = copy.deepcopy(self.jobs)
        for key in ("lean-0", "spark-0", "control-0", "tests"):
            for failure in ("operation_lost", "action_error"):
                with self.subTest(key=key, failure=failure), tempfile.TemporaryDirectory() as directory:
                    self.jobs = copy.deepcopy(smokes)
                    for arm in ("lean", "spark", "control", "tests"):
                        for shard in range(1 if arm == "tests" else 5):
                            name = "tests" if arm == "tests" else f"{arm}-{shard}"
                            self.jobs[name] = [{"arm": arm, "shard": shard, "smoke": False,
                                "sources": {"source": "unchanged"}, "result": copy.deepcopy(self.result)}]
                    self.jobs[key][-1]["result"].update(status=failure, head_sha="after", action_wall_seconds=None)
                    original = copy.deepcopy(self.jobs[key][0])
                    state = Path(directory) / "state.json"
                    state.write_text(json.dumps({"problem": "binary_search", "seed": 157,
                                                 "jobs": self.jobs, "steps": []}))
                    self.assertEqual(self.drive(state, "tests" if key == "tests" else "batch", [key]), (0, 1))
                    self.assertEqual(self.submissions[0].kwargs["no_cache"], failure == "operation_lost")
                    attempts = json.loads(state.read_text())["jobs"][key]
                    self.assertEqual(len(attempts), 2)
                    self.assertEqual(attempts[0], original)
                    self.assertEqual(attempts[-1]["result"]["status"], "pass")

    def test_passed_smokes_rerun_at_later_head_and_keep_attempts(self):
        """Unchanged-source smokes can rerun after a rebase and satisfy the later-head gate."""
        original = copy.deepcopy(self.jobs)
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory) / "state.json"
            state.write_text(json.dumps({"problem": "binary_search", "seed": 157, "jobs": self.jobs, "steps": []}))
            self.assertEqual(self.drive(state, "smoke", ["smoke-lean", "smoke-spark"]), (0, 2))
            jobs = json.loads(state.read_text())["jobs"]
        evidence = []
        for key, attempts in jobs.items():
            self.assertEqual(len(attempts), 2)
            self.assertEqual(attempts[0], original[key][0])
            self.assertEqual(attempts[1]["sources"], attempts[0]["sources"])
            self.assertEqual(attempts[1]["result"]["head_sha"], "after")
            self.assertIsNone(attempts[1]["case_ids"])
            evidence.extend({"item": key, "attempt": i, **attempt} for i, attempt in enumerate(attempts, 1))
        evidence.extend({"item": key, "result": {**self.result, "head_sha": "after"}}
                        for key in ("lean-0", "spark-0", "control-0", "tests"))
        self.assertTrue(gate_record([{"input_index": 0}], evidence,
                                   {"control_caught": True, "case_errors": []})["passed"])

    def test_clean_smokes_reuse_identical_inputs_in_the_same_environment(self):
        """A different commit cannot invalidate an executed smoke with identical arm inputs."""
        evidence = []
        for arm in ("lean", "spark", "control"):
            result = {**self.result, "head_sha": "after", "environment": arm, "revision": "1.0.0"}
            evidence.append({"item": arm + "-0", "sources": {"source": "unchanged"}, "result": result})
            if arm != "control":
                evidence.append({"item": "smoke-" + arm, "sources": {"source": "unchanged"},
                                 "result": {**result, "head_sha": "before"}})
        evidence.append({"item": "tests", "result": {**self.result, "head_sha": "after"}})
        summary = {"control_caught": True, "case_errors": []}
        gate = gate_record([{"input_index": 0}], evidence, summary)
        self.assertTrue(gate["passed"], gate["failures"])
        self.assertEqual(len(gate["retained_smokes"]), 2)
        for field, value in (("sources", {"source": "changed"}), ("environment", "different"),
                             ("revision", "2.0.0"), ("clean_worktree", False),
                             ("action_wall_seconds", 301), ("action_wall_seconds", None),
                             ("action_deadline_seconds", 600)):
            changed = copy.deepcopy(evidence)
            if field == "sources":
                changed[1][field] = value
            else:
                changed[1]["result"][field] = value
            self.assertFalse(gate_record([{"input_index": 0}], changed, summary)["passed"])

    def test_passed_batch_retry_still_requires_changed_sources(self):
        """The smoke exception leaves passed judge-shard retry rules intact."""
        self.jobs["lean-0"] = [{"arm": "lean", "smoke": False, "shard": 0,
                               "sources": {"source": "unchanged"}, "result": self.result}]
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory) / "state.json"
            state.write_text(json.dumps({"problem": "binary_search", "seed": 157, "jobs": self.jobs, "steps": []}))
            with patch("difftest.harness.run.submit", side_effect=AssertionError("unexpected submission")):
                with self.assertRaisesRegex(ValueError, "retry requires"):
                    self.drive(state, "batch", ["lean-0"])


class CollectionTests(unittest.TestCase):
    """Distinguish permanently lost operations from recoverable collection failures."""

    def test_only_grid_lost_operation_errors_are_terminal(self):
        """Transport errors stay pending while the CLI's lost-operation error permits resubmission."""
        for code, cause, status in ((125, "operation is gone", "operation_lost"),
                                    (125, "connection interrupted", "uncollected"),
                                    (1, "operation is gone", "uncollected")):
            with self.subTest(code=code, cause=cause), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                manifest = root / ".grid/jobs/job-test/manifest.json"
                manifest.parent.mkdir(parents=True)
                manifest.write_text(json.dumps({"sha": "head", "dirty": False, "collected": False,
                    "environment": "lean", "environment_revision": "1.0.0", "timeout": 300}))
                with patch("difftest.harness.run.ROOT", root), \
                     patch("difftest.harness.run.command", return_value=SimpleNamespace(
                         returncode=code, stderr=cause, stdout="")):
                    result = collect("job-test")
                self.assertEqual(result["status"], status)
                self.assertEqual(result["cause"], cause)
                self.assertEqual(result.get("collection_exit_code"), 125 if status == "operation_lost" else None)

    def test_explicit_smoke_retry_can_bypass_action_cache(self):
        """A requested fresh smoke action retains the designed CPU and deadline settings."""
        args = Namespace(problem="binary_search", seed=157, action_deadline=300)
        for arm, selector, no_cache in ((arm, selector, no_cache)
                                        for arm, selector in (("lean", "lean@1"), ("spark", "fsf@1"), ("control", "fsf@1"))
                                        for no_cache in (False, True)):
            with self.subTest(arm=arm, no_cache=no_cache), \
                 patch("difftest.harness.run.command", return_value=SimpleNamespace(
                     returncode=0, stdout="job-abcdef\n", stderr="")) as command:
                self.assertEqual(submit(args, arm, 0, True, "payload", no_cache=no_cache), "job-abcdef")
                argv = command.call_args.args[0]
                self.assertEqual(argv[argv.index("--tools") + 1], selector)
                self.assertEqual("--no-cache" in argv, no_cache)
                self.assertEqual(argv[argv.index("--up-to") + 1], "1")
                self.assertEqual(argv[argv.index("--timeout") + 1], "300")


if __name__ == "__main__":
    unittest.main()
