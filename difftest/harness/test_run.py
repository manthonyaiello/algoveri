"""Check explicit reruns retain earlier evidence while satisfying clean-head gates."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from difftest.harness.run import gate_record, run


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
                    "environment": "lean" if job == "lean" else "spark-fsf",
                    "revision": "1.0.0" if job == "lean" else "5.0.0"}
        with patch("difftest.harness.run.provenance", return_value={"head_sha": "after", "clean_worktree": True}), \
             patch("difftest.harness.run.sources", return_value={"source": "unchanged"}), \
             patch("difftest.harness.run.library_payload", return_value="payload"), \
             patch("difftest.harness.run.submit", side_effect=lambda args, arm, *rest: arm) as submit, \
             patch("difftest.harness.run.collect", side_effect=collected):
            status = run(args)
        return status, submit.call_count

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


if __name__ == "__main__":
    unittest.main()
