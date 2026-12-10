"""Regression checks for coverage, protocol failures and disagreement accounting."""

import copy
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import patch

from difftest.harness.run import ada_code, compare, compare_runs, gate_record, merged_records, report, retry_cases, run, sources_match
from difftest.harness.worker import ROOT, adapter, case_results, lean_process, run_case, spark_record, verify_ids


class GeneratorTests(unittest.TestCase):
    """Check the generator retains the cases needed to expose contract differences."""

    def setUp(self):
        """Load the pilot adapter and deterministic default population."""
        self.module = adapter("binary_search")
        self.cases = list(self.module.generate())

    def test_seed_reproduction(self):
        """The same seed reproduces cases, while another seed changes random inputs."""
        self.assertEqual(self.cases, list(self.module.generate(157)))
        self.assertNotEqual(self.cases, list(self.module.generate(158)))

    def test_input_and_candidate_coverage(self):
        """Every sorted input has its unique correct boundary and nearby wrong candidates."""
        inputs = {}
        for case in self.cases:
            inputs.setdefault(case["input_index"], []).append(case)
            seq = list(map(int, case["input"]["seq"]))
            target = int(case["input"]["target"])
            self.assertEqual(seq, sorted(seq))
            correct = sum(x < target for x in seq)
            self.assertEqual(correct, int(case["correct"]))
        self.assertEqual(len(inputs), 80)
        for cases in inputs.values():
            candidates = [int(case["candidate"]) for case in cases]
            correct = int(cases[0]["correct"])
            self.assertEqual(candidates.count(correct), 1)
            self.assertIn(correct + 1, candidates)
            self.assertIn(0, candidates)
            self.assertIn(len(cases[0]["input"]["seq"]), candidates)
        self.assertEqual(len({c["id"] for c in self.cases}), len(self.cases))

    def test_machine_bounds_are_retained(self):
        """Out-of-range sequences, targets and results remain in the generated population."""
        bounds = {"Int32": [-(2**31), 2**31 - 1], "Natural": [0, 2**31 - 1]}
        fields = {entry["field"].split("[")[0] for case in self.cases
                  for entry in self.module.machine_bounds(case, bounds)}
        self.assertEqual(fields, {"input.seq", "input.target", "candidate"})
        self.assertTrue(any(not c["input"]["seq"] for c in self.cases))
        self.assertTrue(any(len(set(c["input"]["seq"])) < len(c["input"]["seq"])
                            for c in self.cases))

    def test_wire_preserves_values_and_empty_sequences(self):
        """The line protocol retains IDs, signed values and empty sequences."""
        wire = self.module.encode_spark(self.module.smoke_cases())
        self.assertEqual(wire.splitlines()[:5], ["smoke-accept", "0", "0", "1", "0"])
        case = {"id": "empty", "candidate": "0", "input": {"target": "-1", "seq": []}}
        self.assertEqual(self.module.encode_spark([case]), "empty\n0\n-1\n0\n")


class ComparisonTests(unittest.TestCase):
    """Check genuine predicate changes and controls cannot be hidden by bookkeeping."""

    def setUp(self):
        """Create a minimal valid input with a correct and an incorrect candidate."""
        self.cases = [{"id": "correct", "candidate": "0", "correct": "0"},
                      {"id": "wrong", "candidate": "1", "correct": "0"}]
        self.arms = {arm: [{"id": "correct", "pre": True, "post": True},
                           {"id": "wrong", "pre": True, "post": False}]
                     for arm in ("lean", "spark", "control")}
        self.arms["control"][1]["post"] = True

    def test_control_is_detected(self):
        """A bounds-only judge accepting a wrong candidate is caught."""
        result = compare(self.cases, self.arms)
        self.assertTrue(result["control_caught"])
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["control_disagreements"][0]["id"], "wrong")

    def test_precondition_disagreement(self):
        """An added representable-input precondition is reported as a disagreement."""
        self.arms["spark"][0].update(pre=False, post=None)
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"][0]["id"], "correct")

    def test_all_postcondition_disagreements(self):
        """Both false rejection and false acceptance appear in the report."""
        self.arms["spark"][0]["post"] = False
        self.arms["spark"][1]["post"] = True
        result = compare(self.cases, self.arms)
        self.assertEqual([v["id"] for v in result["disagreements"]], ["correct", "wrong"])

    def test_machine_bounds_are_separate(self):
        """A documented machine-type exclusion cannot become a spec disagreement."""
        self.arms["spark"][1].update(pre=None, post=None, bounds=[{"field": "candidate"}])
        result = compare(self.cases, self.arms)
        self.assertEqual(result["disagreements"], [])
        self.assertEqual(result["machine_bounds"][0]["id"], "wrong")

    def test_missing_duplicate_and_unexpected_ids_fail(self):
        """Every arm must cover each case exactly once."""
        for records in (self.arms["spark"][:1], self.arms["spark"] * 2,
                        [{"id": "unexpected", "pre": True, "post": True}]):
            with self.subTest(records=records), self.assertRaises(ValueError):
                verify_ids(self.cases, records)

    def test_invalid_predicate_protocol_fails(self):
        """Missing decisions and evaluating a postcondition after rejection fail closed."""
        for pre, post in ((True, None), (False, True), ("true", True), (True, "false")):
            records = copy.deepcopy(self.arms["spark"])
            records[0].update(pre=pre, post=post)
            with self.subTest(pre=pre, post=post), self.assertRaises(ValueError):
                verify_ids(self.cases, records)

    def test_oracle_and_generator_errors_fail(self):
        """An invalid generated input or incorrect oracle cannot be reported as agreement."""
        for pre, post in ((False, None), (True, False)):
            arms = copy.deepcopy(self.arms)
            arms["lean"][0].update(pre=pre, post=post)
            with self.subTest(pre=pre, post=post), self.assertRaises(ValueError):
                compare(self.cases, arms)

    def test_surviving_control_is_visible(self):
        """The comparison identifies when the seeded control has no distinguishing case."""
        self.arms["control"] = copy.deepcopy(self.arms["lean"])
        self.assertFalse(compare(self.cases, self.arms)["control_caught"])

    def test_control_precondition_change_does_not_count_as_weakening(self):
        """A rejected input cannot stand in for acceptance of an incorrect boundary."""
        self.arms["control"] = copy.deepcopy(self.arms["lean"])
        self.arms["control"][0].update(pre=False, post=None)
        result = compare(self.cases, self.arms)
        self.assertEqual(len(result["control_disagreements"]), 1)
        self.assertFalse(result["control_caught"])


class ProvenanceTests(unittest.TestCase):
    """Check stale executable sources fail without discarding comment-only work."""

    def test_changed_judge_source_fails(self):
        """A saved result cannot silently judge a changed Lean restatement."""
        attempt = {"arm": "lean", "smoke": False, "sources": {"judge.lean": "old"}}
        with patch("difftest.harness.run.sources", return_value={"judge.lean": "new"}):
            self.assertFalse(sources_match(attempt, "binary_search"))

    def test_ada_documentation_preserves_code_comparison(self):
        """Full-line documentation is ignored, while code and string literals remain significant."""
        before = b'procedure P;\n'
        after = b'procedure P;\n--  Describe P.\n\n'
        self.assertEqual(ada_code(before), ada_code(after))
        self.assertNotEqual(ada_code(before), ada_code(b'procedure Q;\n'))
        self.assertNotEqual(ada_code(b'Put_Line ("-- first");'),
                            ada_code(b'Put_Line ("-- second");'))


class RecoveryTests(unittest.TestCase):
    """Check errors remain local to their case and retries preserve good records."""

    def test_exception_preserves_neighbors(self):
        """An unexpected exception between good cases produces three independent records."""
        cases = [{"id": name} for name in ("before", "broken", "after")]
        def judge(case):
            """Simulate one crashed judge invocation among successful invocations."""
            if case["id"] == "broken":
                raise RuntimeError("process crashed")
            return {"id": case["id"], "pre": True, "post": True}
        records = case_results(cases, judge)
        self.assertEqual([record["id"] for record in records], ["before", "broken", "after"])
        self.assertEqual(records[1]["error"], "RuntimeError")
        self.assertTrue(records[0]["post"] and records[2]["post"])
        verify_ids(cases, records)

    def test_malformed_verdict_preserves_neighbors(self):
        """A malformed protocol record is a case error rather than a shard failure."""
        cases = [{"id": name} for name in ("before", "broken", "after")]
        records = case_results(cases, lambda c: {"id": c["id"], "pre": True,
                              "post": None if c["id"] == "broken" else True})
        self.assertEqual(records[1]["error"], "ValueError")
        self.assertTrue(records[2]["post"])

    def test_error_retry_retains_good_records(self):
        """Retrying a failed case merges its repaired verdict with previous good work."""
        good = {"id": "good", "pre": True, "post": True}
        error = {"id": "broken", "pre": None, "post": None, "error": "RuntimeError"}
        repaired = {"id": "broken", "pre": True, "post": False}
        attempts = [{"result": {"verdicts": [good, error]}}, {"result": {"verdicts": [repaired]}}]
        self.assertEqual(merged_records(attempts), [good, repaired])
        attempts.append({"result": {"verdicts": [{**good, "post": False}]}})
        with self.assertRaises(ValueError):
            merged_records(attempts)

    def test_ada_error_is_not_a_precondition_failure(self):
        """An unrelated Ada exception remains separate from a rejected contract."""
        record = spark_record("BOUNDS -1 1 0 1\nVERDICT broken error PROGRAM_ERROR\n")
        self.assertIsNone(record["pre"])
        self.assertEqual(record["error"], "PROGRAM_ERROR")

    def test_comparison_preserves_cases_around_errors(self):
        """A case error remains visible without hiding a different case's disagreement."""
        cases = [{"id": name, "candidate": "0", "correct": "0"} for name in ("broken", "other")]
        normal = [{"id": c["id"], "pre": True, "post": True} for c in cases]
        arms = {arm: copy.deepcopy(normal) for arm in ("lean", "spark", "control")}
        arms["spark"][0].update(pre=None, post=None, error="RuntimeError")
        arms["spark"][1].update(post=False)
        result = compare(cases, arms)
        self.assertEqual(result["case_errors"][0]["id"], "broken")
        self.assertEqual(result["disagreements"][0]["id"], "other")

    def test_precondition_input_count_deduplicates_candidates(self):
        """Precondition counts measure distinct inputs rather than their candidate outputs."""
        cases = [{"id": name, "input_index": 0, "candidate": "0", "correct": "0"}
                 for name in ("first", "second")]
        records = [{"id": c["id"], "pre": True, "post": True} for c in cases]
        rejected = [{"id": c["id"], "pre": False, "post": None} for c in cases]
        result = compare(cases, {"lean": records, "spark": rejected, "control": records})
        self.assertEqual(result["representable_inputs_tested"], 1)
        self.assertEqual(result["representable_inputs_rejected_by_spark_pre"], 1)

    def test_report_replays_only_committed_evidence(self):
        """Portable JSON alone regenerates both files without scratch state or repository queries."""
        data = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        data["gate"] = {"passed": False, "failures": ["untrusted cached gate"]}
        data["spec_comparison"] = {"base": "baseline", "compared_head": "checked-head",
            "before_sha256": "before", "after_sha256": "after", "identical": False}
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data))
            args = Namespace(results=source, output=output)
            with patch("difftest.harness.run.command", side_effect=AssertionError("external command")), \
                 patch("difftest.harness.run.adapter", side_effect=AssertionError("generator")):
                first_status = report(args)
                first = (source.read_bytes(), (output / "results.md").read_bytes())
                self.assertEqual(report(args), first_status)
                self.assertEqual(first, (source.read_bytes(), (output / "results.md").read_bytes()))
            text = (output / "results.md").read_text()
            self.assertNotIn("77/77", text)
            self.assertNotIn("before/after SPARK spec source is identical", text)
            self.assertNotIn("Witness proofs were skipped", text)
            self.assertIn("identical = `False`", text)
            self.assertIn("Representable inputs rejected by SPARK Pre: **0**", text)
            self.assertIn("| Driver |", text)
            self.assertIn("It trusts those records", text)
            self.assertNotIn("untrusted cached gate", text)

    def test_uncaught_control_fails_with_and_without_case_errors(self):
        """An uncaught seeded control always produces a failing gate and preserved evidence."""
        original = json.loads((ROOT / "difftest/results/binary_search/results.json").read_text())
        for has_error in (False, True):
            data = copy.deepcopy(original)
            data["verdicts"]["control"] = copy.deepcopy(data["verdicts"]["lean"])
            if has_error:
                data["verdicts"]["spark"][0].update(pre=None, post=None, error="RuntimeError")
            with self.subTest(has_error=has_error), tempfile.TemporaryDirectory() as directory:
                output = Path(directory)
                source = output / "results.json"
                source.write_text(json.dumps(data))
                self.assertEqual(report(Namespace(results=source, output=output)), 1)
                result = json.loads(source.read_text())
                self.assertFalse(result["gate"]["passed"])
                self.assertIn("seeded control was not caught", result["gate"]["failures"])
                self.assertEqual(bool(result["case_errors"]), has_error)

    def test_production_case_cannot_select_smoke_fixture(self):
        """A production case ID or input flag cannot redirect execution to the fault fixture."""
        argv = ["judge"]
        case = {"id": "smoke-exception", "inject_fault": True}
        with patch("difftest.harness.worker.checked", return_value="production") as invoke:
            self.assertEqual(run_case(argv, ROOT, "payload", case, False), "production")
            invoke.assert_called_once_with(argv, ROOT, "payload", timeout=30, env=None)

    def test_production_sources_have_no_ambient_fault_hook(self):
        """The production Lean and Ada sources cannot read the old fault variable."""
        for path in ("difftest/harness/protocol.lean", "difftest/problems/binary_search/spark_judge.ada"):
            self.assertNotIn("DIFFTEST_FAULT_CASE", (ROOT / path).read_text())

    def test_full_rerun_comparison_records_differences(self):
        """A complete rerun replaces current verdicts while prior differing verdicts remain comparable."""
        cases = [{"id": "a"}]
        before = {"id": "a", "pre": True, "post": True}
        after = {"id": "a", "pre": True, "post": False}
        attempts = [{"result": {"verdicts": [before]}},
                    {"full_population": True, "result": {"verdicts": [after]}}]
        self.assertEqual(merged_records(attempts), [after])
        arms = {arm: [after] for arm in ("lean", "spark", "control")}
        evidence = [{"arm": arm, "shard": 0, "smoke": False,
                     "result": {"status": "pass", "head_sha": "prior", "verdicts": [before]}}
                    for arm in arms]
        comparison = compare_runs(cases, arms, evidence, "current")[0]
        self.assertEqual(comparison["identical"], 0)
        self.assertEqual(comparison["differing"], 3)
        self.assertEqual(len(comparison["differences"]), 3)

    def test_gate_requires_head_and_deadline_evidence(self):
        """A caught control cannot substitute for clean-head actions and deadline measurements."""
        cases = [{"input_index": 0}]
        summary = {"control_caught": True, "case_errors": []}
        keys = ["lean-0", "spark-0", "control-0", "smoke-lean", "smoke-spark", "tests"]
        evidence = [{"item": key, "result": {"status": "pass", "clean_worktree": True,
                     "head_sha": "head", "action_wall_seconds": 5, "action_deadline_seconds": 300,
                     "non_contract_exception_check": {"passed": True},
                     "environment": "lean", "revision": "1.0.0"}} for key in keys]
        self.assertTrue(gate_record(cases, evidence, summary)["passed"])
        evidence[0]["result"]["action_wall_seconds"] = 301
        self.assertFalse(gate_record(cases, evidence, summary)["passed"])
        evidence[0]["result"]["action_wall_seconds"] = 5
        evidence[-1]["result"]["head_sha"] = "older"
        self.assertFalse(gate_record(cases, evidence, summary)["passed"])

    def test_prior_timeout_cannot_be_hidden_by_a_larger_retry(self):
        """Every attempt counts, including a designed-deadline miss followed by a 600-second pass."""
        cases = [{"input_index": 0}]
        summary = {"control_caught": True, "case_errors": []}
        keys = ["lean-0", "spark-0", "control-0", "smoke-lean", "smoke-spark", "tests"]
        evidence = [{"item": key, "attempt": 1, "result": {"status": "pass", "clean_worktree": True,
                     "head_sha": "head", "action_wall_seconds": 5, "action_deadline_seconds": 300,
                     "non_contract_exception_check": {"passed": True}}} for key in keys]
        failed = copy.deepcopy(evidence[0])
        failed["result"].update(status="action_error", action_wall_seconds=300.1, reapi_status_code=4)
        evidence[0].update(attempt=2, driver="difftest.harness.run", deadline_reason="diagnostic retry")
        evidence[0]["result"].update(action_deadline_seconds=600)
        result = gate_record(cases, [failed] + evidence, summary)
        self.assertFalse(result["passed"])
        self.assertEqual(len(result["attempt_deadlines"]), 7)
        self.assertEqual(len(result["current_deadline_misses"]), 1)
        failed["result"]["head_sha"] = "previous"
        result = gate_record(cases, [failed] + evidence, summary)
        self.assertTrue(result["passed"])
        self.assertEqual(len(result["historical_deadline_misses"]), 1)

    def test_nonstandard_deadline_requires_driver_explanation(self):
        """An increased deadline cannot reach submission without its recorded explanation."""
        with tempfile.TemporaryDirectory() as directory:
            args = Namespace(state=Path(directory) / "state.json", problem="binary_search", seed=157,
                             action_deadline=600, deadline_reason=None)
            with patch("difftest.harness.run.provenance", return_value={"head_sha": "head", "clean_worktree": True}), \
                 patch("difftest.harness.run.submit") as submit:
                with self.assertRaisesRegex(ValueError, "deadline-reason"):
                    run(args)
                submit.assert_not_called()


class LeanProcessTests(unittest.TestCase):
    """Execute subprocesses to verify shard framing and unfinished-only recovery."""

    def test_shard_uses_one_process(self):
        """Several cases share one process rather than importing a judge once per case."""
        script = ('import json,os,sys\n'
                  'for line in sys.stdin:\n'
                  ' c=json.loads(line); print("VERDICT "+json.dumps(dict(id=c["id"],pre=True,post=True,pid=os.getpid())),flush=True)\n')
        cases = [{"id": name} for name in ("a", "b", "c")]
        result = lean_process([sys.executable, "-c", script], ROOT, cases, timeout=10)
        self.assertEqual(result["unfinished_case_ids"], [])
        self.assertEqual(len({record["pid"] for record in result["verdicts"]}), 1)

    def test_crash_preserves_finished_errors_and_decisions(self):
        """A process death reruns neither a finished success nor a finished case error."""
        before = {"id": "before", "pre": True, "post": True}
        finished_error = {"id": "finished-error", "pre": None, "post": None, "error": "unexpected_exception"}
        script = 'import json,os\n'
        script += 'print("VERDICT "+' + repr(json.dumps(before)) + ',flush=True)\n'
        script += 'print("VERDICT "+' + repr(json.dumps(finished_error)) + ',flush=True)\n'
        script += 'print(\'VERDICT {"id":"unfinished"\',end="",flush=True)\nos._exit(9)\n'
        cases = [{"id": name} for name in ("before", "finished-error", "unfinished")]
        result = lean_process([sys.executable, "-c", script], ROOT, cases, timeout=10)
        self.assertEqual(result["process_returncode"], 9)
        self.assertEqual(result["verdicts"][:2], [before, finished_error])
        attempts = [{"full_population": True, "result": result}]
        self.assertEqual(retry_cases(attempts, "process_incomplete"), ["unfinished"])
        repaired = {"id": "unfinished", "pre": True, "post": False}
        attempts.append({"result": {"verdicts": [repaired]}})
        self.assertEqual(merged_records(attempts), [before, finished_error, repaired])

    def test_process_timeout_preserves_flushed_decisions(self):
        """A timed-out process keeps its emitted records and identifies only its unfinished input."""
        script = ('import json,time\nprint("VERDICT "+json.dumps(dict(id="before",pre=True,post=True)),flush=True)\ntime.sleep(20)\n')
        result = lean_process([sys.executable, "-c", script], ROOT,
                              [{"id": "before"}, {"id": "unfinished"}], timeout=1)
        self.assertTrue(result["process_timed_out"])
        self.assertTrue(result["verdicts"][0]["post"])
        self.assertEqual(result["unfinished_case_ids"], ["unfinished"])

    def test_unknown_output_keeps_known_decisions_and_reports_protocol_error(self):
        """An extra output ID cannot silently pass or discard a different case's result."""
        script = ('import json\n'
                  'for name in ["unexpected","known"]:\n'
                  ' print("VERDICT "+json.dumps(dict(id=name,pre=True,post=True)),flush=True)\n')
        result = lean_process([sys.executable, "-c", script], ROOT, [{"id": "known"}], timeout=10)
        self.assertTrue(result["protocol_errors"])
        self.assertEqual(result["verdicts"], [{"id": "known", "pre": True, "post": True}])


if __name__ == "__main__":
    unittest.main()
