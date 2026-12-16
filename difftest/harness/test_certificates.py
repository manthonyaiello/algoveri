"""Require detection of each certificate weakening and preserve earlier verdicts."""

import copy
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from difftest.harness import manifest as manifest_module
from difftest.harness import certificate_units
from difftest.harness.run import compare, compare_baseline, gate_record, timing_description
from difftest.harness.worker import ROOT, adapter, axiom_audit


class CertificateTests(unittest.TestCase):
    """Check independent controls and comparisons with an extended population."""

    def setUp(self):
        """Create two isolated certificate failures with independently caught controls."""
        self.cases = [{"id": name, "input_index": 0, "expected_post": False,
                       "control_target": name} for name in ("order", "permutation")]
        self.arms = {arm: [{"id": case["id"], "pre": True, "post": arm == "control"}
                           for case in self.cases] for arm in ("lean", "spark", "control")}

    def test_native_judge_edit_invalidates_a_cached_control_unit(self):
        """A changed native input requires execution even when Python tests are unchanged."""
        inputs = certificate_units.unit_sources("k_smallest")
        self.assertIn("difftest/problems/k_smallest/spark_judge.ada", inputs)
        self.assertIn("algoveri_data/k_smallest/spark_spec.ada", inputs)
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory) / "state.json"
            state.write_text(json.dumps({"attempts": [{"sources": {"native": "before"},
                                                      "result": {"status": "pass"}}]}))
            args = SimpleNamespace(problem="k_smallest", state=state, sparklib=Path(directory),
                                   retry=False, tick=0)
            with patch.object(certificate_units, "unit_sources", return_value={"native": "after"}), \
                 patch.object(certificate_units, "provenance", return_value={}), \
                 patch.object(certificate_units, "library_payload", return_value="payload"), \
                 patch.object(certificate_units, "command", return_value=SimpleNamespace(
                     returncode=0, stdout="job-abcd\n")), \
                 patch.object(certificate_units, "collect", return_value={"status": "pass"}), \
                 patch.object(certificate_units, "cost"):
                self.assertEqual(certificate_units.run(args), 0)
            attempts = json.loads(state.read_text())["attempts"]
            self.assertEqual(len(attempts), 2)
            self.assertEqual(attempts[0]["sources"], {"native": "before"})
            self.assertEqual(attempts[1]["sources"], {"native": "after"})

    def test_new_report_timing_prose_excludes_private_accounting(self):
        """New public prose records measured timing without exposing local accounting labels."""
        self.assertEqual(timing_description({"report_style": "public", "tick": 1}),
                         "Each action and orchestration step records wall seconds in results.json. ")

    def test_each_control_must_be_caught(self):
        """One caught weakening cannot satisfy another weakening's gate."""
        self.arms["control"][1]["post"] = False
        summary = compare(self.cases, self.arms)
        self.assertTrue(summary["control_caught"])
        self.assertEqual(summary["targeted_controls"], {"order": ["order"], "permutation": []})
        failures = gate_record(self.cases, [], summary)["failures"]
        self.assertIn("seeded certificate control was not caught: permutation", failures)

    def test_disagreement_is_not_a_control_detection(self):
        """An original SPARK acceptance cannot count as catching its weakened control."""
        self.arms["spark"][0]["post"] = True
        self.assertEqual(compare(self.cases, self.arms)["targeted_controls"]["order"], [])

    def test_precondition_rejection_does_not_catch_a_control(self):
        """A precondition difference cannot establish a certificate weakening."""
        self.arms["spark"][0].update(pre=False, post=None)
        self.assertEqual(compare(self.cases, self.arms)["targeted_controls"]["order"], [])

    def test_extended_population_compares_every_old_case(self):
        """New cases leave all earlier per-arm verdicts subject to baseline comparison."""
        baseline = {"head_sha": "before", "sha256": "digest", "cases": self.cases[:1],
                    "verdicts": {arm: records[:1] for arm, records in self.arms.items()}}
        result = compare_baseline(self.cases, self.arms, baseline, "after")
        self.assertEqual((result["identical"], result["differing"]), (3, 0))
        changed = copy.deepcopy(self.arms)
        changed["spark"][0]["post"] = True
        self.assertEqual(compare_baseline(self.cases, changed, baseline, "after")["differing"], 1)
        with self.assertRaises(ValueError):
            compare_baseline(self.cases[1:], self.arms, baseline, "after")

    def test_selection_preserves_existing_cases(self):
        """The selection extension retains every case in its committed baseline."""
        baseline = json.loads((ROOT / "difftest/results/k_smallest/results.json").read_text())
        cases = list(adapter("k_smallest").generate(baseline["seed"]))
        current = {case["id"]: case for case in cases}
        for case in baseline["cases"]:
            self.assertEqual(current[case["id"]], case)

    def test_selection_certificates_isolate_each_target(self):
        """Each new control has a single false original conjunct and a valid input index."""
        cases = list(adapter("k_smallest").generate(194))
        probes = [case for case in cases if "control_target" in case]
        self.assertEqual({case["control_target"] for case in probes},
                         {"k_smallest." + name for name in
                          ("sorted", "selected", "permutation", "distinctness", "element_match")})
        for case in probes:
            failed = [key for key, value in case["certificate_checks"].items() if not value]
            self.assertEqual(failed, [case["control_target"].split(".")[-1]])
            self.assertLess(int(case["input"]["k"]), len(case["input"]["v"]))

    def test_positional_probes_fail_only_the_target(self):
        """Each added sorting certificate falsifies its original value-level permutation."""
        for problem in ("bubble_sort", "insertion_sort", "quick_sort"):
            probes = [case for case in adapter(problem).generate() if case.get("control_target")]
            self.assertEqual({case["control_target"].split(".")[-1] for case in probes},
                             {"distinctness", "element_match"})
            for case in probes:
                failed = [key for key, holds in case["certificate_checks"].items() if not holds]
                self.assertEqual(failed, [case["control_target"].split(".")[-1]])
                self.assertFalse(case["expected_post"])
                self.assertNotEqual(sorted(next(iter(case["input"].values())), key=int),
                                    sorted(case["candidate"], key=int))

    def test_extra_certificate_roots_are_required_and_audited(self):
        """An omitted certificate proof or an unattributed admission fails the audit."""
        names = ["DiffTest.pre_equiv", "DiffTest.post_equiv", "DiffTest.certificate_equiv"]
        records = [{"theorem": name, "axioms": [], "original_sorry_dependencies": []}
                   for name in names]
        output = "\n".join("DIFFTEST_AXIOM_AUDIT " + json.dumps(record) for record in records)
        self.assertEqual(axiom_audit(output, names), records)
        with self.assertRaises(RuntimeError):
            axiom_audit(output, names[:2])
        records[-1]["axioms"] = ["sorryAx"]
        output = "\n".join("DIFFTEST_AXIOM_AUDIT " + json.dumps(record) for record in records)
        with self.assertRaises(RuntimeError):
            axiom_audit(output, names)

    def test_manifest_rejects_changed_or_missing_retained_cases(self):
        """Approval counts must preserve the full earlier case records and include new shards."""
        baseline_case = {"id": "retained", "input_index": 0, "candidate": "1"}
        new_case = {"id": "new", "input_index": 16, "candidate": "2",
                    "control_target": "fixture.target"}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            destination = root / "difftest/results/fixture"
            destination.mkdir(parents=True)
            (destination / "results.json").write_text(json.dumps({"seed": 1, "cases": [baseline_case]}))
            module = SimpleNamespace(generate=lambda seed: [baseline_case, new_case])
            with patch.object(manifest_module, "ROOT", root), patch.object(
                    manifest_module, "adapter", return_value=module):
                result = manifest_module.manifest(["fixture"])
                self.assertEqual(result["totals"]["existing_cases"], 1)
                self.assertEqual(result["totals"]["new_cases"], 1)
                self.assertEqual(result["totals"]["shards"], 2)
                self.assertEqual(result["totals"]["judge_actions"], 6)
                module.generate = lambda seed: [new_case]
                with self.assertRaises(ValueError):
                    manifest_module.population("fixture")
                module.generate = lambda seed: [{**baseline_case, "candidate": "changed"}, new_case]
                with self.assertRaises(ValueError):
                    manifest_module.population("fixture")
