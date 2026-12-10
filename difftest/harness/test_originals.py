"""Exercise source splitting, executable model ghosts and admission provenance."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from difftest.harness import worker


class AxiomAuditTests(unittest.TestCase):
    """Check the required audit records and the restatement source guard."""

    def test_missing_or_duplicate_audits_fail(self):
        """Ordinary axiom printouts cannot substitute for boundary audits."""
        for output in ("", "'DiffTest.pre_equiv' depends on axioms: [propext]"):
            with self.subTest(output=output), self.assertRaises(RuntimeError):
                worker.axiom_audit(output)

    def test_literal_admission_is_rejected_before_execution(self):
        """Reject an admitted restatement even when its theorem would inherit an original axiom."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "algoveri_data/fixture").mkdir(parents=True)
            (root / "algoveri_data/fixture/lean_spec.lean").write_text("import Mathlib\n")
            (root / "difftest/problems/fixture").mkdir(parents=True)
            (root / "difftest/problems/fixture/restatement.lean").write_text("theorem bad : True := by sorry\n")
            (root / "difftest/harness").mkdir()
            (root / "difftest/harness/protocol.lean").write_text("")
            with patch.object(worker, "ROOT", root), \
                 patch.object(worker, "checked", return_value="Lean version 4.36.0"), \
                 patch.dict(worker.os.environ, GRID_MATHLIB_VERSION="v4.36.0"), \
                 patch.object(worker, "lean_process") as invoke:
                with self.assertRaisesRegex(RuntimeError, "restatement contains sorry"):
                    worker.lean("fixture", [])
                invoke.assert_not_called()


@unittest.skipUnless(shutil.which("lean"), "requires grid Lean environment")
class LeanOriginalTests(unittest.TestCase):
    """Elaborate real proofs on either side of the captured original boundary."""

    def audit_fixture(self, original, proof="rfl"):
        """Run a minimal original and two equivalence declarations through the worker."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "algoveri_data/fixture").mkdir(parents=True)
            (root / "algoveri_data/fixture/lean_spec.lean").write_text("import Mathlib\n" + original)
            (root / "difftest/problems/fixture").mkdir(parents=True)
            (root / "difftest/harness").mkdir()
            for name in ("axiom_audit.lean", "protocol.lean"):
                shutil.copyfile(worker.ROOT / "difftest/harness" / name,
                                root / "difftest/harness" / name)
            (root / "difftest/problems/fixture/restatement.lean").write_text(
                "namespace DiffTest\n"
                f"theorem pre_equiv : originalModel = originalModel := by {proof}\n"
                f"theorem post_equiv : originalModel = originalModel := by {proof}\n"
                "#print axioms pre_equiv\n#print axioms post_equiv\nend DiffTest\n"
                "def main : IO Unit := pure ()\n")
            with patch.object(worker, "ROOT", root):
                return worker.lean("fixture", [])

    def test_clean_original(self):
        """An admission-free original retains empty inherited-dependency records."""
        result = self.audit_fixture("def originalModel : Nat := 0\n")
        self.assertTrue(all(not item["original_sorry_dependencies"]
                            for item in result["original_axiom_audit"]))

    def test_inherited_original_admission_is_recorded(self):
        """An original model's admitted definition is identified in both theorem records."""
        result = self.audit_fixture("def originalModel : Nat := by sorry\n")
        for item in result["original_axiom_audit"]:
            self.assertIn("sorryAx", item["axioms"])
            self.assertIn("originalModel", item["original_sorry_dependencies"])

    def test_macro_admission_in_restatement_fails(self):
        """A new proof admission fails even when the original also contains one."""
        original = ('def originalModel : Nat := by sorry\n'
                    'macro "admit_fixture" : tactic => `(tactic| sorry)\n')
        with self.assertRaisesRegex(RuntimeError, "restatement introduces sorryAx"):
            self.audit_fixture(original, "admit_fixture")


@unittest.skipUnless(shutil.which("gprbuild") and shutil.which("gnatchop"),
                     "requires grid FSF environment and carried SPARKlib")
class GhostOriginalTests(unittest.TestCase):
    """Compile Ada 2022 originals and execute checked model ghosts with ignored loops."""

    def test_original_and_judge_use_runtime_policy(self):
        """Both source splits and both builds accept the unchanged ghost-bearing original."""
        fixture_root = worker.ROOT
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "algoveri_data/ghost_fixture").mkdir(parents=True)
            (root / "difftest/problems/ghost_fixture").mkdir(parents=True)
            (root / "difftest/harness").mkdir()
            shutil.copytree(fixture_root / "sparklib", root / "sparklib")
            for name in ("judge_io.ada", "exception_check.ada"):
                shutil.copyfile(fixture_root / "difftest/harness" / name,
                                root / "difftest/harness" / name)
            for name, target in (
                ("ghost_spec.ada", "algoveri_data/ghost_fixture/spark_spec.ada"),
                ("ghost_judge.ada", "difftest/problems/ghost_fixture/spark_judge.ada")):
                shutil.copyfile(fixture_root / "difftest/harness/fixtures" / name, root / target)
            with patch.object(worker, "ROOT", root), \
                 patch.object(worker, "adapter", return_value=self), \
                 patch.object(worker, "checked", wraps=worker.checked) as invoke:
                cases = [{"id": "accepted", "value": 0}, {"id": "rejected", "value": -1},
                         {"id": "post-rejected", "value": 2}]
                result = worker.spark("ghost_fixture", cases, False, smoke=True)
            self.assertEqual([(v["pre"], v["post"]) for v in result["verdicts"]],
                             [(True, True), (False, None), (True, False)])
            self.assertIsNotNone(result["original_build"])
            for call in invoke.call_args_list:
                argv = call.args[0]
                if argv[0] == "gnatchop":
                    self.assertIn("-gnat2022", argv)
                if argv[0] == "gprbuild":
                    self.assertIn("-gnatec=runtime.adc", argv)

    def encode_spark(self, cases):
        """Encode one fixture case for the native judge."""
        return "".join(f"{case['id']}\n{case['value']}\n" for case in cases)

    def machine_bounds(self, case, bounds):
        """Retain the fixture's representable scalar inputs."""
        return []
