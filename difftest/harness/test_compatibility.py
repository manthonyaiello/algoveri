"""Check compatibility insertion, executable provenance and the original audit boundary."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from difftest.harness import run, worker
from difftest.lean_baseline.check import COMPATIBILITY_PROBLEMS, PRELUDE, compatibility_source


class CompatibilityTests(unittest.TestCase):
    """Preserve original bytes and fingerprint the selected compatibility definition."""

    def fixture(self, root, problem="bubble_sort"):
        """Copy an unchanged original and the worker inputs into an isolated root."""
        for name in (f"algoveri_data/{problem}/lean_spec.lean", PRELUDE,
                     "difftest/harness/axiom_audit.lean", "difftest/harness/protocol.lean"):
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(worker.ROOT / name, target)
        target = root / "difftest/problems" / problem
        target.mkdir(parents=True)
        (target / "generator.py").write_text("")
        (target / "restatement.lean").write_text("namespace DiffTest\nend DiffTest\n")
        for name in ("difftest/lean_baseline/check.py", "difftest/harness/worker.py",
                     "difftest/harness/run.py", "difftest/harness/exception_check.lean"):
            shutil.copyfile(worker.ROOT / name, root / name)

    def mocked_lean(self, root, problem="bubble_sort"):
        """Capture the assembled source while substituting only the Lean subprocesses."""
        captured = []
        audits = [{"theorem": name, "axioms": [], "original_sorry_dependencies": []}
                  for name in ("DiffTest.pre_equiv", "DiffTest.post_equiv")]
        output = "\n".join(f"'{audit['theorem']}' does not depend on any axioms\n"
                           + "DIFFTEST_AXIOM_AUDIT " + json.dumps(audit) for audit in audits)

        def process(argv, directory, cases, timeout, env):
            """Retain the actual generated source and supply the required audit records."""
            captured.append((Path(directory) / "Judge.lean").read_bytes())
            return {"process_stdout": output, "process_stderr": "", "verdicts": []}

        with patch.object(worker, "ROOT", root), \
             patch.object(worker, "checked", return_value="Lean version 4.36.0"), \
             patch.dict(worker.os.environ, GRID_MATHLIB_VERSION="v4.36.0"), \
             patch.object(worker, "lean_process", side_effect=process):
            result = worker.lean(problem, [])
        return result, captured[0]

    def test_selected_originals_preserve_bytes_and_insertion_order(self):
        """Every selected original receives the prelude before declarations and audit capture."""
        for problem in sorted(COMPATIBILITY_PROBLEMS):
            with self.subTest(problem=problem), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                self.fixture(root, problem)
                original = (root / "algoveri_data" / problem / "lean_spec.lean").read_bytes()
                prelude = (root / PRELUDE).read_bytes()
                result, source = self.mocked_lean(root, problem)
                inserted = compatibility_source(original, prelude)
                self.assertTrue(source.startswith(b"import DiffTestAudit\n" + inserted))
                self.assertEqual(inserted.replace(prelude + b"\n", b"", 1), original)
                self.assertLess(source.index(prelude), source.index(b"run_cmd DiffTestAudit.originalEnvironment"))
                self.assertLess(source.index(b"run_cmd DiffTestAudit.originalEnvironment"),
                                source.index((root / "difftest/harness/protocol.lean").read_bytes()))
                self.assertEqual(result["original_sha256"], worker.digest(original))
                self.assertEqual(result["combined_source_sha256"], worker.digest(source))
                self.assertEqual(result["compatibility_prelude"]["sha256"], worker.digest(prelude))
                self.assertEqual((root / "algoveri_data" / problem / "lean_spec.lean").read_bytes(), original)

    def test_prelude_changes_both_source_fingerprints(self):
        """Prelude edits affect the combined program hash and the driver's Lean source map."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root)
            before, _ = self.mocked_lean(root)
            with patch.object(run, "ROOT", root):
                hashes = run.sources("bubble_sort", "lean")
            self.assertEqual(hashes[PRELUDE], before["compatibility_prelude"]["sha256"])
            self.assertIn("difftest/lean_baseline/check.py", hashes)
            (root / PRELUDE).write_bytes((root / PRELUDE).read_bytes() + b"\n")
            after, _ = self.mocked_lean(root)
            with patch.object(run, "ROOT", root):
                changed = run.sources("bubble_sort", "lean")
                self.assertIn(PRELUDE, run.sources("bubble_sort", "tests"))
            self.assertNotEqual(hashes[PRELUDE], changed[PRELUDE])
            self.assertNotEqual(before["combined_source_sha256"], after["combined_source_sha256"])
            self.assertEqual(before["original_sha256"], after["original_sha256"])

    def test_unselected_original_is_unchanged(self):
        """A pilot retains its original program bytes and has no compatibility metadata."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, "binary_search")
            result, source = self.mocked_lean(root, "binary_search")
            original = (root / "algoveri_data/binary_search/lean_spec.lean").read_bytes()
            self.assertTrue(source.startswith(b"import DiffTestAudit\n" + original))
            self.assertNotIn("compatibility_prelude", result)
            with patch.object(run, "ROOT", root):
                self.assertNotIn(PRELUDE, run.sources("binary_search", "lean"))
            self.assertNotIn(PRELUDE, run.sources("binary_search", "spark"))

    def test_selected_restatement_admission_is_rejected(self):
        """The compatibility selection cannot bypass the restatement's source guard."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root)
            (root / "difftest/problems/bubble_sort/restatement.lean").write_text(
                "theorem bad : True := by sorry\n")
            with self.assertRaisesRegex(RuntimeError, "restatement contains sorry"):
                self.mocked_lean(root)

    def test_portable_report_retains_compatibility(self):
        """Smoke summaries and repeated JSON/Markdown replay retain the prelude's provenance."""
        data = json.loads((worker.ROOT / "difftest/results/binary_search/results.json").read_text())
        prelude = {"path": PRELUDE, "sha256": worker.digest((worker.ROOT / PRELUDE).read_bytes()),
                   "definition": "def List.Sorted := @List.Pairwise", "insert_after": "import Mathlib"}
        for item in data["evidence"]:
            if item["arm"] == "lean":
                item["result"]["compatibility_prelude"] = copy.deepcopy(prelude)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data))
            args = Namespace(results=source, output=output)
            self.assertEqual(run.report(args), 0)
            replayed = json.loads(source.read_text())
            self.assertEqual(replayed["gate"]["smokes"][0]["compatibility_prelude"], prelude)
            for item in replayed["evidence"]:
                if item["arm"] == "lean":
                    self.assertEqual(item["result"]["compatibility_prelude"], prelude)
            self.assertIn(prelude["sha256"], (output / "results.md").read_text())
            before = source.read_bytes(), (output / "results.md").read_bytes()
            self.assertEqual(run.report(args), 0)
            self.assertEqual(before, (source.read_bytes(), (output / "results.md").read_bytes()))


@unittest.skipUnless(shutil.which("lean"), "requires grid Lean environment")
class CompatibilityLeanTests(unittest.TestCase):
    """Elaborate the unchanged bubble_sort original through the actual worker."""

    def test_bubble_sort_original_and_audited_fixture(self):
        """A minimal restatement unfolds Sorted and passes both admission audits on grid."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            CompatibilityTests().fixture(root)
            (root / "difftest/problems/bubble_sort/restatement.lean").write_text(
                "namespace DiffTest\n"
                "theorem pre_equiv (v : List Int) : bubble_sort_precond v ↔ True := Iff.rfl\n"
                "theorem post_equiv (v result : List Int) (h : bubble_sort_precond v) :\n"
                "  bubble_sort_postcond v result h ↔ List.Pairwise (· ≤ ·) result ∧ result.Perm v := Iff.rfl\n"
                "#print axioms pre_equiv\n#print axioms post_equiv\nend DiffTest\n"
                "def main : IO Unit := pure ()\n")
            original = (root / "algoveri_data/bubble_sort/lean_spec.lean").read_bytes()
            with patch.object(worker, "ROOT", root):
                result = worker.lean("bubble_sort", [])
            self.assertEqual(result["process_returncode"], 0)
            self.assertEqual(result["original_sha256"], worker.digest(original))
            self.assertEqual(result["compatibility_prelude"]["sha256"],
                             worker.digest((root / PRELUDE).read_bytes()))
            self.assertTrue(all(not audit["original_sorry_dependencies"]
                                for audit in result["original_axiom_audit"]))
