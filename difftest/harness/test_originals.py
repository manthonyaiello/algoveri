"""Exercise source splitting, executable model ghosts and admission provenance."""

from argparse import Namespace
import copy
import json
from pathlib import Path
import shutil
import tempfile
import time
import unittest
from unittest.mock import patch

from difftest.harness import worker
from difftest.harness.run import gate_record, report, sources


class AuditReportTests(unittest.TestCase):
    """Preserve admission and runtime provenance in gate summaries and portable reports."""

    def test_gate_and_report_retain_audits_policy_and_hashes(self):
        """Replay exposes inherited originals and exact runtime configuration alongside totality."""
        data = json.loads((worker.ROOT / "difftest/results/binary_search/results.json").read_text())
        audit = [{"theorem": "DiffTest.post_equiv", "axioms": ["sorryAx"],
                  "original_sorry_dependencies": ["Original.model"]}]
        library = {"runtime_source": "sparklib/src/spark__exec.ads",
                   "original_spark_ads_sha256": "a" * 64,
                   "runtime_spark_ads_sha256": "b" * 64,
                   "assertion_level": "SPARKlib_Full depends on SPARKlib_Logic",
                   "assertion_policy": worker.LIBRARY_POLICY,
                   "policy_scope": "runtime_library.gpr source units only",
                   "source_sha256": {"sparklib/src/fixture.ads": "c" * 64},
                   "source_selection": {"SPARK": "sparklib/src/spark__exec.ads"}}
        fields = {"smoke-lean": {"original_axiom_audit": audit,
                                 "total_precondition_arms": ["spark"],
                                 "precondition_rejection_skipped": False},
                  "smoke-spark": {"assertion_policy": worker.RUNTIME_POLICY,
                                  "runtime_library_policy": library}}
        for item in data["evidence"]:
            item["result"].update(copy.deepcopy(fields.get(item["item"], {})))
        gate = gate_record(data["cases"], data["evidence"], data)
        self.assertTrue(gate["passed"])
        for smoke in gate["smokes"]:
            for name, value in fields[smoke["item"]].items():
                self.assertEqual(smoke[name], value)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            source = output / "results.json"
            source.write_text(json.dumps(data))
            args = Namespace(results=source, output=output)
            self.assertEqual(report(args), 0)
            replayed = json.loads(source.read_text())
            self.assertEqual(replayed["gate"]["smokes"], gate["smokes"])
            for item in replayed["evidence"]:
                for name, value in fields.get(item["item"], {}).items():
                    self.assertEqual(item["result"][name], value)
            text = (output / "results.md").read_text()
            self.assertIn("inherits `sorryAx` through unchanged original declarations: Original.model", text)
            self.assertIn(worker.RUNTIME_POLICY.strip().replace("\n", " "), text)
            self.assertIn(worker.LIBRARY_POLICY.strip().replace("\n", " "), text)
            self.assertIn("1 library source hashes", text)
            for name in ("runtime_source", "original_spark_ads_sha256", "runtime_spark_ads_sha256"):
                self.assertIn(library[name], text)
            self.assertIn("Problem adapter declares total preconditions for: spark", text)
            first = source.read_bytes(), (output / "results.md").read_bytes()
            self.assertEqual(report(args), 0)
            self.assertEqual(first, (source.read_bytes(), (output / "results.md").read_bytes()))

    def test_source_fingerprints_include_both_ticks(self):
        """The audit helper, all totality tests and every native fixture affect their inputs."""
        self.assertIn("difftest/harness/axiom_audit.lean", sources("binary_search", "lean"))
        fingerprints = sources("binary_search", "tests")
        for name in ("test_smoke.py", "test_run.py", "test_totality.py", "test_preconditions.py",
                     "test_lost_attempts.py", "test_originals.py", "axiom_audit.lean",
                     "fixtures/ghost_spec.ada", "fixtures/ghost_judge.ada"):
            self.assertIn("difftest/harness/" + name, fingerprints)


class AxiomAuditTests(unittest.TestCase):
    """Check the required audit records and the restatement source guard."""

    def test_library_overlay_preserves_ghost_levels_and_text(self):
        """Only output-contract level labels change in library compiler inputs."""
        text = ('-- Post => (SPARKlib_Full => False)\n'
                'S : String := "Post => (SPARKlib_Full => False)";\n'
                'function F return Boolean with Ghost => SPARKlib_Full,\n'
                'Pre => (SPARKlib_Full => True),\n'
                'Post => ( -- label\n SPARKlib_Full => False),\n'
                'Refined_Post => (SPARKlib_Full => (F and then (G or else H))),\n'
                'post => (sparklib_full => (F and then G)),\n'
                'Contract_Cases => (SPARKlib_Full =>\n'
                '  ((F and then (G or else H)) => (P and then (Q or else R)),\n'
                '   others => (P or else (Q and then R))));\n')
        expected = text.replace(' SPARKlib_Full => False),', ' Difftest_Library_Post => False),')
        expected = expected.replace('Contract_Cases => (SPARKlib_Full',
                                    'Contract_Cases => (Difftest_Library_Post')
        expected = expected.replace('Refined_Post => (SPARKlib_Full',
                                    'Refined_Post => (Difftest_Library_Post')
        expected = expected.replace('post => (sparklib_full',
                                    'post => (Difftest_Library_Post')
        self.assertEqual(worker.library_output_levels(text), expected)

    def test_untagged_output_policy_is_local_to_library_source(self):
        """Generic library source carries its policy without changing ghost or Pre text."""
        source = ('generic\n   type Scalar is range <>;\n'
                  'package SPARK.Probe is\n'
                  '   function Value (X : Scalar) return Scalar is (X) with\n'
                  '     Ghost => SPARKlib_Full, Pre => X >= 0,\n'
                  '     post => X = 0, Contract_Cases => (others => X = 0);\n'
                  'end SPARK.Probe;\n')
        expected = source.replace('package SPARK.Probe is',
                                  'package SPARK.Probe is\n' + worker.LIBRARY_OUTPUT_POLICY)
        self.assertEqual(worker.library_output_levels(source), expected)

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

    def native_fixture(self, filename="ghost_spec.ada", model=None, probe=False, million=False,
                       ghost_post=False, generic_probe=False, expected_verdicts=None):
        """Execute native contract controls with a selected original and ghost model."""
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
            fixtures = fixture_root / "difftest/harness/fixtures"
            original = (fixtures / filename).read_text()
            if probe or generic_probe:
                probe_name = "Generic_Contract_Probe" if generic_probe else "Contract_Probe"
                scalar = "Scalar" if generic_probe else "Integer"
                post = "Trap" if generic_probe else "(SPARKlib_Full => Trap)"
                cases = "(others => Trap)" if generic_probe else "(SPARKlib_Full => (others => Trap))"
                (root / "sparklib/src/full" / ("spark-" + probe_name.lower() + ".ads")).write_text(
                    ("generic\n   type Scalar is range <>;\n"
                     "   --  Supply the instance's signed scalar type.\n" if generic_probe else "")
                    + f"package SPARK.{probe_name} with SPARK_Mode is\n"
                    "   function Trap return Boolean is (raise Program_Error)\n"
                    "     with Ghost => SPARKlib_Full;\n"
                    "   --  Raise if a library output contract is evaluated.\n"
                    f"   function Value (X : {scalar}) return {scalar} is (X)\n"
                    "     with Ghost => SPARKlib_Full,\n"
                    f"       Post => {post},\n"
                    f"       Contract_Cases => {cases};\n"
                    "   --  Return the scalar with observable output-contract traps.\n"
                    f"end SPARK.{probe_name};\n")
                original = f"with SPARK.{probe_name};\n" + original
                value = "SPARK.Contract_Probe.Value (X)"
                if generic_probe:
                    original = original.replace("   function Model",
                        "   package Probe is new SPARK.Generic_Contract_Probe (Integer);\n"
                        "   --  Instantiate the library generic in the original source project.\n"
                        "   function Model", 1)
                    value = "Probe.Value (X)"
                original = original.replace("return Integer is (X)", f"return Integer is ({value})")
            if ghost_post:
                original = original.replace("with Ghost => SPARKlib_Full;",
                    "with Ghost => SPARKlib_Full, Post => X /= 0;", 1)
            if million:
                original = original.replace("Vectors.Vector (1)", "Vectors.Vector (1_000_001)")
                original = original.replace("Vectors.Append (V, X);", "Vectors.Append (V, X, 1_000_001);")
                original = original.replace("= X;", "= X and then X >= 0;")
            if model:
                original = original.replace("Vector_Model (X) and then Sequence_Model (X)", model + " (X)")
            (root / "algoveri_data/ghost_fixture/spark_spec.ada").write_text(original)
            body = "package body " + original.split("package body ", 1)[1]
            driver = "with Ada.Text_IO;" + (fixtures / "ghost_judge.ada").read_text().split("with Ada.Text_IO;", 1)[1]
            (root / "difftest/problems/ghost_fixture/spark_judge.ada").write_text(body + "\n" + driver)
            with patch.object(worker, "ROOT", root), \
                 patch.object(worker, "adapter", return_value=self), \
                 patch.object(worker, "checked", wraps=worker.checked) as invoke:
                cases = [{"id": "accepted", "value": 0}, {"id": "rejected", "value": -1},
                         {"id": "post-rejected", "value": 2}]
                timings = []
                run_case = worker.run_case
                def timed_case(*args, **kwargs):
                    """Measure each native fixture process against the per-case deadline."""
                    started = time.monotonic()
                    output = run_case(*args, **kwargs)
                    timings.append(time.monotonic() - started)
                    return output
                with patch.object(worker, "run_case", side_effect=timed_case):
                    result = worker.spark("ghost_fixture", cases, False, smoke=True)
                if million:
                    print("MILLION_ELEMENT_CASE_SECONDS " + json.dumps(timings))
                    self.assertEqual(len(timings), len(cases))
                    self.assertTrue(all(seconds < 10 for seconds in timings), timings)
            self.assertEqual(result["assertion_policy"], worker.RUNTIME_POLICY)
            library = result["runtime_library_policy"]
            self.assertEqual(library["original_spark_ads_sha256"], worker.digest(
                (fixture_root / "sparklib/src/full/spark.ads").read_bytes()))
            self.assertEqual(library["runtime_spark_ads_sha256"], worker.digest(
                (fixture_root / "sparklib/src/spark__exec.ads").read_bytes()))
            self.assertEqual(library["runtime_source"], "sparklib/src/spark__exec.ads")
            self.assertEqual(library["assertion_policy"], worker.LIBRARY_POLICY)
            self.assertEqual(library["source_sha256"]["sparklib/src/spark__exec.ads"],
                             library["runtime_spark_ads_sha256"])
            self.assertEqual(library["runtime_source_sha256"]["sparklib/src/spark__exec.ads"],
                             library["runtime_spark_ads_sha256"])
            for name, source_hash in library["source_sha256"].items():
                self.assertEqual(source_hash, worker.digest((root / name).read_bytes()))
            if probe:
                self.assertIn("sparklib/src/full/spark-contract_probe.ads", library["source_sha256"])
            if generic_probe:
                name = "sparklib/src/full/spark-generic_contract_probe.ads"
                expected = (root / name).read_text().replace(
                    'package SPARK.Generic_Contract_Probe with SPARK_Mode is',
                    'package SPARK.Generic_Contract_Probe with SPARK_Mode is\n' + worker.LIBRARY_OUTPUT_POLICY)
                self.assertEqual(worker.digest(expected.encode()), library["runtime_source_sha256"][name])
            verdicts = [(v["pre"], v["post"]) for v in result["verdicts"]]
            if ghost_post:
                print("ORIGINAL_GHOST_POST_VERDICTS " + json.dumps(verdicts))
            self.assertEqual(verdicts, expected_verdicts if expected_verdicts is not None else
                             [(True, True), (False, None), (True, False)], result["verdicts"])
            self.assertIsNotNone(result["original_build"])
            for call in invoke.call_args_list:
                argv = call.args[0]
                if argv[0] == "gnatchop":
                    self.assertIn("-gnat2022", argv)

    def test_original_and_judge_use_runtime_policy(self):
        """Both source splits and both builds accept the unchanged ghost-bearing original."""
        self.native_fixture()

    def test_formal_vector_from_ghost_pre(self):
        """A valid formal-vector append in a checked ghost Pre accepts its candidate."""
        self.native_fixture("container_spec.ada", "Vector_Model")

    def test_functional_sequence_from_ghost_pre(self):
        """Valid sequence construction in a checked ghost Pre accepts its candidate."""
        self.native_fixture("container_spec.ada", "Sequence_Model")

    def test_library_output_contracts_are_not_evaluated(self):
        """Library Post and Contract_Cases traps stay dormant while original ghost contracts reject."""
        self.native_fixture(probe=True)

    def test_original_ghost_postcondition_stays_checked(self):
        """An original Full ghost's Post flips an otherwise accepted input into rejection."""
        self.native_fixture(probe=True, ghost_post=True,
                            expected_verdicts=[(True, False), (False, None), (True, False)])

    def test_untagged_generic_library_output_contracts_are_not_evaluated(self):
        """An original-project generic instance ignores untagged library Post and Contract_Cases traps."""
        self.native_fixture(generic_probe=True)

    def test_million_element_container_in_checked_ghost(self):
        """A million-element construction and original ghost rejection fit within ten seconds."""
        self.native_fixture("container_spec.ada", "Vector_Model", million=True)

    def encode_spark(self, cases):
        """Encode one fixture case for the native judge."""
        return "".join(f"{case['id']}\n{case['value']}\n" for case in cases)

    def machine_bounds(self, case, bounds):
        """Retain the fixture's representable scalar inputs."""
        return []

    def test_unchanged_unionfind_original_requires_ada_2022_split(self):
        """An actual original fails without Ada 2022 and splits unchanged with the switch."""
        original = (worker.ROOT / "algoveri_data/unionfind_find/spark_spec.ada").read_bytes()
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            source = work / "original.ada"
            source.write_bytes(original)
            (work / "src").mkdir()
            with self.assertRaisesRegex(RuntimeError, "Ada 2022 feature"):
                worker.checked(["gnatchop", "-w", "original.ada", "src"], work)
            worker.checked(["gnatchop", "-gnat2022", "-w", "original.ada", "src"], work)
            self.assertEqual(source.read_bytes(), original)
            self.assertTrue((work / "src/unionfind_find.ads").is_file())
            self.assertTrue((work / "src/unionfind_find.adb").is_file())
