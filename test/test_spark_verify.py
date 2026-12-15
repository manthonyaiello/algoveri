"""Exercise SPARK assembly and proof verdicts without launching a prover."""

import json
from pathlib import Path
import re
from unittest.mock import patch

import pytest
import yaml

from src.eval.spark_eval import SparkEval
from src.eval.runner import Runner
from src.verifiers.spark_source import assemble_answer, regions, source_errors
from src.verifiers.spark_verifier import SparkVerifier, proof_results


ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = (ROOT / "algoveri_data/binary_search/spark_spec.ada").read_text()


def answer(code, helpers="", proofs=""):
    """Wrap replacement contents in the required Ada comment tags."""
    return f"-- <helpers>\n{helpers}\n-- </helpers>\n-- <proofs>\n{proofs}\n-- </proofs>\n-- <code>\n{code}\n-- </code>"


@pytest.mark.parametrize("construct", [
    "pragma SPARK_Mode (Off);", "with SPARK_Mode => Off;", "pragma Assume (True);",
    "pragma Annotate (GNATprove, False_Positive, X);",
    "with Annotate => (GNATprove, Intentional, X);",
    "pragma Annotate (GNATprove, Skip_Proof, X);",
    "with Annotate => (GNATprove, Skip_Flow_And_Proof);",
    "pragma Annotate (GNATprove, External_Axiomatization);",
    "pragma Suppress (All_Checks);", "pragma Assertion_Policy (Ignore);",
    "pragma Check_Policy (Assert => Ignore);", "pragma Warnings (Off);",
    'pragma Warnings (Off, "check");', "with Warnings => Off;",
    "pragma Unreferenced (X);", "pragma Unmodified (X);", "pragma Unused (X);",
    'pragma Import (C, F);', 'pragma Export (C, F);', 'pragma Interface (C, F);',
    "procedure F with Import;", "procedure F with Export => True;",
    "procedure F with Convention => C;", "pragma Convention (C, F);",
    "function F is new Ada.Unchecked_Conversion (A, B);",
])
def test_source_bypasses(construct):
    """Find forbidden pragmas and aspects across case, comments and line breaks."""
    altered = construct.swapcase().replace(" ", "\n-- wrapped\n")
    errors = source_errors("-- harmless\n" + altered)
    assert errors and int(re.match(r"line (\d+):", errors[0])[1]) >= 2


def test_strings_comments_and_allowed_constructs():
    """Accept proof hints and deallocation without matching comments or literals."""
    assert not source_errors('''-- pragma Assume (False);
S : String := "-- pragma Assume (False); ""quoted""";
pragma Annotate (GNATprove, Hide_Info, "Expression_Function_Body", F);
pragma Annotate (GNATprove, Unhide_Info, "Expression_Function_Body", F);
procedure Free is new Ada.Unchecked_Deallocation (Node, Tree);
''')


def test_assembly_keeps_fixed_template():
    """Keep all immutable text when an answer supplies replacement sections."""
    result = assemble_answer(TEMPLATE, "```ada\n" + answer("null;", "X : Integer;") + "\n```")
    assert "X : Integer;" in result and "raise Program_Error;" not in result
    original, assembled = regions(TEMPLATE), regions(result)
    for tag in ("preamble", "spec"):
        assert TEMPLATE[slice(*original[tag])] == result[slice(*assembled[tag])]
    assert result.startswith(TEMPLATE[:original["helpers"][0]])


@pytest.mark.parametrize("response,diagnostic", [
    ("-- <helpers>\n-- </helpers>", "Missing code"),
    (answer("null;") + "\n" + answer("null;"), "Repeated"),
    ("-- <code>\n-- <helpers>\n-- </helpers>\n-- </code>", "nested"),
    (answer("with Ada.Text_IO;"), "Context clauses"),
    ("with Ada.Text_IO;\n" + answer("null;"), "Context clauses"),
    (answer("separate (Binary_Search) procedure F is begin null; end F;"), "separate compilation"),
    (answer("null;") + "\npackage Extra is end Extra;", "Separate compilation"),
])
def test_invalid_answers(response, diagnostic):
    """Explain missing sections, context additions and external compilation units."""
    result = SparkEval(None).parse_llm_response(response, TEMPLATE)
    assert not result["code"] and diagnostic in result["comment"]


def test_nested_packages():
    """Allow nested specifications and bodies within the editable sections."""
    result = assemble_answer(TEMPLATE, answer(
        "package body Inner is procedure P is begin null; end P; end Inner;",
        "package Inner is procedure P; end Inner;"))
    assert "package body Inner" in result


def result_file(directory, **updates):
    """Write a representative per-unit GNATprove result document."""
    doc = {"spark": {"1": "all"}, "pragma_assume": [], "flow": [],
           "proof": [{"severity": "info", "rule": "VC_POSTCONDITION"}]}
    doc.update(updates)
    (directory / "binary_search.spark").write_text(json.dumps(doc))


@pytest.mark.parametrize("updates", [
    {"spark": {}}, {"spark": {"1": "no"}}, {"pragma_assume": [{}]},
    {"proof": []}, {"proof": [{"severity": "high"}]},
    {"proof": [{"severity": "info", "suppressed": {}}]},
    {"proof": [{"severity": "unknown"}]}, {"proof": None},
])
def test_failed_result_documents(tmp_path, updates):
    """Reject skipped, assumed, empty, unproved, justified and malformed results."""
    result_file(tmp_path, **updates)
    assert proof_results(tmp_path, {"binary_search"})[1]


def test_complete_results_and_missing_unit(tmp_path):
    """Require results for every local unit and count actual proved checks."""
    result_file(tmp_path)
    assert proof_results(tmp_path, {"binary_search"}) == (1, [])
    assert proof_results(tmp_path, {"binary_search", "extra"})[1]


def test_verifier_preserves_template_before_launch(tmp_path):
    """Reject a changed original contract without invoking any tool."""
    verifier = SparkVerifier()
    verifier.results_dir = tmp_path
    with patch("subprocess.run") as run:
        result = verifier.verify(TEMPLATE.replace("Always_Terminates", "Ghost"), "binary_search")
    assert not result["ok"] and "Only helpers" in result["reason"]
    run.assert_not_called()


def test_runner_and_refinement_feedback(tmp_path):
    """Dispatch SPARK through the shared loop and return parse failures for repair."""
    cfg = tmp_path / "config.yaml"
    cfg.write_text(yaml.safe_dump({"results_dir": str(tmp_path)}))
    runner = Runner(None, "spark", str(cfg), str(tmp_path))
    assert runner._read_problem_files(ROOT / "algoveri_data/binary_search")["spec"] == TEMPLATE
    evaler = runner._make_evaluator("spark", 2)
    assert isinstance(evaler, SparkEval)
    assert "Context clauses" in evaler.make_initial_prompt("search", TEMPLATE)
    feedback = evaler.parse_verifier_response({"ok": False, "reason": "Unproved check",
                                             "raw": {"stdout": "details"}})
    assert not feedback["verified"] and "details" in evaler.make_revision_prompt(feedback["feedback"])
