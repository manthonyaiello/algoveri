"""Exercise SPARK assembly and proof verdicts without launching a prover."""

import json
from pathlib import Path
import re
import shutil
import subprocess
from types import SimpleNamespace
from unittest.mock import Mock, patch

import pytest
import yaml

from src.eval.spark_eval import SparkEval
from src.eval.runner import Runner
from src.verifiers.spark_source import assemble_answer, mask_ada, regions, source_errors
from src.verifiers.spark_verifier import SparkVerifier, feedback_text, proof_results, re_version


ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = (ROOT / "algoveri_data/binary_search/spark_spec.ada").read_text()


def answer(code, helpers="", proofs=""):
    """Wrap replacement contents in the required Ada comment tags."""
    return f"-- <helpers>\n{helpers}\n-- </helpers>\n-- <proofs>\n{proofs}\n-- </proofs>\n-- <code>\n{code}\n-- </code>"


PROHIBITED = [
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
    "pragma Overflow_Mode (General => Eliminated);",
    "pragma Assume_No_Invalid_Values (On);", "pragma Restrictions (No_Exceptions);",
    "pragma Unsuppress (All_Checks);", "pragma Initialize_Scalars;", "pragma Address (X, A);",
    "with Overflow_Mode => (General => Eliminated);", "with Assume_No_Invalid_Values;",
    "with Restrictions => No_Exceptions;", "with Unsuppress => All_Checks;",
    "with Initialize_Scalars;", "X : Integer with Address => A;", "for X'Address use A;",
    "procedure F with Unreferenced;", "procedure F with Unmodified;", "procedure F with Unused;",
    "with Suppress => All_Checks;", "with Suppress_All => True;",
    "with Assertion_Policy => Ignore;", "with Check_Policy => (Assert => Ignore);",
    "pragma Rename_Pragma (Foo, Suppress); pragma Foo (All_Checks);",
]


@pytest.mark.parametrize("construct", PROHIBITED)
def test_source_bypasses(construct):
    """Find forbidden pragmas and aspects across case, comments and line breaks."""
    altered = construct.swapcase().replace(" ", "\n-- wrapped\n")
    errors = source_errors("-- harmless\n" + altered)
    assert errors and int(re.match(r"line (\d+):", errors[0])[1]) >= 2


@pytest.mark.parametrize("construct", PROHIBITED)
def test_qualified_character_literal_cannot_hide_constructs(construct):
    """Keep policy constructs visible after a qualified double-quote character."""
    source = """X : Character := Character'('"'); """ + construct.swapcase().replace(" ", "\n") + ' Y : String := "";'
    assert source_errors(source)


@pytest.mark.parametrize("expression", ["""Character'('"')""", """Character ' ('"')""",
                                         """Character\n-- prefix\n'('"')""", """Character'('(')"""])
def test_character_and_string_tokens(expression):
    """Distinguish qualification ticks from character literals and preserve lines."""
    source = 'X : Character := ' + expression + '; S : String := "pragma Assume (False);";\n'
    masked = mask_ada(source)
    assert len(masked) == len(source) and masked.count("\n") == source.count("\n")
    assert not source_errors(source)


@pytest.mark.parametrize("source", [
    "Addr : System.Address;", "Use_Address (X'Address, Y'Address);",
    "Unused, Restrictions : Natural;", "Use_Values (Unused, Restrictions, Unused);",
    "package Restrictions is end Restrictions;",
    "X := Get (Restrictions => 1, Address => A, Unused => 2);",
    "procedure F with Pre => Valid (Restrictions => 1, Address => A);",
    "X := (Parent with Address => A, Restrictions => 1);",
    "X := (Parent with delta Address => A);", "X := Warnings (Off);",
])
def test_policy_identifiers_are_not_annotations(source):
    """Accept type names, attributes, identifiers and associations outside aspects."""
    assert source_errors(source) == []


@pytest.mark.parametrize("source,name", [
    ("procedure F with Ghost, Address => A;", "Address"),
    ("procedure F with Pre => Valid ([1, 2]), Unreferenced;", "Unreferenced"),
    ("X := (declare A : Integer with Address => Location; begin A);", "Address"),
    ("for X'Address use Location;", "Address clause"),
    ("pragma Restrictions (No_Exceptions);", "Restrictions"),
    ("procedure F with Pre'Class => Valid, Address => A;", "Address"),
    ("procedure F with Pre'Class => Valid, SPARK_Mode => Off;", "SPARK_Mode Off"),
    ("procedure F with Post'Class => Valid, Import;", "Import"),
])
def test_real_policy_sites_name_the_construct(source, name):
    """Reject policy sites with a useful construct name and source line."""
    assert any(error.endswith(": " + name) for error in source_errors(source))


def test_feedback_preserves_division_and_unknown_roots(tmp_path):
    """Remove only known prefixes and leave arithmetic and other text intact."""
    diagnostic = 'divide by zero might fail: (Hi + Lo)/2 and Total /Count (A)/B'
    source = diagnostic + f"\n{tmp_path}/src/problem.adb:2\n/work/src/problem.ads:3\n/other/root/file"
    assert feedback_text(source, tmp_path) == diagnostic + "\nsrc/problem.adb:2\nsrc/problem.ads:3\n/other/root/file"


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
    (answer("limited private with Ada.Text_IO;"), "Context clauses"),
    ("with Ada.Text_IO;\n" + answer("null;"), "Context clauses"),
    (answer("separate (Binary_Search) procedure F is begin null; end F;"), "separate compilation"),
    (answer("procedure F is separate;"), "separate compilation"),
    (answer("null;") + "\npackage Extra is end Extra;", "Return only the tagged"),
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


@pytest.mark.parametrize("prose", ["This function is complete.", "I use a package.", "I added with X;"])
def test_unfenced_prose_feedback(prose):
    """Explain the response format when prose surrounds unfenced tagged sections."""
    result = SparkEval(None).parse_llm_response(prose + "\n" + answer("null;"), TEMPLATE)
    assert not result["code"] and "Return only the tagged" in result["comment"]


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
    {"skip_proof": [1]}, {"skip_flow_proof": [1]},
    {"stop_reason": "STOP_REASON_ERROR"},
    {"warn_error": [{"severity": "error"}]},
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
    result_file(tmp_path, spark={"1": "all", "2": "spec"})
    assert proof_results(tmp_path, {"binary_search"}) == (1, [])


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


def test_refinement_retries_missing_code():
    """Send a parse error back to the model before checking its repaired answer."""
    chat = Mock()
    chat.send_message.side_effect = [{"text": "-- <helpers>\n-- </helpers>"},
                                    {"text": answer("null;")}]
    llm, verifier = Mock(), Mock()
    llm.new_chat.return_value = chat
    verifier.verify.return_value = {"ok": True, "reason": "Verified 1 checks", "raw": {}}
    result = SparkEval(llm, verifier, 2).run_single("search", TEMPLATE, "test", "test", "binary_search")
    assert result["verified"] and verifier.verify.call_count == 1
    assert "Missing code" in chat.send_message.call_args_list[1].args[0]


def test_extra_unit_rejected_before_proof(tmp_path):
    """Reject a library unit injected through a slot after Ada splitting."""
    library = tmp_path / "library"
    library.mkdir()
    (library / "alire.toml").write_text('version = "16.1.0"\n')
    verifier = SparkVerifier()
    verifier.results_dir = tmp_path
    verifier.cfg = {"local": {"sparklib_path": str(library)}}
    verifier.method = "local"
    source = assemble_answer(TEMPLATE, answer("end Binary_Search; package Extra is"))

    def split(argv, cwd, **kwargs):
        """Represent a successful split that exposes an extra compilation unit."""
        assert argv[0] == "gnatchop"
        directory = cwd / argv[-1]
        for name in ("binary_search.ads", "binary_search.adb"):
            (directory / name).touch()
        if argv[-1] == "src":
            (directory / "extra.ads").touch()
        return SimpleNamespace(returncode=0, stdout="", stderr="")

    with patch("subprocess.run", side_effect=split) as run:
        result = verifier.verify(source, "binary_search")
    assert not result["ok"] and "Separate compilation units" in result["reason"]
    assert run.call_count == 2


@pytest.mark.parametrize("language,name", [("verus", "VerusEval"), ("dafny", "DafnyEval"), ("lean", "LeanEval")])
def test_existing_language_dispatch(tmp_path, language, name):
    """Keep existing evaluator selection and file loading intact."""
    cfg = tmp_path / "config.yaml"
    cfg.write_text(yaml.safe_dump({"results_dir": str(tmp_path)}))
    runner = Runner(None, language, str(cfg), str(tmp_path))
    assert type(runner._make_evaluator(language, 1)).__name__ == name
    data = runner._read_problem_files(ROOT / "algoveri_data/binary_search")
    assert data["spec"] and data["natural"]


@pytest.mark.parametrize("banner,expected", [("FSF 16.1.0", True), ("FSF 16.1", True),
                                           ("FSF 16.1.1", False), ("FSF 16.10", False),
                                           ("SPARK Pro 27", False)])
def test_pinned_gnatprove_version(banner, expected):
    """Accept the pinned FSF banner and reject other toolchain releases."""
    assert re_version(banner) == expected


@pytest.fixture
def local_verifier(tmp_path):
    """Configure an isolated verifier with a pinned library manifest."""
    library = tmp_path / "library"
    library.mkdir()
    (library / "alire.toml").write_text('version = "16.1.0"\n')
    config = tmp_path / "config.yaml"
    config.write_text(yaml.safe_dump({"results_dir": str(tmp_path), "spark": {
        "method": "local", "local": {"sparklib_path": str(library)}}}))
    return SparkVerifier(config)


def mock_tools(exitcode=0, updates=None):
    """Build bounded tool responses that write real result files for adapter tests."""
    def tool(argv, cwd, **kwargs):
        """Produce tool outputs and documents at the adapter's expected locations."""
        if argv[0] == "gnatchop":
            for name in ("binary_search.ads", "binary_search.adb"):
                (cwd / argv[-1] / name).touch()
        elif argv[1] == "--version":
            return SimpleNamespace(returncode=0, stdout="FSF 16.1.0", stderr="")
        else:
            output = cwd / "obj/gnatprove"
            output.mkdir(parents=True)
            result_file(output, **(updates or {}))
            (output / "gnatprove.out").write_text("result summary")
            diagnostic = 'divide by zero might fail: (Hi + Lo)/2 and Total /Count (A)/B'
            return SimpleNamespace(returncode=exitcode,
                                   stdout=f"Summary logged in {output}/gnatprove.out\n{diagnostic}",
                                   stderr=f"{cwd}/src/binary_search.adb:1:1: {diagnostic}\n/work/src/binary_search.ads:2:1")
        return SimpleNamespace(returncode=0, stdout="", stderr="")
    return tool


@pytest.mark.parametrize("placeholder,exitcode,updates,verified", [
    (False, 1, {}, False),
    (True, 1, {"proof": [{"severity": "medium", "rule": "VC_RAISE"}]}, False),
    (False, 0, {"proof": [{"severity": "medium", "rule": "VC_POSTCONDITION"}]}, False),
    (False, 0, {}, True),
    (False, 0, {"spark": {"1": "spec", "2": "no"}}, False),
    (False, 0, {"spark": {"1": "spec", "2": "all"}}, True),
])
def test_complete_verifier_verdict(local_verifier, tmp_path, placeholder, exitcode, updates, verified):
    """Combine process status, complete result files and entity coverage in verify()."""
    source = TEMPLATE if placeholder else assemble_answer(
        TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())

    with patch("subprocess.run", side_effect=mock_tools(exitcode, updates)) as run:
        result = local_verifier.verify(source, "binary_search")
    assert result["ok"] is verified and result["raw"]["returncode"] == exitcode
    assert run.call_count == 4 and not list(tmp_path.glob("spark_*")) and not result["file"]
    feedback = SparkEval(None).parse_verifier_response(result)["feedback"]
    assert str(tmp_path) not in feedback and "/work/" not in feedback
    assert "binary_search.adb:1:1" in feedback
    for stream in ("stdout", "stderr"):
        assert '(Hi + Lo)/2 and Total /Count (A)/B' in result["raw"][stream]


def test_spec_status_cannot_admit_disabled_body(local_verifier):
    """Reject disabled SPARK before a spec-only result could affect the verdict."""
    source = assemble_answer(TEMPLATE, answer("""X : Character := Character'('"');
pragma SPARK_Mode (Off); Y : String := "";"""))
    with patch("subprocess.run") as run:
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"] and "SPARK_Mode Off" in result["reason"]
    run.assert_not_called()


@pytest.mark.parametrize("timeout", [False, True])
def test_failed_tool_cleanup_and_feedback(local_verifier, tmp_path, timeout):
    """Remove submissions after tool exceptions and sanitize exception diagnostics."""
    def fail(argv, cwd, **kwargs):
        """Raise an execution failure containing an absolute submission path."""
        if timeout:
            raise subprocess.TimeoutExpired([str(cwd / "candidate.ada")], 1)
        raise OSError(f"failure at (Hi + Lo)/2 and Total /Count (A)/B in {cwd}/candidate.ada")

    with patch("subprocess.run", side_effect=fail):
        result = local_verifier.verify(TEMPLATE, "binary_search")
    assert not result["ok"] and not list(tmp_path.glob("spark_*"))
    assert str(tmp_path) not in result["reason"] and not result["file"]
    if not timeout:
        assert '(Hi + Lo)/2 and Total /Count (A)/B' in result["reason"]


@pytest.mark.parametrize("keep", [False, True])
def test_runner_configures_artifact_retention(local_verifier, tmp_path, keep):
    """Retain proof files through Runner and SparkEval when configured."""
    settings = dict(local_verifier.cfg, keep_workdir=keep)
    config = tmp_path / "runner.yaml"
    config.write_text(yaml.safe_dump({"results_dir": str(tmp_path), "spark": settings}))
    evaluator = Runner(None, "spark", str(config), str(tmp_path))._make_evaluator("spark", 1)
    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=mock_tools()):
        result = evaluator.call_verifier(source, "test", "binary_search")
    assert evaluator.parse_verifier_response(result)["verified"]
    if keep:
        directory = Path(result["file"]).parent
        assert (directory / "obj/gnatprove/binary_search.spark").is_file()
        assert (directory / "obj/gnatprove/gnatprove.out").is_file()
        shutil.rmtree(directory)
    else:
        assert not result["file"] and not list(tmp_path.glob("spark_*"))


def test_requested_workdir_retention(local_verifier):
    """Retain artifacts only when the caller explicitly requests them."""
    with patch("subprocess.run", side_effect=OSError("unavailable")):
        result = local_verifier.verify(TEMPLATE, "binary_search", keep_workdir=True)
    directory = Path(result["file"]).parent
    assert directory.is_dir() and Path(result["file"]).is_file()
    shutil.rmtree(directory)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Verify the public SPARK binary-search solution")
    parser.add_argument("--config", default="test/config_test.yaml")
    args = parser.parse_args()
    solution = (ROOT / "test/binary_search_solution.ada").read_text()
    verdict = SparkVerifier(args.config).verify(assemble_answer(TEMPLATE, solution), "binary_search")
    print(json.dumps(verdict, indent=2))
    raise SystemExit(0 if verdict["ok"] else 1)
