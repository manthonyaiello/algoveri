"""Exercise SPARK assembly and proof verdicts without launching a prover."""

import json
import hashlib
import os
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
from src.verifiers.spark_names import PADDING, pad_units, reference_errors
from src.verifiers.spark_source import assemble_answer, mask_ada, regions, source_errors
from src.verifiers.spark_verifier import (SparkVerifier, feedback_text, proof_results, re_version,
                                          runtime_errors, state_errors, warning_errors)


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


@pytest.mark.parametrize("attribute", [
    "Size", "Object_Size", "Value_Size", "Alignment", "Image", "Wide_Image",
    "Wide_Wide_Image", "Type_Class", "Constrained", "Has_Access_Values",
    "Definite", "Passed_By_Reference", "Address",
])
def test_opaque_element_attributes(attribute):
    """Block representation and reflection through direct names and aliases."""
    for prefix in ("Element_Type", "Alias", "Object"):
        source = f"if {prefix}'\n-- attribute\n{attribute} = 32 then null; end if;"
        assert source_errors(source, opaque_elements=True)
        assert not source_errors(source)


@pytest.mark.parametrize("construct", [
    "type Alias is new Element_Type with Size => 32;",
    "type Alias is new Element_Type with Alignment => 4;",
    "pragma Pack (Alias);", "for Alias'Size use 32;",
])
def test_opaque_element_representation_clauses(construct):
    """Reject representation constraints that specialize an otherwise private type."""
    assert source_errors(construct, opaque_elements=True)


def test_generic_proof_attributes_and_qualification():
    """Keep contract, scalar, array and qualified-expression syntax available."""
    source = """
X := Usize'Last;
pragma Assert (X = X'Loop_Entry);
Y := Element_Type'(Value);
S : String := "Element_Type'Size";
--  Alias'Alignment
"""
    assert not source_errors(source, opaque_elements=True)


@pytest.mark.parametrize("declaration", [
    'function "=" (Left, Right : Element_Type) return Boolean is (True);',
    'function "=" (Left, Right : Sequences.Sequence) return Boolean is (True);',
    'function\n-- operator\n"=" (Left, Right : Element_Type) return Boolean;',
    'function "/=" (Left, Right : Element_Type) return Boolean renames Equal;',
    'with function "=" (Left, Right : Element_Type) return Boolean is <>;',
    'function "+" (Left, Right : Element_Type) return Element_Type;',
    'function "=" is new Always (Element_Type);',
    """function ">=" (L, R : Integer) return Boolean is ('"' = '"');""",
    'function %=% (Left, Right : Element_Type) return Boolean is (True);',
    'function %=% (Left, Right : Sequences.Sequence) return Boolean is (True);',
    'function\n-- alternate operator\n%=% (Left, Right : Element_Type) return Boolean;',
])
def test_operator_declarations(declaration):
    """Reject operator declarations in every problem and name the operator."""
    for opaque in (False, True):
        errors = source_errors("\n" + declaration, opaque_elements=opaque)
        assert len(errors) == 1
        assert re.fullmatch(r'line 2: Operator declaration forbidden: function (["%])(=|/=|\+|>=)\1', errors[0])


@pytest.mark.parametrize("source", [
    'Value := Sequences."=" (Left, Right);',
    '-- function "=" (Left, Right : Element_Type) return Boolean;',
    'Text : String := "function ""="" (Left, Right : Element_Type)";',
    'function Label return String is ("=");',
    'function -- "=" is a label\nLabel return String is ("=");',
    'Value := Sequences.%=% (Left, Right);',
    'Text : String := %function "=" (Left, Right : Element_Type)%;',
    'Text : String := %function %% quoted "="%;',
    "Text : String := %Element_Type'Size%;",
])
def test_operator_calls_and_literals(source):
    """Keep calls and quoted text distinct from operator declarations."""
    assert not source_errors(source) and not source_errors(source, opaque_elements=True)


@pytest.mark.parametrize("problem,operator,operand,code", [
    ("linear_search", ">=", "Int32", """function Lower_Bound (Seq : Vectors.Vector; Target : Int32) return Usize is
begin
   return 0;
end Lower_Bound;"""),
    ("integer_exponential", "=", "Big_Integer", """function Exponentiation (B, E : U64) return U64 is
begin
   return 0;
end Exponentiation;"""),
])
def test_wrong_answer_cannot_redefine_contract_operator(local_verifier, problem, operator, operand, code):
    """Reject two wrong answers that proved while a contract operator was always true."""
    template = (ROOT / "algoveri_data" / problem / "spark_spec.ada").read_text()
    helper = f'function "{operator}" (L, R : {operand}) return Boolean is (True);'
    with patch("subprocess.run") as run:
        result = local_verifier.verify(assemble_answer(template, answer(code, helper)), problem)
    assert not result["ok"] and f'Operator declaration forbidden: function "{operator}"' in result["reason"]
    run.assert_not_called()


@pytest.mark.parametrize("pragma", [
    "Predicate (Entity => Graph, Check => Adjacencies.Last (Graph.Adj) = 0)",
    "Type_Invariant (Entity => Graph, Check => Adjacencies.Last (Graph.Adj) = 0)",
    "Precondition (False)",
])
def test_pragmas_cannot_constrain_fixed_declarations(pragma):
    """Reject pragmas that add a property to a declaration in the template."""
    assert source_errors(f"pragma {pragma};") == ["line 1: Pragma forbidden: " + pragma.split()[0]]


@pytest.mark.parametrize("aspect", [
    "Iterable", "Volatile", "Volatile_Components", "Volatile_Full_Access", "Atomic",
    "Atomic_Components", "Async_Readers", "Async_Writers", "Effective_Reads", "Effective_Writes",
])
def test_unsound_aspects(aspect):
    """Reject aspects whose proof assumptions an answer can make false."""
    for value in ("", " => True", " => (First => F, Next => N, Has_Element => H)"):
        source = f"type T is new Integer with Size => 32, {aspect}{value};"
        assert source_errors(source) == ["line 1: " + aspect]


@pytest.mark.parametrize("opaque", [False, True])
@pytest.mark.parametrize("attribute", ["Access", "Unchecked_Access", "Unrestricted_Access", "ACCESS"])
def test_access_attributes(attribute, opaque):
    """Reject access values, whose calls can precede a body without a warning."""
    for separator in ("", " ", "\n  ", " -- comment\n"):
        source = f"C : constant Boolean := H (F'{separator}{attribute});"
        errors = source_errors(source, opaque_elements=opaque)
        assert "line 1: Attribute forbidden: " + attribute in errors
    assert source_errors("type P is access Integer; -- F'Access\nS : String := \"F'Access\";",
                         opaque_elements=opaque) == []


@pytest.mark.parametrize("declaration,variables,initialized,names", [
    ("G : Empty;", ["p__g"], [], ["g"]),
    ("package N is\n G : Empty;\nend N;", ["p__n__g"], [], ["g"]),
    ("A, G : R; H : Integer := 1;", ["p__a", "p__g", "p__h"], ["p__h"], ["a", "g"]),
    ("G : array (1 .. 2) of Empty;", ["p__g"], [], ["g"]),
    ("G : constant Integer := 1; H : aliased Integer := 2;", ["p__g", "p__h"], ["p__h"], []),
    ("G : constant Integer := 1; type R is record\n G : Integer;\nend record;\n"
     "procedure Q (G : Integer; H : Integer);", ["p__g"], [], []),
    ("type R is null record; G : R; type S is record X : Integer; end record;", ["p__g"], [], ["g"]),
    ("G : R;", ["p__g"], ["p__g"], []),
    *((f"type N is {null};\nG : Empty;\ntype R is record\n X : Integer := 0;\nend record;\n"
       "function F return Integer is\n G : constant Integer := 1;\nbegin\n return G;\nend F;",
       ["p__g"], [], ["g"])
      for null in ("null record", "null\n     record", "null   record", "null\trecord",
                   "NULL -- end\n record", "new Root with null\n record", "tagged null\n record")),
    ("for R use record\n X at 0 range 0 .. 31;\nend record;\nG : Empty;\n"
     "type S is record\n G : Integer := 0;\nend record;", ["p__g"], [], ["g"]),
    ("package N with Abstract_State => S is end N;", ["p__n__s"], [], ["s"]),
])
def test_package_state_needs_initial_values(tmp_path, declaration, variables, initialized, names):
    """Reject variables without values, but accept constants and defaulted objects."""
    (tmp_path / "p.ads").write_text(f"package P is\n{declaration}\nend P;\n")
    write_state(tmp_path, "p", variables, initialized)
    assert state_errors(tmp_path, tmp_path, {"p"}) == [
        f'Package-level variable "{name}" has no initial value' for name in names]


def test_missing_package_state(tmp_path):
    """Fail when GNATprove leaves no state record for a unit."""
    assert state_errors(tmp_path, tmp_path, {"p"}) == ["Missing package state results for p"]


@pytest.mark.parametrize("diagnostic,expected", [
    ('cannot call "F" before body seen\n      + Program_Error will be raised at run time\n', 1),
    ("warning: Constraint_Error would have been raised at run time [enabled by default]", 1),
    ('+ possible explanation: "Program_Error" might be unexpectedly raised', 0),
    ("info: raise statement or expression proved unreachable", 0),
])
def test_runtime_exception_warnings(diagnostic, expected):
    """Recognize certain run-time exceptions in either output layout."""
    errors = runtime_errors(diagnostic)
    assert len(errors) == expected
    assert all(re.fullmatch(r"GNATprove warns: .*raised at run time", error) for error in errors)


def test_runtime_warning_fails_proved_answer(local_verifier):
    """Reject a fully proved answer whose elaboration raises an exception."""
    tools = mock_tools()

    def tool(argv, cwd, **kwargs):
        """Add the elaboration warning to a successful proof run."""
        result = tools(argv, cwd, **kwargs)
        if "--output-header" in argv:
            result.stderr += "\n + Program_Error will be raised at run time\n"
        return result

    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=tool):
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"] and "Program_Error will be raised" in result["reason"]


@pytest.mark.parametrize("diagnostic", [
    'binary_search.adb:60:7: warning: variable "Unused" is never read [-gnatwu]',
    ' warning: unused assignment\n--> binary_search.adb:60:7\n',
    ' warning: unreachable code\n--> binary_search.adb:60:7\n',
    ' warning: unused variable "Q"\n--> binary_search.ads:10:7\n',
])
def test_warning_rejects_proved_answer(local_verifier, diagnostic):
    """Reject compiler, flow, proof and fixed-template warnings after successful proof."""
    tools = mock_tools()

    def tool(argv, cwd, **kwargs):
        """Attach the selected warning to the whole-project proof output."""
        result = tools(argv, cwd, **kwargs)
        if "--output-header" in argv:
            assert "--proof-warnings=on" in argv
            result.stderr += "\n" + diagnostic + "\n"
        return result

    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=tool):
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"]
    assert "GNATprove warning:" in result["reason"]
    assert "binary_search.ad" in result["reason"]
    assert "warning" in result["raw"]["stderr"]


@pytest.mark.parametrize("instance", ["binary_search.ads:12", "binary_search.adb:60"])
@pytest.mark.parametrize("layout", ["pretty", "classic"])
def test_sparklib_instance_warning_is_ignored(local_verifier, instance, layout):
    """Accept SPARKlib warnings from either a template or answer instantiation."""
    tools = mock_tools()
    message = f"precondition is always False, in instantiation at {instance}"
    location = "spark-containers-parameter_checks.ads:60:19"
    diagnostic = (f" warning: {message}\n--> {location}\n" if layout == "pretty" else
                  f"{location}: warning: {message}\n")

    def tool(argv, cwd, **kwargs):
        """Attach a library-located diagnostic without changing proof results."""
        result = tools(argv, cwd, **kwargs)
        if "--output-header" in argv:
            result.stderr += "\n" + diagnostic
        return result

    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=tool):
        result = local_verifier.verify(source, "binary_search")
    assert result["ok"], result["reason"]
    assert diagnostic.strip() in result["raw"]["stderr"]


@pytest.mark.parametrize("diagnostic", [
    " warning: unreachable code, in instantiation at spark-containers-functional-vectors.ads:12\n"
    "--> binary_search.adb:60:7\n",
    "warning: no checks generated by GNATprove\n",
    "gnatprove: warning: no bodies analyzed\n",
    "warning: info: diagnostic text\n--> binary_search.ads:1:1\n",
    "warning: unknown origin, in instantiation at spark-containers-functional-vectors.ads:12\n"
    "info: assertion proved\n--> spark-containers-functional-vectors.ads:20:3\n",
    "sparkling.ads:1:1: warning: suspicious declaration\n",
    "spark-containers.ads.fake:1:1: warning: suspicious declaration\n",
])
def test_warning_location_fails_closed(diagnostic):
    """Reject own-unit and unlocated warnings despite library instantiation context."""
    assert warning_errors(diagnostic)


def test_library_warning_does_not_hide_other_diagnostics():
    """Ignore a library warning while retaining subsequent own-unit and elaboration errors."""
    text = (" warning: precondition is always False\n--> spark-containers-parameter_checks.ads:60:19\n"
            " info: condition proved\n--> binary_search.adb:70:7\n"
            " + Program_Error will be raised at run time\n"
            "binary_search.ads:1:1: warning: unused variable\n")
    errors = warning_errors(text)
    assert len(errors) == 2
    assert any("Program_Error" in error for error in errors)
    assert any("binary_search.ads:1:1" in error for error in errors)


def test_sparklib_alternate_root_location():
    """Recognize the pinned library's alternate SPARK root source file."""
    assert warning_errors("spark__exec.ads:9:1: warning: library diagnostic\n") == []


def test_library_warning_cannot_hide_another_stream(local_verifier):
    """Keep unsafe-elaboration detection independent between stdout and stderr."""
    tools = mock_tools()

    def tool(argv, cwd, **kwargs):
        """End stdout with a library block and start stderr with an exception note."""
        result = tools(argv, cwd, **kwargs)
        if "--output-header" in argv:
            result.stdout = (" warning: precondition is always False\n"
                             "--> spark-containers-parameter_checks.ads:60:19\n")
            result.stderr = " + Program_Error will be raised at run time\n"
        return result

    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=tool):
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"] and "Program_Error" in result["reason"]
    assert result["raw"]["stderr"].lstrip().startswith("+ Program_Error")


def test_crlf_answer(local_verifier):
    """Accept an answer whose lines end with a carriage return and newline."""
    solution = (ROOT / "test/binary_search_solution.ada").read_text()
    source = assemble_answer(TEMPLATE, solution)
    assert assemble_answer(TEMPLATE, solution.replace("\n", "\r\n")) == source
    with patch("subprocess.run", side_effect=mock_tools()):
        assert local_verifier.verify(source.replace("\n", "\r\n"), "binary_search")["ok"]


@pytest.mark.parametrize("control", ["\f", "\v", "\r", "\x1a", "\x85", "\u2028"])
def test_hidden_lines(local_verifier, control):
    """Reject characters that can end an Ada comment without ending a source line."""
    hidden = f'-- note {control}function "=" (L, R : Integer) return Boolean is (True);'
    with pytest.raises(ValueError, match="Control character .* on line 1 of its block"):
        assemble_answer(TEMPLATE, answer("null;", hidden))
    source = TEMPLATE.replace("--  <helpers>\n", "--  <helpers>\n" + hidden + "\n")
    with patch("subprocess.run") as run:
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"] and "Control character" in result["reason"]
    run.assert_not_called()


@pytest.mark.parametrize("problem,element_type", [
    ("stack_push", "Sequences.Sequence"), ("ringbuffer_enqueue", "Element_Type"),
])
def test_generic_equality_override_rejected_before_tools(local_verifier, problem, element_type):
    """Reject contract equality overrides before Ada splitting or proof."""
    template = (ROOT / "algoveri_data" / problem / "spark_spec.ada").read_text()
    helper = f'function "=" (Left, Right : {element_type}) return Boolean is (True);'
    source = assemble_answer(template, answer("null;", helper))
    with patch("subprocess.run") as run:
        result = local_verifier.verify(source, problem)
    assert not result["ok"] and "Operator declaration forbidden" in result["reason"]
    run.assert_not_called()


def test_generic_representation_rejected_before_tools(local_verifier):
    """Reject a representation-dependent generic answer before splitting it."""
    template = (ROOT / "algoveri_data/stack_push/spark_spec.ada").read_text()
    source = template.replace("raise Program_Error;", "if Element_Type'Size = 32 then null; end if;")
    with patch("subprocess.run") as run:
        result = local_verifier.verify(source, "stack_push")
    assert not result["ok"] and "Attribute forbidden" in result["reason"]
    run.assert_not_called()


def resolve(directory, problem, source):
    """Split and resolve one complete source as the verifier does."""
    directory.mkdir()
    (directory / "unit.ada").write_text(source)
    (directory / "split").mkdir()
    subprocess.run(["gnatchop", "-q", "-gnat2022", "unit.ada", "split"], cwd=directory, check=True)
    pad_units(directory / "split", directory / "src")
    shutil.copyfile(ROOT / "algoveri_data" / problem / "spark.gpr", directory / "spark.gpr")
    subprocess.run(["gnatprove", "-P", "spark.gpr", "--mode=check", "-XSPARK_SOURCE_DIR=src"],
                   cwd=directory, check=True, capture_output=True)
    return directory / "split", directory / "obj/gnatprove"


def compare_names(directory, problem, helpers="", proofs="", code=None):
    """Compare a template with the same template plus the given declarations."""
    template = (ROOT / "algoveri_data" / problem / "spark_spec.ada").read_text()
    code = code or template[slice(*regions(template)["code"])]
    units, names = resolve(directory / "template", problem, template)
    changed, resolved = resolve(directory / "answer", problem,
                                assemble_answer(template, answer(code, helpers, proofs)))
    return reference_errors(units, changed, names, resolved)


live_names = pytest.mark.skipif(
    not (shutil.which("gnatprove") and shutil.which("gnatchop")
         and any((Path(p) / "sparklib.gpr").is_file()
                 for p in os.environ.get("GPR_PROJECT_PATH", "").split(os.pathsep) if p)),
    reason="requires gnatprove, gnatchop and SPARKlib on GPR_PROJECT_PATH")
BIG = "SPARK.Big_Integers.Big_Integer"


@live_names
@pytest.mark.parametrize("problem,helpers,proofs,declared,name", [
    ("kmp", f"subtype Big_Integer is {BIG} with Predicate => {BIG} (Big_Integer) < 0;", "",
     "Big_Integer", "Big_Integer"),
    ("house_robber", "function To_Big_Integer (X : Integer) return Big_Integer is (-1);", "",
     "To_Big_Integer", "To_Big_Integer"),
    ("house_robber", "function Minus (X : Integer) return Big_Integer is (-1);\n"
     "function To_Big_Integer (X : Integer) return Big_Integer renames Minus;", "",
     "Minus", "To_Big_Integer"),
    ("house_robber", "generic\nfunction Minus (X : Integer) return Big_Integer;\n"
     "function Minus (X : Integer) return Big_Integer is (-1);\n"
     "function To_Big_Integer is new Minus;", "", "To_Big_Integer", "To_Big_Integer"),
    ("longest_increasing_subsequence", "True : constant Boolean := Standard.False;", "", "True", "True"),
    ("dijkstra", "", "subtype Natural is Standard.Natural range 0 .. 1;", "Natural", "Natural"),
    ("cycle_detection", "subtype Boolean is Standard.Boolean;", "", "Boolean", "Boolean"),
])
def test_answer_cannot_redefine_contract_name(tmp_path, problem, helpers, proofs, declared, name):
    """Name the declaration that would change a type, function or constant in a contract."""
    errors = compare_names(tmp_path, problem, helpers, proofs)
    assert errors and all(re.match(rf'{problem}\.ads:\d+: the declaration of "{declared}" changes '
                                   rf'the meaning of "{name}" in', error) for error in errors)


@live_names
def test_answer_cannot_turn_contract_into_generic(tmp_path):
    """Reject a trailing keyword that leaves the fixed function without proof."""
    errors = compare_names(tmp_path, "linear_search", proofs="generic")
    assert any('meaning of "Lower_Bound" in' in error for error in errors)


@live_names
def test_harmless_declarations_keep_contract_names(tmp_path):
    """Accept local names, use clauses, instances and nested packages."""
    assert compare_names(tmp_path, "linear_search", helpers="""use Interfaces;
use type Interfaces.Integer_16;
package Interval is
   type Pair is record
      Low, High : Usize;
   end record;
   function Last_Index (Boolean : Pair) return Usize is (Boolean.High);
end Interval;
use Interval;
--  Café.""", code="""function Lower_Bound (Seq : Vectors.Vector; Target : Int32) return Usize is
   subtype Positive is Usize range 1 .. 2;
   True : constant Positive := 1;
begin
   return True;
end Lower_Bound;""") == []


def test_instance_references_stay_in_their_file(tmp_path):
    """Ignore body lines that an instance records against the specification."""
    units, names = tmp_path / "units", tmp_path / "names"
    units.mkdir()
    names.mkdir()
    (units / "unit.ads").write_text("package Unit is\n   type Item is private;\n"
                                    "--  <helpers>\nX\n--  </helpers>\nend Unit;\n")
    base = (f"D unit.ads\t0 0 unit%s\nX 1 unit.ads\n{PADDING + 1}K9*Unit {PADDING + 6}e5\n"
            f"{PADDING + 4}+12 Item {PADDING + 4}r38")
    (names / "unit.ali").write_text(base + "\n")
    changed = tmp_path / "changed"
    changed.mkdir()
    (changed / "unit.ali").write_text(base + f" {PADDING + 2}r9[{PADDING + 4}]\n")
    assert reference_errors(units, units, names, changed) == []


def test_package_state_reads_the_generic_unit(tmp_path):
    """Accept a generic unit's constants, recorded only for its instance."""
    (tmp_path / "g.ads").write_text("package G is\nLo : constant Integer := Id (1);\nV : Empty;\nend G;\n")
    write_state(tmp_path, "p", ["p__instance__lo"])
    assert state_errors(tmp_path, tmp_path, {"p"}) == []
    write_state(tmp_path, "p", ["p__instance__lo", "p__instance__v"])
    assert state_errors(tmp_path, tmp_path, {"p"}) == ['Package-level variable "v" has no initial value']


@live_names
def test_generic_helper_instance_keeps_contract_names(tmp_path):
    """Compare an instance in helpers whose generic body is in code."""
    template = (ROOT / "algoveri_data/stack_pop/spark_spec.ada").read_text()
    body = """package body Holder is
   procedure Copy (From : Item; To : out Item) is
   begin
      To := From;
      Act (To);
   end Copy;
end Holder;
procedure Keep (X : in out Element_Type) is null;
"""
    assert compare_names(tmp_path, "stack_pop", helpers="""generic
   type Item is private;
   with procedure Act (X : in out Item);
package Holder is
   procedure Copy (From : Item; To : out Item);
end Holder;
procedure Keep (X : in out Element_Type);
package Held is new Holder (Element_Type, Keep);""",
                         code=body + template[slice(*regions(template)["code"])]) == []


def test_missing_name_resolution_results(tmp_path):
    """Fail when the front end leaves no records to compare."""
    for name in ("units", "names"):
        (tmp_path / name).mkdir()
    (tmp_path / "units/unit.ads").write_text("package Unit is end;\n")
    assert reference_errors(tmp_path / "units", tmp_path / "units", tmp_path / "names",
                            tmp_path / "names") == ["Missing name resolution results"]


@pytest.mark.parametrize("problem,message", [
    ("expected", "Cannot resolve the template's names"), ("src", "cannot resolve the answer's names")])
def test_unresolved_names_fail_closed(local_verifier, problem, message):
    """Reject an answer when either name-resolution run fails, even if proof succeeds."""
    tools = mock_tools()

    def tool(argv, cwd, **kwargs):
        """Fail only the selected name-resolution run."""
        if "--mode=check" in argv and problem in argv[2]:
            return SimpleNamespace(returncode=1, stdout="", stderr="")
        return tools(argv, cwd, **kwargs)

    source = assemble_answer(TEMPLATE, (ROOT / "test/binary_search_solution.ada").read_text())
    with patch("subprocess.run", side_effect=tool):
        result = local_verifier.verify(source, "binary_search")
    assert not result["ok"] and message in result["reason"]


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


def generic_results(directory, **updates):
    """Write a generic placeholder and the fixed instance's proof document."""
    generic = {"spark": {}, "progress": "PROGRESS_NONE",
               "stop_reason": "STOP_REASON_GENERIC_UNIT",
               "skip_proof": [], "skip_flow_proof": [], "warn_error": []}
    (directory / "stack_push.spark").write_text(json.dumps(generic))
    instance = {"spark": {"1": "all", "2": "spec"}, "progress": "PROGRESS_PROOF",
                "stop_reason": "STOP_REASON_NONE", "pragma_assume": [],
                "flow": [], "proof": [{"severity": "info", "rule": "VC_POSTCONDITION"}]}
    instance.update(updates)
    (directory / "stack_push_verification.spark").write_text(json.dumps(instance))


def read_generic_results(directory):
    """Require the template's generic and its immutable verification instance."""
    return proof_results(directory, {"stack_push", "stack_push_verification"},
                         "stack_push", "stack_push_verification")


def test_generic_with_complete_instance(tmp_path):
    """Accept the generic placeholder only alongside a proved fixed instance."""
    generic_results(tmp_path)
    assert read_generic_results(tmp_path) == (1, [])


@pytest.mark.parametrize("problem", [
    "queue_dequeue", "queue_enqueue", "ringbuffer_dequeue", "ringbuffer_enqueue",
    "stack_pop", "stack_push",
])
def test_untouched_generic_templates_fail_unproved_checks(tmp_path, problem):
    """Replay sampled real template results and reject their unproved checks."""
    fixture = json.loads((ROOT / "test/fixtures/spark_generic_stubs.json").read_text())
    case = fixture["cases"][problem]
    template = ROOT / "algoveri_data" / problem / "spark_spec.ada"
    assert hashlib.sha256(template.read_bytes()).hexdigest() == case["template_sha256"]
    for unit, doc in case["units"].items():
        (tmp_path / (unit + ".spark")).write_text(json.dumps(doc))
    checks, errors = proof_results(tmp_path, set(case["units"]),
                                  problem, problem + "_verification")
    assert checks > 0 and errors
    assert all(error.startswith("Unproved check in " + problem + "_verification:")
               for error in errors)
    assert any("VC_RAISE" in error for error in errors)


@pytest.mark.parametrize("updates", [
    {"spark": {}}, {"spark": {"1": "all", "2": "no"}},
    {"progress": "PROGRESS_FLOW"}, {"progress": "PROGRESS_NONE"},
    {"stop_reason": "STOP_REASON_ERROR"}, {"stop_reason": "STOP_REASON_GENERIC_UNIT"},
    {"proof": []}, {"proof": [{"severity": "medium", "rule": "VC_POSTCONDITION"}]},
    {"proof": [{"severity": "info", "suppressed": {}}]},
    {"flow": [{"severity": "high"}]}, {"flow": [{"severity": "info", "suppressed": {}}]},
    {"pragma_assume": [{}]}, {"skip_proof": [1]}, {"skip_flow_proof": [1]},
    {"warn_error": [{"severity": "error"}]},
])
def test_incomplete_generic_instance(tmp_path, updates):
    """Reject empty, partial, skipped, assumed, justified and unproved instances."""
    generic_results(tmp_path, **updates)
    assert read_generic_results(tmp_path)[1]


def test_generic_missing_or_ambiguous_instance(tmp_path):
    """Require one result document for the supplied instance."""
    generic_results(tmp_path)
    instance = tmp_path / "stack_push_verification.spark"
    other = tmp_path / "other"
    other.mkdir()
    shutil.copyfile(instance, other / instance.name)
    assert read_generic_results(tmp_path)[1]
    instance.unlink()
    (other / instance.name).unlink()
    assert read_generic_results(tmp_path)[1]


def test_other_unit_checks_cannot_replace_instance_checks(tmp_path):
    """Require checks in the instance even when another unit proves checks."""
    generic_results(tmp_path, proof=[])
    result_file(tmp_path)
    checks, errors = proof_results(tmp_path, {"stack_push", "stack_push_verification", "binary_search"},
                                  "stack_push", "stack_push_verification")
    assert checks == 1 and "GNATprove proved no checks in stack_push_verification" in errors


@pytest.mark.parametrize("updates", [
    {"stop_reason": "STOP_REASON_ERROR"}, {"spark": {"1": "no"}},
    {"skip_proof": [1]}, {"skip_flow_proof": [1]}, {"pragma_assume": [{}]},
    {"warn_error": [{"severity": "error"}]},
    {"proof": [{"severity": "info", "suppressed": {}}]},
    {"flow": [{"severity": "high"}]},
])
def test_generic_placeholder_keeps_other_failures(tmp_path, updates):
    """Limit the generic exception to its expected unanalyzed placeholder."""
    generic_results(tmp_path)
    path = tmp_path / "stack_push.spark"
    doc = json.loads(path.read_text())
    doc.update(updates)
    path.write_text(json.dumps(doc))
    assert read_generic_results(tmp_path)[1]


def test_generic_stop_in_nongeneric_problem(tmp_path):
    """Keep nongeneric verdicts strict even if another unit proves checks."""
    generic_results(tmp_path)
    assert proof_results(tmp_path, {"stack_push", "stack_push_verification"})[1]
    assert proof_results(tmp_path, {"stack_push"}, "stack_push", "absent")[1]


@pytest.mark.parametrize("indent,column", [("\t", 18), ("  \t", 18), ("   ", 13)])
def test_instance_subprogram_column_expands_tabs(tmp_path, indent, column):
    """Find a skipped subprogram whose declaration follows a tab."""
    (tmp_path / "queue.ads").write_text("\n" + indent + "procedure Run;\n")
    results = tmp_path / "results"
    results.mkdir()
    (results / "queue_verification.spark").write_text(json.dumps({
        "spark": {"1": "spec"}, "progress": "PROGRESS_PROOF", "flow": [],
        "proof": [{"severity": "info"}],
        "entities": {"1": {"name": "Run", "sloc": [{"file": "queue.ads", "line": 2, "column": column + 1}]}}}))
    errors = proof_results(results, {"queue_verification", "queue"}, "queue", "queue_verification", tmp_path)[1]
    assert "Skipped instance subprogram: Run" in errors


def test_spec_only_instance_subprogram_is_skipped(tmp_path):
    """Detect a disabled local body even when library checks still prove."""
    generic_results(tmp_path, spark={"1": "spec", "2": "spec"}, entities={
        "1": {"name": "Stack_Push_Verification.Instance.Push",
              "sloc": [{"file": "stack_push.ads", "line": 1, "column": 11}]},
        "2": {"name": "Stack_Push_Verification.Instance.Sequences",
              "sloc": [{"file": "stack_push.ads", "line": 2, "column": 9}]}})
    (tmp_path / "stack_push.ads").write_text("procedure Push;\npackage Sequences is new Library;\n")
    checks, errors = proof_results(tmp_path, {"stack_push", "stack_push_verification"},
                                  "stack_push", "stack_push_verification", tmp_path)
    assert checks == 1 and errors == [
        "Skipped instance subprogram: Stack_Push_Verification.Instance.Push"]


@pytest.mark.parametrize("problem", [
    "queue_dequeue", "queue_enqueue", "ringbuffer_dequeue", "ringbuffer_enqueue",
    "stack_pop", "stack_push",
])
def test_generic_answer_cannot_supply_instance(local_verifier, problem):
    """Reject an answer that escapes its package to declare a driver unit."""
    template = (ROOT / "algoveri_data" / problem / "spark_spec.ada").read_text()
    name = "_".join(part.title() for part in problem.split("_"))
    source = assemble_answer(template, answer(
        "null;", f"end {name}; package {name}_Verification is"))
    real_run = subprocess.run

    def split(argv, **kwargs):
        """Run the real Ada splitter and forbid reaching proof."""
        assert argv[0] == "gnatchop"
        return real_run(argv, **kwargs)

    with patch("subprocess.run", side_effect=split):
        result = local_verifier.verify(source, problem)
    assert not result["ok"] and ("Separate compilation units" in result["reason"]
                                 or "Invalid Ada" in result["reason"])


def test_verifier_loads_fixed_instance(local_verifier):
    """Copy the benchmark's driver after verifying the answer's unit names."""
    template = (ROOT / "algoveri_data/stack_push/spark_spec.ada").read_text()
    fixed = (ROOT / "algoveri_data/stack_push/spark_instance.ada").read_text()

    def tool(argv, cwd, **kwargs):
        """Write representative split units and complete generic proof results."""
        if argv[0] == "gnatchop":
            names = (["stack_push_elements.ads", "stack_push_verification.ads"]
                     if argv[2] == "instance.ada" else ["stack_push.ads", "stack_push.adb"])
            if argv[2] == "instance.ada":
                assert (cwd / "instance.ada").read_text() == fixed
            for name in names:
                (cwd / argv[-1] / name).write_text("package Unit is\nend;\n")
        elif argv[1] == "--version":
            return SimpleNamespace(returncode=0, stdout="FSF 16.1.0", stderr="")
        elif "--mode=check" in argv:
            write_names(cwd / argv[2], "stack_push")
        else:
            output = cwd / "obj/gnatprove"
            output.mkdir(parents=True)
            generic_results(output, entities={
                "1": {"name": "Instance.Push", "sloc": [
                    {"file": "stack_push.ads", "line": 1, "column": 11}]},
                "2": {"name": "Instance.Sequences", "sloc": [
                    {"file": "stack_push.ads", "line": 2, "column": 9}]}})
            doc = {"spark": {"1": "all"}, "flow": [], "proof": []}
            (output / "stack_push_elements.spark").write_text(json.dumps(doc))
            for unit in ("stack_push_elements", "stack_push_verification"):
                write_state(output, unit)
        return SimpleNamespace(returncode=0, stdout="", stderr="")

    with patch("subprocess.run", side_effect=tool) as run:
        result = local_verifier.verify(template, "stack_push")
    assert result["ok"] and result["checks"] == 1 and run.call_count == 7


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


@pytest.mark.parametrize("settings,expected", [
    ({}, 10800),
    ({"spark": {}}, 10800),
    ({"spark": {"timeout": 3600}}, 3600),
    ({"spark": {"timeout": 21600}}, 21600),
])
def test_timeout_configuration(tmp_path, settings, expected):
    """Default to three hours and honor explicit SPARK timeout settings."""
    config = tmp_path / "config.yaml"
    config.write_text(yaml.safe_dump(settings))
    assert SparkVerifier(config).timeout == expected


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


def write_state(output, unit, variables=(), initialized=()):
    """Write GNATprove's record of one package's variables and initialized variables."""
    (output / (unit + ".ali")).write_text(
        f"GG EK_GLOBALS {unit} local FALSE E_PACKAGE TRUE ORIGIN_FLOW 0 "
        f"initializes {' '.join([str(len(initialized)), *initialized])} "
        f"refined_initializes 0 calls 0 local_packages 0 "
        f"local_var {' '.join([str(len(variables)), *variables])} TRUE FALSE\n")


def write_names(project, unit):
    """Write a minimal cross-reference for the first line of a padded unit."""
    output = project.parent / "obj/gnatprove"
    output.mkdir(parents=True)
    (output / (unit + ".ali")).write_text(
        f"D {unit}.ads\t0 0 {unit}%s\nX 1 {unit}.ads\n{PADDING + 1}K9*Unit {PADDING + 1}e20\n")


def mock_tools(exitcode=0, updates=None):
    """Build bounded tool responses that write real result files for adapter tests."""
    def tool(argv, cwd, **kwargs):
        """Produce tool outputs and documents at the adapter's expected locations."""
        if argv[0] == "gnatchop":
            for name in ("binary_search.ads", "binary_search.adb"):
                (cwd / argv[-1] / name).write_text("package Unit is end;\n")
        elif argv[1] == "--version":
            return SimpleNamespace(returncode=0, stdout="FSF 16.1.0", stderr="")
        elif "--mode=check" in argv:
            write_names(cwd / argv[2], "binary_search")
        else:
            output = cwd / "obj/gnatprove"
            output.mkdir(parents=True)
            result_file(output, **(updates or {}))
            write_state(output, "binary_search")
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
    assert run.call_count == 6 and not list(tmp_path.glob("spark_*")) and not result["file"]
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
