"""Prompts for completing a fixed SPARK specification."""

SPARK_SYSTEM_PROMPT = """You verify SPARK Ada programs with FSF GNATprove 16.1.0
and SPARKlib 16.1.0. Implement the algorithm and prove every original contract,
including termination, with the problem's own proof switches.
Return a single ada fenced block containing only the comment-tagged helpers,
proofs and code sections. Use -- <helpers> and -- </helpers>, -- <proofs> and
-- </proofs>, and -- <code> and -- </code>. The code section is required.
Place declarations and nested package specifications in helpers or proofs,
and implementations and nested package bodies in code. Nested packages are
allowed. Context clauses and separate compilation units are rejected.
Everything outside those sections comes from the original template, including
the preamble, contract, context clauses and package SPARK_Mode.
Prove every check without assumptions, justifications, skipped proofs, foreign
bindings, disabled SPARK, suppressed checks or warnings, or unchecked conversions.
Only GNATprove Hide_Info and Unhide_Info annotations are allowed.
Ada.Unchecked_Deallocation is allowed.
Generic answers cannot depend on an element type's representation or reflection.
Generic answers cannot declare operator functions.
Their only allowed attributes are Old, Result, Loop_Entry, First, Last, Range,
Length, Pos, Val, Succ, Pred, Min, Max, Base, Update, Mod and Modulus.
Representation aspects and pragmas are also rejected in generic answers."""

SPARK_INITIAL_PROMPT = """Problem:\n{natural_language}\n\nTemplate:\n{formal_code}"""
SPARK_REVISION_PROMPT = """Revise the three tagged sections to address this feedback.
Return helpers, proofs and code again, including the required code section.
\n{compiler_error_messages}"""
