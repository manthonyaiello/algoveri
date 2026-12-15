"""Drive the SPARK refinement loop with template-preserving assembly."""

from .base_eval import BaseEval
from .prompt.spark_prompt import SPARK_SYSTEM_PROMPT, SPARK_INITIAL_PROMPT, SPARK_REVISION_PROMPT
from ..verifiers.spark_source import assemble_answer
from ..verifiers.spark_verifier import SparkVerifier


class SparkEval(BaseEval):
    """Prompt for editable SPARK fragments and return proof feedback."""

    def __init__(self, llm_client, verifier=None, max_rounds=5):
        """Select the supplied verifier or construct the SPARK adapter."""
        super().__init__(llm_client, verifier or SparkVerifier(), max_rounds)
        config = getattr(self.verifier, "cfg", {})
        self.keep_workdir = config.get("keep_workdir", False) if isinstance(config, dict) else False

    def call_verifier(self, code, filename, spec=""):
        """Request artifact retention according to the SPARK evaluator configuration."""
        return self.verifier.verify(source=code, spec=spec, filename=filename,
                                    keep_workdir=self.keep_workdir)

    def make_sys_prompt(self):
        """Return the SPARK proof and assembly requirements."""
        return SPARK_SYSTEM_PROMPT

    def make_initial_prompt(self, natural_language, formal_code):
        """Include the problem description and its immutable template."""
        return self.make_sys_prompt() + "\n\n" + SPARK_INITIAL_PROMPT.format(
            natural_language=natural_language, formal_code=formal_code)

    def make_revision_prompt(self, compiler_messages):
        """Feed parse, source-check or GNATprove failures into the next round."""
        return SPARK_REVISION_PROMPT.format(compiler_error_messages=compiler_messages)

    def parse_llm_response(self, response, formal_code=None):
        """Assemble an answer or return a correctable parse diagnostic."""
        try:
            return {"code": assemble_answer(formal_code or "", response), "original": response}
        except ValueError as exc:
            return {"code": "", "comment": str(exc), "original": response}

    def parse_verifier_response(self, response):
        """Keep the result-file verdict and all relevant diagnostics together."""
        raw = response.get("raw") or {}
        return {"verified": response.get("ok") is True,
                "feedback": "\n".join(str(value) for value in
                                      (response.get("reason", ""), raw.get("stdout", ""),
                                       raw.get("stderr", "")) if value), "raw": raw}
