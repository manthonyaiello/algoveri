"""Execute only certificate-control probes as an opt-in native integration unit."""

import os
import shutil
import unittest

from difftest.harness.worker import adapter, spark


@unittest.skipUnless(os.environ.get("DIFFTEST_CERTIFICATE_PROBLEM") and shutil.which("gprbuild"),
                     "requires a selected certificate adapter in the FSF environment")
class CertificateContractTests(unittest.TestCase):
    """Exercise each new weakening without executing the scalar batch population."""

    def test_named_controls(self):
        """Every selected probe must be accepted by its single-conjunct native control."""
        problem = os.environ["DIFFTEST_CERTIFICATE_PROBLEM"]
        module = adapter(problem)
        probes = [case for case in module.generate() if case.get("control_target")]
        self.assertTrue(probes, "no named certificate controls executed")
        result = spark(problem, probes, True)
        self.assertEqual(len(result["verdicts"]), len(probes))
        for case, record in zip(probes, result["verdicts"]):
            with self.subTest(target=case["control_target"], case=case["id"]):
                self.assertFalse(case["expected_post"])
                self.assertEqual(record, {"id": case["id"], "pre": True, "post": True})
