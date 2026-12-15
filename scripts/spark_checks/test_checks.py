"""Exercise planted findings, stale exceptions and contract-token protection."""

from pathlib import Path
import shutil
import tempfile
import unittest

from . import compile, docs, tokens
from .common import ROOT, lex, placement


class CompilerAllowances(unittest.TestCase):
    """Require exact entity and parameter identity after source lines move."""

    def test_named_allowance_and_extra_finding(self):
        """Accept the permitted warning and reject another unused formal."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'queue_dequeue.ads'
            unit.write_text('\n\nfunction Is_Valid (Q : Integer) return Boolean is (True);\n')
            allowed = 'queue_dequeue.ads:3:20: warning: formal parameter "Q" is not referenced [-gnatwf]\n'
            self.assertEqual(compile.classify('queue_dequeue', allowed, [unit]), ([], []))
            extra = 'queue_dequeue.ads:3:20: warning: formal parameter "Other" is not referenced [-gnatwf]\n'
            findings, stale = compile.classify('queue_dequeue', allowed + extra, [unit])
            self.assertEqual(len(findings), 1)
            self.assertEqual(stale, [])

    def test_stale_and_wrong_entity(self):
        """Fail when a named finding disappears or occurs on another entity."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'queue_dequeue.ads'
            unit.write_text('function Other (Q : Integer) return Boolean is (True);\n')
            warning = 'queue_dequeue.ads:1:17: warning: formal parameter "Q" is not referenced [-gnatwf]\n'
            findings, stale = compile.classify('queue_dequeue', warning, [unit])
            self.assertEqual(len(findings), 1)
            self.assertEqual(len(stale), 1)
            self.assertEqual(len(compile.classify('queue_dequeue', '', [unit])[1]), 1)


class DocumentationFindings(unittest.TestCase):
    """Exercise coverage and exact internal-error parsing without tool output."""

    def test_leading_and_missing_parameter(self):
        """Reject a planted leading comment and missing parameter description."""
        source = 'package Sample is\n\n   --  Describe F.\n   function F (X : Integer) return Boolean;\n   --  @return True.\nend Sample;\n'
        self.assertTrue(placement(source))
        self.assertIn('f: undocumented parameter x', docs.coverage(source))

    def test_crash_is_named_and_stale(self):
        """Reject changed crashes, unrecognized output and disappeared failures."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'sample.ads'
            unit.write_text('function F return Boolean is (True);\n')
            allowance = dict(problem='sample', unit=unit.name, entity='f', diagnostic=docs.CRASH, reason='Extractor fixture.')
            prefix = 'sample.ads:1:1: '
            log = ''.join(prefix + s + '\n' for s in ['internal error:', docs.CRASH,
                          'Load address: 0x123', 'Call stack traceback locations:', '0x123 0x456'])
            self.assertEqual(docs.classify('sample', log, [unit], [allowance]), [])
            self.assertTrue(docs.classify('sample', '', [unit], [allowance]))
            self.assertTrue(docs.classify('sample', log.replace('843', '844'), [unit], [allowance]))
            self.assertTrue(docs.classify('sample', log + '<unexpected AST>\n', [unit], [allowance]))
            self.assertTrue(docs.classify('sample', log + log, [unit], [allowance]))


class TokenProtection(unittest.TestCase):
    """Distinguish comment/layout edits from changed contracts and clauses."""

    def test_layout_literals_and_bounds(self):
        """Preserve literal contents, Ada ranges and attribute punctuation."""
        source = 'function F return Boolean is (X in 1..9); -- note\n'
        self.assertEqual(tokens.compare(source, source.replace('1..9', '1 .. 9'), {}), [])
        with self.assertRaises(ValueError):
            tokens.compare(source, source.replace('9', '8'), {})
        self.assertNotEqual(lex('"A--B"'), lex('"a--B"'))

    def test_only_diagnosed_clauses(self):
        """Reject arbitrary deletions and accept an unused selected-name removal."""
        before = 'use type A, B;\nfunction F return Boolean is (True);\n'
        after = before.replace('A, B', 'A')
        clause = tuple(t.text for t in lex('use type A, B;'))
        allowed = {clause: {('b',)}}
        self.assertEqual(len(tokens.compare(before, after, allowed)), 1)
        with self.assertRaises(ValueError):
            tokens.compare(before, after, {})
        with self.assertRaises(ValueError):
            tokens.compare(before, after.replace('True', 'False'), allowed)
        with self.assertRaises(ValueError):
            tokens.compare(before, before.replace('use type A, B;\n', ''), allowed)


@unittest.skipUnless(shutil.which('gprbuild') and shutil.which('gnatdoc'),
                     'requires gprbuild, GNATdoc and a configured SPARKlib')
class PlantedToolFindings(unittest.TestCase):
    """Prove real tool diagnostics propagate into the two gate results."""

    def test_compiler_finding(self):
        """Plant an unused import into an otherwise passing pilot spec."""
        with tempfile.TemporaryDirectory() as directory:
            problem = Path(directory) / 'input/binary_search'
            problem.mkdir(parents=True)
            original = ROOT / 'algoveri_data/binary_search'
            shutil.copy2(original / 'spark.gpr', problem / 'spark.gpr')
            source = problem / 'spark_spec.ada'
            source.write_text('with Ada.Text_IO;\n' + (original / 'spark_spec.ada').read_text())
            result = compile.check(source, Path(directory) / 'output')
            self.assertEqual(result['exit'], 0)
            self.assertTrue(any('Ada.Text_IO' in line for line in result['findings']))

    def test_documentation_finding(self):
        """Remove parameter documentation and plant a leading comment."""
        import os

        sparklib = next((Path(p) for p in os.environ.get('GPR_PROJECT_PATH', '').split(':')
                        if (Path(p) / 'sparklib.gpr').is_file()), None)
        self.assertIsNotNone(sparklib)
        with tempfile.TemporaryDirectory() as directory:
            problem = Path(directory) / 'input/binary_search'
            problem.mkdir(parents=True)
            original = ROOT / 'algoveri_data/binary_search'
            shutil.copy2(original / 'spark.gpr', problem / 'spark.gpr')
            source = problem / 'spark_spec.ada'
            text = (original / 'spark_spec.ada').read_text()
            text = '\n'.join(line for line in text.splitlines() if '@param Target ' not in line) + '\n'
            text = text.replace('   procedure Lower_Bound\n',
                                '\n   --  A planted leading description.\n   procedure Lower_Bound\n', 1)
            source.write_text(text)
            allowances = docs.read_allowances(Path(docs.__file__).with_name('doc_allowances.json'))
            result = docs.check(source, Path(directory) / 'output', sparklib,
                                shutil.which('gnatdoc'), allowances)
            self.assertEqual(result['exit'], 0)
            self.assertTrue(any('parameter `Target` is not documented' in f for f in result['findings']))
            self.assertTrue(any('documentation precedes' in f for f in result['findings']))


if __name__ == '__main__':
    unittest.main()
