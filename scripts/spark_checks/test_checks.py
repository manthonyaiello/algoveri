"""Exercise planted findings, stale exceptions and contract-token protection."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import json
import hashlib
import sys

from . import compile, doc_patterns, docs, tokens
from .common import ROOT, digest, lex, placement, prepare, problems, safe_output


class CompilerAllowances(unittest.TestCase):
    """Require exact entity and parameter identity after source lines move."""

    def test_named_allowance_and_extra_finding(self):
        """Accept the permitted warning and reject another unused formal."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'queue_dequeue.ads'
            unit.write_text('\n\nfunction Is_Valid (Q : Integer) return Boolean is (True);\n')
            allowed = 'queue_dequeue.ads:3:20: warning: formal parameter "Q" is not referenced [-gnatwf]\n'
            allowance = compile.Allowance('queue_dequeue', unit.name,
                                         allowed.strip().split(': ', 1)[1],
                                         'Exercise an exact formal allowance.', 'is_valid', 'Q')
            with patch.object(compile, 'ALLOWANCES', (allowance,)):
                self.assertEqual(compile.classify('queue_dequeue', allowed, [unit]), ([], []))
            extra = 'queue_dequeue.ads:3:20: warning: formal parameter "Other" is not referenced [-gnatwf]\n'
            with patch.object(compile, 'ALLOWANCES', (allowance,)):
                findings, stale = compile.classify('queue_dequeue', allowed + extra, [unit])
            self.assertEqual(len(findings), 1)
            self.assertEqual(stale, [])

    def test_stale_and_wrong_entity(self):
        """Fail when a named finding disappears or occurs on another entity."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'queue_dequeue.ads'
            unit.write_text('function Other (Q : Integer) return Boolean is (True);\n')
            warning = 'queue_dequeue.ads:1:17: warning: formal parameter "Q" is not referenced [-gnatwf]\n'
            allowance = compile.Allowance('queue_dequeue', unit.name,
                                         warning.strip().split(': ', 1)[1],
                                         'Exercise entity and stale-allowance checks.', 'is_valid', 'Q')
            with patch.object(compile, 'ALLOWANCES', (allowance,)):
                findings, stale = compile.classify('queue_dequeue', warning, [unit])
                self.assertEqual(len(compile.classify('queue_dequeue', '', [unit])[1]), 1)
            self.assertEqual(len(findings), 1)
            self.assertEqual(len(stale), 1)

    def test_retained_import_allowances(self):
        """Require the eight approved findings, including their exact unit names."""
        self.assertEqual(len(compile.ALLOWANCES), 8)
        self.assertFalse(any(item.entity == 'is_valid' for item in compile.ALLOWANCES))
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'llrbt_delete.adb'
            unit.write_text('with Ada.Unchecked_Deallocation;\n')
            warning = 'llrbt_delete.adb:1:6: warning: unit "Ada.Unchecked_Deallocation" is not referenced [-gnatwu]\n'
            self.assertEqual(compile.classify('llrbt_delete', warning, [unit]), ([], []))
            self.assertTrue(compile.classify('llrbt_delete', '', [unit])[1])
            wrong = warning.replace('.adb:', '.ads:')
            findings, stale = compile.classify('llrbt_delete', wrong, [unit])
            self.assertTrue(findings)
            self.assertTrue(stale)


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

    def test_package_renaming_is_named_and_stale(self):
        """Recognize one exact named AST report and reject disappeared reports."""
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'sample.ads'
            unit.write_text('package Alias renames Original;\n--  A documented alias.\n')
            allowance = dict(problem='sample', unit=unit.name, entity='alias',
                             diagnostic=docs.RENAMING, reason='Package-renaming fixture.')
            log = '<PackageRenamingDecl ["Alias"] sample.ads:1:1-1:32>\n'
            self.assertEqual(docs.classify('sample', log, [unit], [allowance]), [])
            self.assertTrue(docs.classify('sample', '', [unit], [allowance]))
            self.assertTrue(docs.classify('sample', log, [unit], []))
            self.assertTrue(docs.classify('sample', log.replace('Alias', 'Other'), [unit], [allowance]))

    def test_expression_patterns(self):
        """Distinguish root quantifiers, nested expressions and contract aspects."""
        root = doc_patterns.expression_patterns('function F return Boolean is (for all I in 1 .. 3 => I > 0);')
        self.assertEqual([q['depth'] for q in root['quantifiers']], [1])
        nested = doc_patterns.expression_patterns('function F return Boolean is (True and then (for some I in 1 .. 3 => I > 0));')
        self.assertEqual([q['depth'] for q in nested['quantifiers']], [2])
        declare = doc_patterns.expression_patterns('function F return Boolean is (if True then (declare X : constant Boolean := True; begin X) else False);')
        self.assertEqual(declare['quantifiers'], [])
        self.assertEqual([d['depth'] for d in declare['nested_declares']], [2])
        contract = doc_patterns.expression_patterns('function F return Boolean is (True) with Pre => (for all I in 1 .. 3 => I > 0);')
        self.assertEqual(contract['quantifiers'], [])

    def test_named_crash_patterns(self):
        """Explain all crash entries and identify the two nonquantified bodies."""
        allowances = docs.read_allowances(Path(docs.__file__).with_name('doc_allowances.json'))
        results = doc_patterns.audit(ROOT, allowances, docs.CRASH)
        self.assertEqual(len(results), 113)
        nested = [r for r in results if r['pattern'] == 'nested_quantified_expression']
        self.assertEqual(len(nested), 111)
        other = {(r['problem'], r['entity'], r['pattern']) for r in results
                 if r['pattern'] != 'nested_quantified_expression'}
        self.assertEqual(other, {('unionfind_find', 'spec_find', 'nested_declare_expression'),
                                 ('unionfind_linkroots', 'spec_find', 'nested_declare_expression')})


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

    def test_baseline_companion_presence_and_contents(self):
        """Bind companion contents and absence while accepting older nongeneric logs."""
        for companion in (None, b'package Instance is new Generic_Package;'):
            with self.subTest(companion=companion), tempfile.TemporaryDirectory() as directory:
                output = Path(directory)
                unit = output / 'sample/sample.ads'
                unit.parent.mkdir()
                unit.write_bytes(b'package Sample is end Sample;')
                log = unit.with_name('build.log')
                log.write_bytes(b'')
                inputs = {'spark_spec.ada': unit.read_bytes(), 'spark.gpr': b'project Sample is end Sample;'}
                if companion is not None:
                    inputs['spark_instance.ada'] = companion
                record = dict(problem='sample', source_sha256=hashlib.sha256(inputs['spark_spec.ada']).hexdigest(),
                              project_sha256=hashlib.sha256(inputs['spark.gpr']).hexdigest(),
                              unit_sha256={unit.name: digest(unit)}, log_sha256=digest(log))
                if companion is not None:
                    record['instance_sha256'] = hashlib.sha256(companion).hexdigest()

                def git_output(argv, **kwargs):
                    """Serve the requested revision's immutable source inputs."""
                    if argv[1] == 'rev-parse':
                        return 'revision\n'
                    if argv[1] == 'ls-tree':
                        return argv[-1] + '\n' if companion is not None else ''
                    return inputs[Path(argv[-1]).name]

                def write_record():
                    """Retain the diagnostic record being authenticated."""
                    (output / 'summary.json').write_text(json.dumps(
                        dict(head='revision', results=[record])))

                write_record()
                with patch.object(tokens.subprocess, 'check_output', side_effect=git_output):
                    self.assertIn('sample', tokens.baseline_records(ROOT, 'revision', output))
                    record['instance_sha256'] = hashlib.sha256(b'different companion').hexdigest()
                    write_record()
                    with self.assertRaisesRegex(ValueError, 'baseline instance differs'):
                        tokens.baseline_records(ROOT, 'revision', output)
                    if companion is not None:
                        del record['instance_sha256']
                        write_record()
                        with self.assertRaisesRegex(ValueError, 'baseline instance differs'):
                            tokens.baseline_records(ROOT, 'revision', output)


class PlantedToolFindings(unittest.TestCase):
    """Prove real tool diagnostics propagate into the two gate results."""

    @classmethod
    def setUpClass(cls):
        """Require the documented toolchain rather than silently skipping checks."""
        for tool in ('gnatchop', 'gprbuild', 'gnatdoc'):
            if not shutil.which(tool):
                raise RuntimeError(f'required tool is absent from PATH: {tool}')

    def test_prepare_includes_fixed_instance(self):
        """Split the original generic and both fixed companion units together."""
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'prepared'
            units = prepare(ROOT / 'algoveri_data/stack_push/spark_spec.ada', output)
            self.assertEqual({p.name for p in units}, {
                'stack_push.ads', 'stack_push.adb', 'stack_push_elements.ads',
                'stack_push_verification.ads'})
            self.assertIn('package Stack_Push_Elements',
                          (output / 'stack_push_elements.ads').read_text())
            self.assertIn('new Stack_Push',
                          (output / 'stack_push_verification.ads').read_text())

    def test_compile_records_fixed_instance(self):
        """Record the actual companion input used by a successful compile."""
        with tempfile.TemporaryDirectory() as directory:
            source = ROOT / 'algoveri_data/stack_push/spark_spec.ada'
            result = compile.check(source, Path(directory) / 'compiled')
            self.assertEqual(result['exit'], 0)
            self.assertEqual(result['findings'] + result['stale'], [])
            self.assertEqual(result['instance_sha256'],
                             digest(source.with_name('spark_instance.ada')))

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
            self.assertNotEqual(result['exit'], 0)
            self.assertTrue(any('parameter `Target` is not documented' in f for f in result['findings']))
            self.assertTrue(any('documentation precedes' in f for f in result['findings']))

    def test_field_after_extractor_failure(self):
        """Reject an undocumented record field following a crashing function."""
        import os

        sparklib = next(Path(p) for p in os.environ.get('GPR_PROJECT_PATH', '').split(':')
                        if (Path(p) / 'sparklib.gpr').is_file())
        with tempfile.TemporaryDirectory() as directory:
            problem = Path(directory) / 'input/binary_search'
            problem.mkdir(parents=True)
            original = ROOT / 'algoveri_data/binary_search'
            shutil.copy2(original / 'spark.gpr', problem / 'spark.gpr')
            source = problem / 'spark_spec.ada'
            text = (original / 'spark_spec.ada').read_text().replace(
                '   --  </preamble>',
                '   type Probe is record\n      Missing : Integer;\n   end record;\n'
                '   --  A record for documentation coverage.\n   --  </preamble>', 1)
            source.write_text(text)
            allowances = docs.read_allowances(Path(docs.__file__).with_name('doc_allowances.json'))
            result = docs.check(source, Path(directory) / 'output', sparklib,
                                shutil.which('gnatdoc'), allowances)
            self.assertTrue(any('Missing: missing trailing object or field documentation' in f
                                for f in result['findings']))

    def documentation_output_failure(self, failure):
        """Run the gate with real documentation generation and planted output damage."""
        import os

        sparklib = next(Path(p) for p in os.environ.get('GPR_PROJECT_PATH', '').split(':')
                        if (Path(p) / 'sparklib.gpr').is_file())
        command = docs.command
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'output'
            calls = []

            def damaged(args, cwd, log):
                """Alter successful output without altering the tool's return code."""
                self.assertTrue(Path(args[0]).is_absolute())
                self.assertEqual(args[0], docs.resolve_gnatdoc('gnatdoc'))
                result = command(args, cwd, log)
                self.assertEqual(result.returncode, 0)
                self.assertTrue((cwd / 'html/index.html').is_file())
                if failure == 'index':
                    (cwd / 'html/index.html').unlink()
                else:
                    result.stdout += '\nraised ADA.IO_EXCEPTIONS.NAME_ERROR : Could not open gnatdoc/share/gnatdoc/html/template/index.xhtml\n'
                    log.write_text(result.stdout)
                calls.append(result)
                return result

            argv = ['docs', '--problem', 'binary_search', '--output', str(output),
                    '--sparklib', str(sparklib), '--gnatdoc', 'gnatdoc']
            with patch.object(sys, 'argv', argv), patch.object(docs, 'command', side_effect=damaged):
                self.assertEqual(docs.main(), 1)
            self.assertEqual(len(calls), 1)
            summary = json.loads((output / 'summary.json').read_text())
            self.assertEqual(len(summary['results']), 1)
            result = summary['results'][0]
            self.assertEqual(result['exit'], 1)
            self.assertEqual(result['tool_exit'], 0)
            expected = 'GNATdoc produced no index.html' if failure == 'index' else 'GNATdoc could not load its HTML templates'
            self.assertIn(expected, result['findings'])

    def test_missing_documentation_index(self):
        """Reject a missing index even when GNATdoc exits zero with an allowed crash."""
        self.documentation_output_failure('index')

    def test_template_error_with_index(self):
        """Reject a template error even when an index exists and the exit is zero."""
        self.documentation_output_failure('template')


class GateSafety(unittest.TestCase):
    """Keep evidence outputs outside repositories and require complete populations."""

    def test_output_is_outside_repository(self):
        """Refuse tracked directories and symlinks pointing into them."""
        for path in (ROOT, ROOT / 'algoveri_data', ROOT / 'scripts/output'):
            with self.assertRaises(ValueError):
                safe_output(path)
        with tempfile.TemporaryDirectory() as directory:
            link = Path(directory) / 'link'
            link.symlink_to(ROOT / 'algoveri_data', target_is_directory=True)
            with self.assertRaises(ValueError):
                safe_output(link / 'binary_search')

    def test_population_cannot_shrink(self):
        """Fail instead of passing when a supplied spec disappears."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'algoveri_data/absent'
            path.mkdir(parents=True)
            (path / 'spark.gpr').write_text('project Spark is end Spark;\n')
            with self.assertRaises(ValueError):
                problems(Path(directory), None)

    def test_documentation_exit_status(self):
        """Distinguish a known extractor status from unexplained nonzero exits."""
        self.assertFalse(docs.unexplained_exit(1, docs.CRASH, True))
        self.assertTrue(docs.unexplained_exit(1, '', False))
        self.assertTrue(docs.unexplained_exit(2, docs.CRASH, True))
        self.assertTrue(docs.unexplained_exit(1, docs.CRASH, False))

    def test_with_clause_cannot_be_removed(self):
        """Reject a removed import even if an unused-import warning exists."""
        before = 'with Library;\npackage Sample is end Sample;\n'
        clause = tuple(t.text for t in lex('with Library;'))
        with self.assertRaises(ValueError):
            tokens.compare(before, before.replace('with Library;\n', ''), {clause: {('library',)}})

    def test_selected_name_match_is_exact(self):
        """A warning on A.Sequence cannot permit removing B.Sequence."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / 'sample.ads').write_text(
                'package A is new Vectors;\npackage B is new Vectors;\n'
                'use type A.Sequence, B.Sequence;\n')
            (path / 'build.log').write_text(
                'sample.ads:3:1: warning: use clause for private type "Sequence" defined at vectors.ads:1, instance at line 1 has no effect [-gnatwu]\n')
            allowed = tokens.unused_clauses(path)
            before = (path / 'sample.ads').read_text()
            self.assertEqual(len(tokens.compare(before, before.replace('A.Sequence, ', ''), allowed)), 1)
            with self.assertRaises(ValueError):
                tokens.compare(before, before.replace(', B.Sequence', ''), allowed)

    def test_baseline_revision_is_bound(self):
        """Reject baseline diagnostics recorded at a different commit."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / 'summary.json').write_text(json.dumps({'head': 'other', 'results': []}))
            with patch.object(tokens.subprocess, 'check_output', return_value='requested\n'):
                with self.assertRaisesRegex(ValueError, 'different git revision'):
                    tokens.baseline_records(ROOT, 'requested', path)

    def test_missing_tools_fail_the_suite(self):
        """A missing required executable raises an error instead of skipping."""
        with patch.object(shutil, 'which', return_value=None):
            with self.assertRaisesRegex(RuntimeError, 'required tool is absent'):
                PlantedToolFindings.setUpClass()


if __name__ == '__main__':
    unittest.main()
