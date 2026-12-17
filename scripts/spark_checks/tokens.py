"""Compare supplied Ada tokens against a git revision and list clause removals.

Run as python -m scripts.spark_checks.tokens --base <revision>
--baseline-logs <directory> --output <evidence-directory>. Baseline directories
contain each problem's chopped units and strict build.log. Every changed clause
must have a corresponding unused-clause diagnostic from that baseline.
"""

from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

try:
    from .common import LOCATION, digest, lex, parser, problems, safe_output, write_summary
except ImportError:
    from common import LOCATION, digest, lex, parser, problems, safe_output, write_summary


CLAUSE = re.compile(r'(?im)(?:^[ \t]*|(?<=;)[ \t]*)(with|use(?:\s+type)?)\s+'
                    r'([a-z][\w]*(?:\s*\.\s*[a-z][\w]*)*'
                    r'(?:\s*,\s*[a-z][\w]*(?:\s*\.\s*[a-z][\w]*)*)*)\s*;')


def chunks(source: str) -> list[tuple[str, tuple[str, ...]]]:
    """Separate removable clauses from all other lexical tokens in order."""
    result = []
    end = 0
    for match in CLAUSE.finditer(source):
        result.extend(('token', (t.text,)) for t in lex(source[end:match.start()]))
        result.append(('clause', tuple(t.text for t in lex(match[0]))))
        end = match.end()
    result.extend(('token', (t.text,)) for t in lex(source[end:]))
    return result


def unused_clauses(directory: Path) -> dict[tuple[str, ...], set[tuple[str, ...]]]:
    """Identify exact selected names in use-type clauses diagnosed without effect."""
    result = {}
    for line in (directory / 'build.log').read_text().splitlines():
        match = LOCATION.fullmatch(line)
        if not match or not re.search(r'^warning: use clause .* has no effect \[-gnatwu\]$', match[4]):
            continue
        unit = directory / Path(match[1]).name
        source = unit.read_text()
        for clause in CLAUSE.finditer(source):
            first = source.count('\n', 0, clause.start()) + 1
            last = source.count('\n', 0, clause.end()) + 1
            if first <= int(match[2]) <= last:
                clause_tokens = tuple(t.text for t in lex(clause[0]))
                kind, names = clause_parts(clause_tokens)
                if kind != ('use', 'type'):
                    continue
                quoted = re.search(r'(?:private )?type "([\w.]+)"', match[4])
                if not quoted:
                    continue
                instance = re.search(r'instance at line (\d+)', match[4])
                package = ''
                if instance:
                    declaration = source.splitlines()[int(instance[1]) - 1]
                    package_match = re.search(r'(?i)package\s+(\w+)', declaration)
                    if package_match:
                        package = package_match[1].lower()
                if instance and not package:
                    raise ValueError('cannot resolve the diagnosed generic instance')
                selected = (package + '.' if package else '') + quoted[1]
                exact = tuple(t.text for t in lex(selected))
                if exact in names:
                    result.setdefault(clause_tokens, set()).add(exact)
    return result


def clause_parts(tokens: tuple[str, ...]) -> tuple[tuple[str, ...], list[tuple[str, ...]]]:
    """Read a clause's kind and its comma-separated selected names."""
    end = 2 if tokens[:2] == ('use', 'type') else 1
    names = []
    start = end
    for i in range(end, len(tokens)):
        if tokens[i] in (',', ';'):
            names.append(tokens[start:i])
            start = i + 1
    return tokens[:end], names


def compare(before: str, after: str,
            allowed: dict[tuple[str, ...], set[tuple[str, ...]]]) -> list[dict]:
    """Allow only diagnosed clause removals or removal of their unused names."""
    old, new = chunks(before), chunks(after)
    j = 0
    changes = []
    for kind, tokens in old:
        if j < len(new) and new[j] == (kind, tokens):
            j += 1
            continue
        if kind != 'clause' or tokens[:2] != ('use', 'type') or tokens not in allowed:
            raise ValueError(f'unapproved token change near {" ".join(tokens)}')
        replacement = ()
        _, old_names = clause_parts(tokens)
        removed = set(old_names)
        if j < len(new) and new[j][0] == 'clause':
            candidate = new[j][1]
            old_kind, old_names = clause_parts(tokens)
            new_kind, new_names = clause_parts(candidate)
            if (old_kind == new_kind and new_names
                    and Counter(new_names) < Counter(old_names)):
                replacement = candidate
                removed -= set(new_names)
                j += 1
        if not removed <= allowed[tokens]:
            raise ValueError(f'clause removal includes a name without an unused diagnostic: {tokens}')
        changes.append(dict(before=' '.join(tokens), after=' '.join(replacement)))
    if j != len(new):
        raise ValueError('unapproved inserted tokens')
    return changes


def baseline_records(root: Path, base: str, directory: Path) -> dict[str, dict]:
    """Bind baseline diagnostics and split units to the requested git revision."""
    revision = subprocess.check_output(['git', 'rev-parse', base + '^{commit}'],
                                       cwd=root, text=True).strip()
    summary = json.loads((directory / 'summary.json').read_text())
    if summary['head'] != revision:
        raise ValueError('baseline logs refer to a different git revision')
    records = {}
    for record in summary['results']:
        problem = record['problem']
        for filename, key in [('spark_spec.ada', 'source_sha256'), ('spark.gpr', 'project_sha256')]:
            original = subprocess.check_output(['git', 'show',
                f'{revision}:algoveri_data/{problem}/{filename}'], cwd=root)
            if hashlib.sha256(original).hexdigest() != record[key]:
                raise ValueError(f'{problem}: baseline input differs from --base')
        instance = f'algoveri_data/{problem}/spark_instance.ada'
        present = subprocess.check_output(
            ['git', 'ls-tree', '--name-only', revision, '--', instance], cwd=root, text=True)
        expected = None
        if present.strip():
            original = subprocess.check_output(['git', 'show', f'{revision}:{instance}'], cwd=root)
            expected = hashlib.sha256(original).hexdigest()
        if record.get('instance_sha256') != expected:
            raise ValueError(f'{problem}: baseline instance differs from --base')
        for filename, expected in record['unit_sha256'].items():
            if digest(directory / problem / filename) != expected:
                raise ValueError(f'{problem}: baseline split unit changed')
        if digest(directory / problem / 'build.log') != record['log_sha256']:
            raise ValueError(f'{problem}: baseline diagnostic log changed')
        records[problem] = record
    return records


def main() -> int:
    """Check every selected spec and retain each approved token difference."""
    start = time.monotonic()
    cli = parser(__doc__)
    cli.add_argument('--base', required=True)
    cli.add_argument('--baseline-logs', type=Path, required=True)
    args = cli.parse_args()
    results = []
    try:
        safe_output(args.output, args.root)
        records = baseline_records(args.root, args.base, args.baseline_logs)
        for source in problems(args.root, args.problem):
            if source.parent.name not in records:
                raise ValueError(f'{source.parent.name}: missing baseline evidence')
            relative = source.relative_to(args.root)
            old = subprocess.check_output(['git', 'show', f'{args.base}:{relative}'],
                                          cwd=args.root, text=True)
            new = source.read_text()
            allowed = unused_clauses(args.baseline_logs / source.parent.name)
            try:
                changes = compare(old, new, allowed)
                results.append(dict(problem=source.parent.name, changes=changes, findings=[]))
            except ValueError as error:
                results.append(dict(problem=source.parent.name, changes=[], findings=[str(error)]))
        write_summary(args.output, args.root, results, start)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f'Token gate: {error}', file=sys.stderr)
        return 2
    for result in results:
        for change in result['changes']:
            print(f"{result['problem']}: {change['before']} -> {change['after'] or '(removed)'}")
        for finding in result['findings']:
            print(f"{result['problem']}: {finding}")
    failures = sum(bool(r['findings']) for r in results)
    print(f'Tokens: {len(results)} specs, {failures} failed; evidence: {args.output}')
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
