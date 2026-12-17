"""Compile every supplied SPARK spec with strict warnings and style checks.

Run as python -m scripts.spark_checks.compile --output <evidence-directory>.
GPR_PROJECT_PATH supplies SPARKlib; gnatchop and gprbuild must be on PATH.
Twelve named findings retain the supplied interfaces and context clauses.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import time

try:
    from .common import LOCATION, command, digest, parser, prepare, problems, safe_output, subprograms, write_summary
except ImportError:
    from common import LOCATION, command, digest, parser, prepare, problems, safe_output, subprograms, write_summary


SWITCHES = ['-gnatc', '-gnatwa', '-gnatw.X', '-gnatVa',
            '-gnaty3aAbBcefhiIklmnOprStux', '-gnat2022', '-gnatW8']


@dataclass(frozen=True)
class Allowance:
    """A reviewed unused formal and the complete diagnostic it permits."""

    problem: str
    unit: str
    diagnostic: str
    reason: str
    entity: str = ''
    parameter: str = ''


ALLOWANCES = tuple(Allowance(
    problem, problem + '.ads',
    f'warning: formal parameter "{parameter}" is not referenced [-gnatwf]',
    'The formal and literal True body mirror the Verus is_valid predicate.',
    'is_valid', parameter)
    for problem, parameter in [('queue_dequeue', 'Q'), ('queue_enqueue', 'Queue'),
                               ('stack_pop', 'Stack'), ('stack_push', 'Stack')]) + tuple(
    Allowance(problem, problem + suffix,
              'warning: unit "Ada.Unchecked_Deallocation" is not referenced [-gnatwu]',
              'The context clause lets an answer deallocate owned nodes.')
    for problem, suffix in [('bst_delete', '.ads'), ('llrbt_delete', '.adb'),
                            ('ternarysearchtree_delete', '.ads'),
                            ('ternarysearchtree_insert', '.ads'), ('trie_delete', '.ads')]
) + tuple(
    Allowance(problem, problem + '.ads',
              'warning: no entities of "SPARK.Big_Integers" are referenced [-gnatwu]',
              'The supplied context and use clauses make mathematical integers available to answers.')
    for problem in ('segmenttree_build', 'segmenttree_modify', 'segmenttree_query'))


def classify(problem: str, log: str, units: list[Path]) -> tuple[list[str], list[str]]:
    """Reject extra findings and missing allowances, independent of line shifts."""
    sources = {p.name: p.read_text() for p in units}
    expected = {a for a in ALLOWANCES if a.problem == problem}
    seen = set()
    findings = []
    distinct = set()
    for line in log.splitlines():
        if not line.strip():
            continue
        match = LOCATION.fullmatch(line)
        if not match:
            findings.append(line)
            continue
        filename, number, column, diagnostic = match.groups()
        basename = Path(filename).name
        if basename not in sources:
            findings.append(line)
            continue
        key = (basename, int(number), int(column), diagnostic)
        if key in distinct:
            continue
        distinct.add(key)
        entity = next((s.name for s in subprograms(sources[basename])
                       if s.line <= int(number) <= s.end_line), '')
        allowance = next((a for a in expected if a.unit == basename
                          and (not a.entity or a.entity == entity)
                          and a.diagnostic == diagnostic
                          and (not a.parameter or re.search(r'"' + re.escape(a.parameter) + r'"', diagnostic))), None)
        if allowance is None or allowance in seen:
            findings.append(line)
        else:
            seen.add(allowance)
    stale = [f'{a.problem}/{a.unit} {a.entity}({a.parameter}): stale allowance' for a in expected - seen]
    return findings, sorted(stale)


def check(source: Path, output: Path) -> dict:
    """Compile a freshly split problem and compare its named diagnostics."""
    start = time.monotonic()
    problem = source.parent.name
    directory = output / problem
    units = prepare(source, directory)
    args = ['gprbuild', '-q', '-c', '-f', '-u', '-P', 'spark.gpr',
            *[p.name for p in units], '-cargs:Ada', *SWITCHES]
    result = command(args, directory, directory / 'build.log')
    findings, stale = classify(problem, result.stdout, units)
    instance = source.parent / 'spark_instance.ada'
    return dict(problem=problem, units=len(units), exit=result.returncode,
                findings=findings, stale=stale, seconds=time.monotonic() - start,
                source_sha256=digest(source), project_sha256=digest(source.parent / 'spark.gpr'),
                instance_sha256=digest(instance) if instance.is_file() else None,
                unit_sha256={p.name: digest(p) for p in units},
                log_sha256=digest(directory / 'build.log'), command=args)


def main() -> int:
    """Check the selected problems and retain machine-readable evidence."""
    start = time.monotonic()
    args = parser(__doc__).parse_args()
    try:
        sources = problems(args.root, args.problem)
        args.output = args.output.resolve()
        safe_output(args.output, args.root)
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(lambda p: check(p, args.output), sources))
        write_summary(args.output, args.root, results, start)
    except (OSError, ValueError) as error:
        print(f'Compile gate: {error}', file=sys.stderr)
        return 2
    for result in results:
        for finding in result['findings'] + result['stale']:
            print(f"{result['problem']}: {finding}")
    failures = sum(bool(r['exit'] or r['findings'] or r['stale']) for r in results)
    print(f'Compile: {len(results)} specs, {failures} failed; evidence: {args.output}')
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
