"""Compile every supplied SPARK spec with strict warnings and style checks.

Run as python -m scripts.spark_checks.compile --output <evidence-directory>.
GPR_PROJECT_PATH supplies SPARKlib; gnatchop and gprbuild must be on PATH.
Only the four named unconditional validity-predicate formals are allowed.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import time

try:
    from .common import LOCATION, command, parser, prepare, problems, subprograms, write_summary
except ImportError:
    from common import LOCATION, command, parser, prepare, problems, subprograms, write_summary


SWITCHES = ['-gnatc', '-gnatwa', '-gnatw.X', '-gnatVa',
            '-gnaty3aAbBcefhiIklmnOprStux', '-gnat2022', '-gnatW8']


@dataclass(frozen=True)
class Allowance:
    """A reviewed unused formal and the complete diagnostic it permits."""

    problem: str
    entity: str
    parameter: str
    diagnostic: str
    reason: str


ALLOWANCES = tuple(Allowance(
    problem, 'is_valid', parameter,
    f'warning: formal parameter "{parameter}" is not referenced [-gnatwf]',
    'The formal and literal True body mirror the Verus is_valid predicate.')
    for problem, parameter in [('queue_dequeue', 'Q'), ('queue_enqueue', 'Queue'),
                               ('stack_pop', 'Stack'), ('stack_push', 'Stack')])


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
        allowance = next((a for a in expected if a.entity == entity
                          and a.diagnostic == diagnostic
                          and re.search(r'"' + re.escape(a.parameter) + r'"', diagnostic)), None)
        if allowance is None or allowance in seen:
            findings.append(line)
        else:
            seen.add(allowance)
    stale = [f'{a.problem}.{a.entity}({a.parameter}): stale allowance' for a in expected - seen]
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
    return dict(problem=problem, units=len(units), exit=result.returncode,
                findings=findings, stale=stale, seconds=time.monotonic() - start)


def main() -> int:
    """Check the selected problems and retain machine-readable evidence."""
    start = time.monotonic()
    args = parser(__doc__).parse_args()
    try:
        sources = problems(args.root, args.problem)
        args.output = args.output.resolve()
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
