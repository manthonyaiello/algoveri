"""Run GNATdoc 26.0.0 in GNAT trailing style over private spec declarations.

Run as python -m scripts.spark_checks.docs --output <evidence-directory>
--sparklib <library-directory>. Compile the selected specs first. Temporary
projects exclude dependency documentation while retaining the original source
and compiler switches. Named extractor failures still require source comments
and parameter/return coverage; missing or changed failures reject allowances.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

try:
    from .common import LOCATION, ROOT, command, parser, placement, prepare, problems, subprograms, write_summary
except ImportError:
    from common import LOCATION, ROOT, command, parser, placement, prepare, problems, subprograms, write_summary


CRASH = 'raised PROGRAM_ERROR : gnatdoc-comments-extractor-trailing.adb:843 explicit raise'


def coverage(source: str) -> list[str]:
    """Require trailing documentation even for functions the extractor skips."""
    findings = placement(source)
    for subprogram in subprograms(source):
        tags = {m[1].lower() for m in re.finditer(r'@param\s+(\w+)\s+\S', subprogram.comment)}
        for parameter in subprogram.parameters:
            if parameter not in tags:
                findings.append(f'{subprogram.name}: undocumented parameter {parameter}')
        for parameter in tags - set(subprogram.parameters):
            findings.append(f'{subprogram.name}: unknown parameter tag {parameter}')
        if not subprogram.comment:
            findings.append(f'{subprogram.name}: missing trailing documentation')
        if subprogram.kind == 'function' and not re.search(r'@return\s+\S', subprogram.comment):
            findings.append(f'{subprogram.name}: undocumented return value')
    return findings


def classify(problem: str, log: str, units: list[Path], allowances: list[dict]) -> list[str]:
    """Accept only complete, named extractor failures and reject unknown output."""
    expected = {(a['unit'], a['entity']): a for a in allowances if a['problem'] == problem}
    seen = set()
    sources = {p.name: p.read_text() for p in units}
    findings = []
    lines = log.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if not line.strip():
            continue
        match = LOCATION.fullmatch(line)
        if not match or Path(match[1]).name not in sources:
            findings.append(line)
            continue
        filename, number, column, message = match.groups()
        basename = Path(filename).name
        entity = next((s.name for s in subprograms(sources[basename])
                       if s.line == int(number)), '')
        key = (basename, entity)
        if message != 'internal error:' or key not in expected or key in seen:
            findings.append(line)
            continue
        following = [LOCATION.fullmatch(s) for s in lines[i:i + 4]]
        if len(following) != 4 or not all(
                m and m.groups()[:3] == match.groups()[:3] for m in following):
            findings.append(f'{line} malformed extractor failure')
            continue
        detail = [m[4] for m in following]
        if (detail[0] != expected[key]['diagnostic']
                or not re.fullmatch(r'Load address: 0x[0-9a-f]+', detail[1])
                or detail[2] != 'Call stack traceback locations:'
                or not re.fullmatch(r'0x[0-9a-f]+(?: 0x[0-9a-f]+)*', detail[3])):
            findings.append(f'{line} changed extractor failure')
            continue
        seen.add(key)
        i += 4
    findings.extend(f'{unit}.{entity}: stale documentation allowance'
                    for unit, entity in sorted(expected.keys() - seen))
    return findings


def read_allowances(path: Path) -> list[dict]:
    """Load exact declaration names and reasons for retained extractor bugs."""
    entries = json.loads(path.read_text())
    seen = set()
    for entry in entries:
        if (set(entry) != {'problem', 'unit', 'entity', 'diagnostic', 'reason'}
                or not all(isinstance(v, str) and v.strip() and '\n' not in v for v in entry.values())
                or entry['diagnostic'] != CRASH):
            raise ValueError('invalid documentation allowance')
        key = (entry['problem'], entry['unit'], entry['entity'])
        if key in seen:
            raise ValueError(f'duplicate documentation allowance: {key}')
        seen.add(key)
    return entries


def check(source: Path, output: Path, sparklib: Path, tool: str, allowances: list[dict]) -> dict:
    """Generate fresh documentation and retain the exact report for one problem."""
    start = time.monotonic()
    problem = source.parent.name
    directory = output / problem
    units = prepare(source, directory)
    exclusions = ', '.join('"' + str((sparklib / name).resolve()) + '"'
                           for name in ('sparklib.gpr', 'sparklib_common.gpr'))
    documentation = (
        '   package Documentation is\n'
        f'      for Excluded_Project_Files use ({exclusions});\n'
        '   end Documentation;\nend Spark;')
    project = directory / 'spark.gpr'
    project.write_text(re.sub(r'(?i)end\s+Spark;', documentation, project.read_text()))
    findings = []
    specs = [p for p in units if p.suffix == '.ads']
    for unit in specs:
        findings.extend(f'{unit.name}: {f}' for f in coverage(unit.read_text()))
    result = command([tool, '-P', 'spark.gpr', '--style=gnat',
                      '--generate=private', '--warnings', '-O', 'html'],
                     directory, directory / 'doc.log')
    findings.extend(classify(problem, result.stdout, units, allowances))
    index = directory / 'html/index.html'
    if not index.is_file():
        findings.append('GNATdoc produced no index.html')
    else:
        content = index.read_text()
        for unit in specs:
            match = re.search(r'(?im)^package\s+(\w+)', unit.read_text())
            if match and match[1].lower() not in content.lower():
                findings.append(f'{unit.name}: package missing from index')
    return dict(problem=problem, units=len(specs), exit=result.returncode,
                findings=findings, seconds=time.monotonic() - start)


def main() -> int:
    """Check documentation, placement, coverage and named tool exceptions."""
    start = time.monotonic()
    cli = parser(__doc__)
    cli.add_argument('--sparklib', type=Path, required=True)
    cli.add_argument('--gnatdoc', default=shutil.which('gnatdoc') or 'gnatdoc')
    cli.add_argument('--allowances', type=Path, default=Path(__file__).with_name('doc_allowances.json'))
    args = cli.parse_args()
    try:
        version = subprocess.run([args.gnatdoc, '--version'], text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout.strip()
        if version != 'GNATdoc 26.0.0 (20260415)':
            raise ValueError(f'expected GNATdoc 26.0.0 (20260415), got {version}')
        if not all((args.sparklib / n).is_file() for n in ('sparklib.gpr', 'sparklib_common.gpr')):
            raise ValueError('SPARKlib project files missing')
        allowances = read_allowances(args.allowances)
        sources = problems(args.root, args.problem)
        args.output = args.output.resolve()
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(lambda p: check(p, args.output, args.sparklib,
                                                   args.gnatdoc, allowances), sources))
        write_summary(args.output, args.root, results, start)
    except (OSError, ValueError) as error:
        print(f'Documentation gate: {error}', file=sys.stderr)
        return 2
    for result in results:
        for finding in result['findings']:
            print(f"{result['problem']}: {finding}")
    failures = sum(bool(r['exit'] or r['findings']) for r in results)
    print(f'Documentation: {len(results)} specs, {failures} failed; evidence: {args.output}')
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
