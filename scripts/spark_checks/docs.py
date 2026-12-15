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
    from .common import LOCATION, ROOT, command, lex, parser, placement, prepare, problems, safe_output, subprograms, write_summary
except ImportError:
    from common import LOCATION, ROOT, command, lex, parser, placement, prepare, problems, safe_output, subprograms, write_summary


CRASH = 'raised PROGRAM_ERROR : gnatdoc-comments-extractor-trailing.adb:843 explicit raise'
RENAMING = '<PackageRenamingDecl>'
RENAMING_OUTPUT = re.compile(r'^<PackageRenamingDecl \["(\w+)"\] (.*\.ads):(\d+):(\d+)-(\d+):(\d+)>$')
TEMPLATE_ERROR = re.compile(r'(?im)^.*(?:could not open|cannot open|not found|no such file).*\btemplate[/\\].*$')


def resolve_gnatdoc(tool: str) -> str:
    """Resolve the executable path so GNATdoc can locate its HTML templates."""
    executable = shutil.which(tool)
    if executable is None:
        raise FileNotFoundError(f'GNATdoc executable not found: {tool}')
    return str(Path(executable).resolve())


def trailing(source: str, offset: int) -> str:
    """Read a declaration's inline and adjacent following comment lines."""
    rest = source[offset:].splitlines()
    if not rest:
        return ''
    result = []
    if rest[0].strip():
        if not rest[0].lstrip().startswith('--'):
            return ''
        result.append(rest[0])
    for line in rest[1:]:
        if (not line.lstrip().startswith('--')
                or re.match(r'\s*--\s*</?\w+>\s*$', line)):
            break
        result.append(line)
    return '\n'.join(result)


def declaration_coverage(source: str) -> list[str]:
    """Check packages, types, objects, fields, discriminants and enum literals."""
    tokens = lex(source)
    by_offset = {t.start: i for i, t in enumerate(tokens)}
    functions = subprograms(source)
    findings = []
    records = []
    declarations = re.finditer(r'(?im)^[ \t]*(type|subtype|package)\s+(\w+)\b', source)
    for match in declarations:
        start = match.start(1)
        line = source.count('\n', 0, start) + 1
        if any(s.line <= line <= s.end_line for s in functions):
            continue
        i = by_offset[start]
        j = i
        depth = 0
        record_depth = 0
        while j < len(tokens):
            text = tokens[j].text
            depth += (text == '(') - (text == ')')
            if text == 'record':
                record_depth += -1 if tokens[j - 1].text == 'end' else 1
            if text == 'is' and match[1].lower() == 'package':
                if tokens[j + 1].text != 'new':
                    break
            if text == ';' and depth == 0 and record_depth == 0:
                break
            j += 1
        if j >= len(tokens):
            findings.append(f'{match[2]}: unrecognized declaration shape')
            continue
        comment = trailing(source, tokens[j].end)
        generic_formal = match[1].lower() == 'type' and any(
            t.text == 'private' for t in tokens[i:j])
        formal_doc = re.search(r'@formal\s+' + re.escape(match[2]) + r'\s+\S', source, re.IGNORECASE)
        if not comment and not (generic_formal and formal_doc):
            findings.append(f'{match[2]}: missing trailing declaration documentation')
        if any(t.text == 'record' for t in tokens[i:j]):
            records.append((tokens[i].start, tokens[j].end, comment))
            if tokens[i + 2].text == '(':
                k = i + 3
                names = []
                while k < j and tokens[k].text != ')':
                    if tokens[k].text == ':':
                        for name in names:
                            if not re.search(r'@field\s+' + re.escape(name) + r'\s+\S', comment, re.IGNORECASE):
                                findings.append(f'{match[2]}: undocumented discriminant {name}')
                        names = []
                        while k < j and tokens[k].text not in (';', ')'):
                            k += 1
                    else:
                        if tokens[k].text != ',':
                            names.append(tokens[k].text)
                        k += 1
        if match[1].lower() == 'type':
            is_index = next((k for k in range(i, j) if tokens[k].text == 'is'), None)
            if is_index is not None and tokens[is_index + 1].text == '(':
                for literal in tokens[is_index + 2:j]:
                    if literal.text in (',', ')'):
                        continue
                    after_literal = source[literal.end:source.find('\n', literal.end)]
                    inline = re.match(r'\s*[,)]?\s*--\s*\S', after_literal)
                    if not inline and not re.search(r'@enum\s+' + re.escape(literal.text) + r'\s+\S', comment, re.IGNORECASE):
                        findings.append(f'{match[2]}: undocumented enumeration literal {literal.text}')
    for match in re.finditer(r'(?im)^[ \t]*([a-z]\w*(?:\s*,\s*[a-z]\w*)*)\s*:', source):
        line = source.count('\n', 0, match.start(1)) + 1
        if any(s.line <= line <= s.end_line for s in functions):
            continue
        start = by_offset[match.start(1)]
        depth = 0
        j = start
        while j < len(tokens):
            depth += (tokens[j].text == '(') - (tokens[j].text == ')')
            if tokens[j].text == ';' and depth == 0:
                break
            j += 1
        if j >= len(tokens):
            findings.append(f'{match[1]}: unrecognized object declaration')
            continue
        comment = trailing(source, tokens[j].end)
        parent_comment = next((c for a, b, c in records if a < match.start(1) < b), '')
        for name in re.split(r'\s*,\s*', match[1]):
            field_doc = re.search(r'@field\s+' + re.escape(name) + r'\s+\S', parent_comment, re.IGNORECASE)
            formal_doc = re.search(r'@formal\s+' + re.escape(name) + r'\s+\S', source, re.IGNORECASE)
            if not comment and not field_doc and not formal_doc:
                findings.append(f'{name}: missing trailing object or field documentation')
    return findings


def coverage(source: str) -> list[str]:
    """Require trailing documentation even for functions the extractor skips."""
    findings = placement(source) + declaration_coverage(source)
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


def unexplained_exit(code: int, log: str, matched: bool) -> bool:
    """Accept status one only when a complete named extractor failure explains it."""
    return code != 0 and not (code == 1 and matched and CRASH in log)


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
        renaming = RENAMING_OUTPUT.fullmatch(line)
        if renaming:
            name, filename, number, *_ = renaming.groups()
            key = (Path(filename).name, name.lower())
            if (key in expected and key not in seen
                    and expected[key]['diagnostic'] == RENAMING
                    and key[0] in sources
                    and re.match(r'\s*package\s+' + re.escape(name) + r'\s+renames\b',
                                 sources[key[0]].splitlines()[int(number) - 1], re.IGNORECASE)):
                seen.add(key)
            else:
                findings.append(line)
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
                or entry['diagnostic'] not in (CRASH, RENAMING)):
            raise ValueError('invalid documentation allowance')
        if not (ROOT / 'algoveri_data' / entry['problem'] / 'spark_spec.ada').is_file():
            raise ValueError('documentation allowance names an absent problem')
        key = (entry['problem'], entry['unit'], entry['entity'])
        if key in seen:
            raise ValueError(f'duplicate documentation allowance: {key}')
        seen.add(key)
    return entries


def check(source: Path, output: Path, sparklib: Path, tool: str, allowances: list[dict]) -> dict:
    """Generate fresh documentation and retain the exact report for one problem."""
    start = time.monotonic()
    tool = resolve_gnatdoc(tool)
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
    if TEMPLATE_ERROR.search(result.stdout):
        findings.append('GNATdoc could not load its HTML templates')
    if unexplained_exit(result.returncode, result.stdout,
                        not findings and any(a['problem'] == problem for a in allowances)):
        findings.append(f'unexplained GNATdoc exit status {result.returncode}')
    index = directory / 'html/index.html'
    if not index.is_file():
        findings.append('GNATdoc produced no index.html')
    else:
        content = index.read_text()
        for unit in specs:
            match = re.search(r'(?im)^package\s+(\w+)', unit.read_text())
            if match and match[1].lower() not in content.lower():
                findings.append(f'{unit.name}: package missing from index')
    return dict(problem=problem, units=len(specs), exit=(result.returncode or 1) if findings else 0,
                tool_exit=result.returncode,
                findings=findings, seconds=time.monotonic() - start)


def main() -> int:
    """Check documentation, placement, coverage and named tool exceptions."""
    start = time.monotonic()
    cli = parser(__doc__)
    cli.add_argument('--sparklib', type=Path, required=True)
    cli.add_argument('--gnatdoc', default='gnatdoc')
    cli.add_argument('--allowances', type=Path, default=Path(__file__).with_name('doc_allowances.json'))
    args = cli.parse_args()
    try:
        args.gnatdoc = resolve_gnatdoc(args.gnatdoc)
        version = subprocess.run([args.gnatdoc, '--version'], text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout.strip()
        if version != 'GNATdoc 26.0.0 (20260415)':
            raise ValueError(f'expected GNATdoc 26.0.0 (20260415), got {version}')
        if not all((args.sparklib / n).is_file() for n in ('sparklib.gpr', 'sparklib_common.gpr')):
            raise ValueError('SPARKlib project files missing')
        allowances = read_allowances(args.allowances)
        sources = problems(args.root, args.problem)
        args.output = args.output.resolve()
        safe_output(args.output, args.root)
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
