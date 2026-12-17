"""Shared source preparation and diagnostic handling for SPARK checks."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import time


ROOT = Path(__file__).resolve().parents[2]
TOKEN = re.compile(
    r'--[^\n]*|"(?:[^"]|"")*"|\'(?:[^\n])\'|'
    r'[a-zA-Z][\w]*|[0-9][0-9_]*(?:#[0-9a-fA-F_.]+#|\.[0-9][0-9_]*)?(?:[Ee][+-]?[0-9_]+)?|'
    r'=>|:=|\.\.|\*\*|/=|<=|>=|<<|>>|[^\s]', re.ASCII)
LOCATION = re.compile(r'^(.*\.(?:ads|adb|gpr)):(\d+):(\d+): (.*)$')


@dataclass(frozen=True)
class Lexeme:
    """An Ada lexical token and its source offsets."""

    text: str
    start: int
    end: int


@dataclass(frozen=True)
class Subprogram:
    """A subprogram declaration with its profile and trailing comment."""

    name: str
    kind: str
    line: int
    end_line: int
    parameters: tuple[str, ...]
    comment: str


def lex(source: str) -> list[Lexeme]:
    """Read case-insensitive Ada tokens while preserving literal spelling."""
    return [Lexeme(m[0] if m[0].startswith(('"', "'")) else m[0].lower(),
                   m.start(), m.end())
            for m in TOKEN.finditer(source) if not m[0].startswith('--')]


def subprograms(source: str) -> list[Subprogram]:
    """Find spec subprogram profiles and their adjacent trailing comments."""
    tokens = lex(source)
    lines = source.splitlines()
    result = []
    for i, token in enumerate(tokens[:-1]):
        if token.text not in ('function', 'procedure'):
            continue
        if source[source.rfind('\n', 0, token.start) + 1:token.start].strip():
            continue
        name = tokens[i + 1].text
        j = i + 2
        parameters = []
        if tokens[j].text == '(':
            depth = 1
            j += 1
            group = []
            while depth:
                text = tokens[j].text
                if depth == 1 and text == ':':
                    parameters.extend(t.text for t in group if t.text != ',')
                    group = []
                elif depth == 1 and text == ';':
                    group = []
                elif depth == 1:
                    group.append(tokens[j])
                depth += (text == '(') - (text == ')')
                j += 1
        depth = 0
        while j < len(tokens):
            text = tokens[j].text
            depth += (text == '(') - (text == ')')
            if depth == 0 and text == ';':
                break
            j += 1
        if j == len(tokens):
            raise ValueError(f'unterminated declaration: {name}')
        end_line = source.count('\n', 0, tokens[j].end) + 1
        trailing = []
        for line in lines[end_line:]:
            if not line.lstrip().startswith('--'):
                break
            if re.match(r'\s*--\s*</?\w+>\s*$', line):
                break
            trailing.append(line)
        result.append(Subprogram(name, token.text,
                                 source.count('\n', 0, token.start) + 1,
                                 end_line, tuple(parameters), '\n'.join(trailing)))
    return result


def parser(description: str) -> argparse.ArgumentParser:
    """Provide common source-selection and evidence-directory arguments."""
    result = argparse.ArgumentParser(description=description)
    result.add_argument('--root', type=Path, default=ROOT)
    result.add_argument('--problem', action='append', help='repeat to select problems')
    result.add_argument('--output', type=Path, required=True)
    return result


def problems(root: Path, selection: list[str] | None) -> list[Path]:
    """Select existing supplied specs, rejecting empty or misspelled inputs."""
    paths = sorted((root / 'algoveri_data').glob('*/spark_spec.ada'))
    missing = [p.parent.name for p in (root / 'algoveri_data').glob('*/spark.gpr')
               if not (p.parent / 'spark_spec.ada').is_file()]
    if len(paths) != 77 or missing:
        raise ValueError(f'expected 77 SPARK specs, found {len(paths)}; missing: {missing}')
    if selection:
        unknown = set(selection) - {p.parent.name for p in paths}
        if unknown:
            raise ValueError(f'unknown problems: {sorted(unknown)}')
        paths = [p for p in paths if p.parent.name in selection]
    if not paths:
        raise ValueError('no SPARK specifications selected')
    return paths


def command(args: list[str], directory: Path, log: Path) -> subprocess.CompletedProcess:
    """Run a tool and retain its complete combined output."""
    result = subprocess.run(args, cwd=directory, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    log.write_text(result.stdout)
    return result


def safe_output(directory: Path, root: Path = ROOT) -> None:
    """Refuse repository directories and their ancestors as destructive outputs."""
    protected = [root.resolve(), ROOT.resolve()]
    common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'],
                            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if common.returncode == 0:
        protected.append(Path(common.stdout.strip()).resolve().parent)
    output = directory.resolve()
    if any(output == p or output in p.parents or p in output.parents for p in protected):
        raise ValueError('output must be outside repository directories and their ancestors')


def digest(path: Path) -> str:
    """Compute a file's byte hash for source and evidence provenance."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(source: Path, directory: Path) -> list[Path]:
    """Split the unchanged spec into a fresh directory with its own project."""
    safe_output(directory)
    if directory.exists():
        shutil.rmtree(directory)
    directory.mkdir(parents=True)
    (directory / 'obj').mkdir()
    shutil.copy2(source.parent / 'spark.gpr', directory / 'spark.gpr')
    result = command(['gnatchop', '-gnat2022', '-q', '-w', str(source.resolve()),
                      str(directory.resolve())], directory, directory / 'chop.log')
    if result.returncode or result.stdout.strip():
        raise ValueError(f'{source.parent.name}: source splitting failed')
    instance = source.parent / 'spark_instance.ada'
    if instance.is_file():
        result = command(['gnatchop', '-gnat2022', '-q', str(instance.resolve()),
                          str(directory.resolve())], directory, directory / 'instance-chop.log')
        if result.returncode or result.stdout.strip():
            raise ValueError(f'{source.parent.name}: instance splitting failed')
    units = sorted(directory.glob('*.ad[bs]'))
    if not units or not any(p.suffix == '.ads' for p in units):
        raise ValueError(f'{source.parent.name}: no spec units produced')
    return units


def write_summary(output: Path, root: Path, results: list[dict], start: float) -> None:
    """Record the checked revision, dirty state, findings and elapsed times."""
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
    status = subprocess.check_output(['git', 'status', '--porcelain'], cwd=root, text=True)
    output.mkdir(parents=True, exist_ok=True)
    (output / 'summary.json').write_text(json.dumps(dict(
        head=revision, clean=not status, seconds=time.monotonic() - start,
        results=results), indent=2) + '\n')


def placement(source: str) -> list[str]:
    """Reject separated comment blocks immediately preceding declarations."""
    lines = source.splitlines()
    findings = []
    i = 0
    while i < len(lines):
        if not lines[i].lstrip().startswith('--'):
            i += 1
            continue
        first = i
        while i < len(lines) and lines[i].lstrip().startswith('--'):
            i += 1
        prose = [line for line in lines[first:i]
                 if not re.match(r'\s*--\s*(?:</?\w+>|-*)\s*$', line)]
        separated = first == 0 or not lines[first - 1].strip() or bool(
            re.search(r'\b(?:is|record|private|declare)\s*$', lines[first - 1]))
        following = lines[i] if i < len(lines) else ''
        if prose and separated and re.match(
                r'\s*(?:(?:type|subtype|function|procedure)\b|\w+\s*:)', following,
                re.IGNORECASE):
            findings.append(f'line {first + 1}: documentation precedes its declaration')
    return findings
