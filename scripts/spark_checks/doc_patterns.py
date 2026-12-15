"""Audit expression shapes in named GNATdoc extractor failures.

Run as python -m scripts.spark_checks.doc_patterns to write a JSON report
to standard output. The token/parenthesis scan describes observed expression
shapes; it does not establish a sufficient condition for an extractor failure.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

try:
    from .common import ROOT, lex, subprograms
except ImportError:
    from common import ROOT, lex, subprograms


def expression_patterns(declaration: str) -> dict:
    """Locate quantified and declare expressions inside an expression body."""
    tokens = lex(declaration)
    body = next((i + 1 for i, token in enumerate(tokens) if token.text == 'is'), len(tokens))
    if body == len(tokens) or tokens[body].text != '(':
        return dict(quantifiers=[], nested_declares=[])
    depth = 0
    quantifiers = []
    declares = []
    for i in range(body, len(tokens) - 1):
        token = tokens[i]
        depth += (token.text == '(') - (token.text == ')')
        if depth == 0:
            break
        if token.text == 'for' and tokens[i + 1].text in ('all', 'some'):
            quantifiers.append(dict(line=declaration.count('\n', 0, token.start) + 1, depth=depth))
        if token.text == 'declare' and depth > 1:
            declares.append(dict(line=declaration.count('\n', 0, token.start) + 1, depth=depth))
    return dict(quantifiers=quantifiers, nested_declares=declares)


def audit(root: Path, allowances: list[dict], diagnostic: str) -> list[dict]:
    """Classify every named crash from its exact expression-function body."""
    results = []
    for entry in allowances:
        if entry['diagnostic'] != diagnostic:
            continue
        source = (root / 'algoveri_data' / entry['problem'] / 'spark_spec.ada').read_text()
        source = source.split('\npackage body ', 1)[0]
        matches = [s for s in subprograms(source) if s.name == entry['entity']]
        if len(matches) != 1:
            raise ValueError(f"ambiguous crash declaration: {entry['problem']}.{entry['entity']}")
        declaration = matches[0]
        text = '\n'.join(source.splitlines()[declaration.line - 1:declaration.end_line])
        shapes = expression_patterns(text)
        pattern = ('nested_quantified_expression' if any(q['depth'] > 1 for q in shapes['quantifiers'])
                   else 'nested_declare_expression' if shapes['nested_declares']
                   else 'unexplained')
        results.append(dict(problem=entry['problem'], unit=entry['unit'], entity=entry['entity'],
                            pattern=pattern, **shapes))
    return results


def main() -> int:
    """Print all named crash patterns and fail on an unexplained declaration."""
    try:
        from .docs import CRASH, read_allowances
    except ImportError:
        from docs import CRASH, read_allowances
    entries = read_allowances(Path(__file__).with_name('doc_allowances.json'))
    results = audit(ROOT, entries, CRASH)
    counts = {name: sum(r['pattern'] == name for r in results)
              for name in ('nested_quantified_expression', 'nested_declare_expression', 'unexplained')}
    print(json.dumps(dict(method='expression-body token/parenthesis scan', counts=counts, results=results), indent=2))
    return int(bool(counts['unexplained']))


if __name__ == '__main__':
    sys.exit(main())
