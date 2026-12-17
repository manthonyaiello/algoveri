"""Compare what the fixed text of a SPARK answer refers to with its template.

GNATprove's front end records the declaration behind each name in its library
(.ali) files. A fixed name must have the same declaration in both.
"""

from collections import defaultdict
from pathlib import Path
import re

from .spark_source import SLOTS, regions


# Expanded library instances record library line numbers against the unit that
# declares them. Blank lines put the unit's own lines beyond every such number.
PADDING = 100_000
ENTITY = re.compile(r'(\d+)(\S)(\d+)([*+ ])("[^"]*"|[^\s{<(=\[]+)(.*)')
REFERENCE = re.compile(r"(?:(\d+)\|)?(\d+)(\D)(\d+)")


def pad_units(source, target):
    """Copy split units below the padding for one name-resolution run."""
    target.mkdir(parents=True)
    for path in source.iterdir():
        (target / path.name).write_text("\n" * PADDING + path.read_text())


def read_references(directory, units):
    """Map positions in the units to the declarations recorded for them.

    A declaration is its file, line, column, name, kind and generic-formal
    mark, preceded by whether the position declares or uses it.
    """
    found = defaultdict(set)

    def record(file, line, column, role, entity):
        """Keep one record at a position written in a unit."""
        if file in units and line > PADDING:
            found[file, line - PADDING, column].add((role, *entity))

    for path in sorted(Path(directory).glob("*.ali")):
        files, target, entity, current = [], None, None, None
        for line in path.read_text(encoding="latin-1").splitlines():
            if line.startswith("D "):
                files.append(line[2:].split()[0].strip('"'))
            elif line.startswith("X "):
                target, entity = line.split()[2], None
            elif entity and line.startswith(". "):
                rest = line[2:]
            elif target and (match := ENTITY.match(line)):
                number, kind, column, level, name, rest = match.groups()
                # Lowercase marks a generic for units and an object otherwise.
                if kind.islower() and kind not in "kuv":
                    kind = "object"
                number, column, current = int(number), int(column), target
                entity = (target, number, column, name.strip('"'), kind, level == "+")
                record(target, number, column, "declares", entity)
                # The text up to the first space describes the entity's type.
                rest = rest.partition(" ")[2]
            else:
                continue
            if line.startswith(("D ", "X ")):
                continue
            for item in rest.split():
                if match := REFERENCE.match(item):
                    if match[1]:
                        current = files[int(match[1]) - 1]
                    # Inside an instance of a generic in these units, the file is
                    # that of the instantiation and the line that of the generic.
                    if not (target in units and item[match.end():].startswith("[")):
                        role = "calls" if match[3] == "s" else "uses"
                        record(current, int(match[2]), int(match[4]), role, entity)
    return found


def fixed_lines(source):
    """Map each line number outside the editable regions to its fixed ordinal."""
    editable = set()
    for tag, (start, end) in regions(source).items():
        if tag in SLOTS:
            editable.update(range(source.count("\n", 0, start) + 2, source.count("\n", 0, end) + 1))
    numbers = [n for n in range(1, source.count("\n") + 2) if n not in editable]
    return {number: ordinal for ordinal, number in enumerate(numbers)}


def reference_errors(template, answer, template_results, answer_results):
    """Describe each fixed name whose declaration differs from the template's.

    The first two arguments are the directories of split units; the last two
    hold the library files of their padded copies.
    """
    units, sides = {p.name for p in Path(template).iterdir()}, []
    for directory, results in ((template, template_results), (answer, answer_results)):
        texts = {name: (Path(directory) / name).read_text() for name in units}
        lines = {name: fixed_lines(text) for name, text in texts.items()}
        fixed = {name: [texts[name].split("\n")[n - 1] for n in lines[name]] for name in units}
        uses = defaultdict(set)
        for (name, line, column), records in read_references(results, units).items():
            if line in lines[name]:
                for role, file, number, start, *rest in records:
                    ordinal = number
                    if file in units:
                        number -= PADDING
                        ordinal = lines[file].get(number)
                    # An editable declaration keeps its line for the diagnostic.
                    place = ("fixed", ordinal, start) if ordinal is not None else ("answer", number, start)
                    uses[name, lines[name][line], column].add((role, file, place, *rest))
        sides.append((fixed, uses))
    (fixed, expected), (supplied, actual) = sides
    if fixed != supplied:
        return ["The answer changes the fixed text"]
    if not expected or not actual:
        return ["Missing name resolution results"]
    errors = []
    for key in sorted(expected.keys() | actual.keys()):
        if expected[key] == actual[key]:
            continue
        name, ordinal, column = key
        text = fixed[name][ordinal]
        # A call through a formal subprogram names the actual one and may carry
        # the wrong file. It is harmless beside the template's own declaration.
        here = text[column - 1:].lstrip('"').lower()
        if expected[key] <= actual[key] and all(
                role == "calls" and place[0] == "answer" and not here.startswith(entity.lower())
                for role, _, place, entity, *_ in actual[key] - expected[key]):
            continue
        token = re.match(r"\w+|[^\w\s]+", text[column - 1:])
        added = [r for r in actual[key] if r[2][0] == "answer"]
        where = f'"{token[0] if token else ""}" in the fixed line "{text.strip()}"'
        if added:
            _, file, (_, number, _), declared, *_ = min(added, key=lambda r: r[2])
            errors.append(f'{file}:{number}: the declaration of "{declared}" changes the meaning of {where}')
        else:
            errors.append(f"{name}: the answer changes the meaning of {where}")
    return list(dict.fromkeys(errors))
