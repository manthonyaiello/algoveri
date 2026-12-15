"""Assemble SPARK answers and check source constructs outside proof coverage."""

import re


SLOTS = ("helpers", "proofs", "code")
TAG = re.compile(r"^[ \t]*--[ \t]*<(/?\w+)>[ \t]*$", re.M)


def mask_ada(source):
    """Blank comments, strings and character literals while preserving offsets."""
    return re.sub(r'--[^\n]*|"(?:[^"\n]|"")*"|\'(?:[^\'\n]|\'\')\'',
                  lambda m: re.sub(r"[^\n]", " ", m[0]), source)


def regions(source):
    """Locate nonnested, paired comment tags and reject ambiguous boundaries."""
    result, opened = {}, None
    for match in TAG.finditer(source):
        tag = match[1]
        if not tag.startswith("/"):
            if opened or tag in result:
                raise ValueError(f"Repeated or nested <{tag}> block")
            opened = (tag, match.end())
        else:
            if not opened or opened[0] != tag[1:]:
                raise ValueError(f"Unmatched <{tag}> block")
            result[opened[0]] = (opened[1], match.start())
            opened = None
    if opened:
        raise ValueError(f"Unclosed <{opened[0]}> block")
    return result


def check_fragment(source):
    """Reject context clauses and subunits in an editable template fragment."""
    text = mask_ada(source)
    context = re.search(r"(?:\A|;)\s*(?:(?:limited|private)\s+){0,2}with\s+"
                        r"[\w.]+(?:\s*,\s*[\w.]+)*\s*;", text, re.I)
    if context or re.search(r"\bseparate\b", text, re.I):
        raise ValueError("Context clauses and separate compilation units are forbidden; "
                         "put helper declarations and nested packages in helpers, "
                         "and their bodies in code.")


def assemble_answer(template, response):
    """Replace only the template's editable regions with tagged answer contents."""
    fenced = re.findall(r"```(?:ada|spark)?[ \t]*\n(.*?)```", response, re.S | re.I)
    answer = "\n".join(fenced) if fenced else response
    expected, supplied = regions(template), regions(answer)
    if "code" not in supplied or not answer[slice(*supplied["code"])].strip():
        raise ValueError("Missing code block; include -- <code> and -- </code> "
                         "around the implementation.")
    outside = answer
    for start, end in sorted(supplied.values(), reverse=True):
        outside = outside[:start] + " " * (end - start) + outside[end:]
    check_fragment(outside)
    if re.search(r"\b(package|procedure|function)\b", mask_ada(outside), re.I):
        raise ValueError("Separate compilation units are forbidden; put nested packages "
                         "and declarations inside helpers, proofs or code.")
    edits = []
    for tag in SLOTS:
        if tag not in expected:
            raise ValueError(f"Template is missing <{tag}>")
        if tag in supplied:
            content = answer[slice(*supplied[tag])]
            check_fragment(content)
            edits.append((*expected[tag], content))
    for start, end, content in sorted(edits, reverse=True):
        template = template[:start] + content + template[end:]
    return template


def source_errors(source):
    """Return construct names and source lines for proof bypasses in Ada text."""
    text = mask_ada(source)
    patterns = {
        "SPARK_Mode Off": r"\bspark_mode\s*(?:=>|\()\s*off\b",
        "Assume": r"\bpragma\s+assume\b",
        "suppressed checks": r"\bpragma\s+(?:suppress|suppress_all|assertion_policy|check_policy)\b",
        "suppressed warnings": r"\bpragma\s+(?:unreferenced|unmodified|unused)\b|"
                               r"\bwarnings\s*(?:=>\s*off\b|\([^;]*\boff\b)",
        "foreign binding": r"\bpragma\s+(?:import|export|interface|convention)\b|"
                           r"\b(?:import|export)\s*(?:=>|[,;])|\bconvention\s*=>",
        "Unchecked_Conversion": r"\bunchecked_conversion\b",
    }
    hits = [(m.start(), kind) for kind, pattern in patterns.items()
            for m in re.finditer(pattern, text, re.I)]
    for match in re.finditer(r"\bannotate\s*(?:=>\s*)?\(([^;]*?)\)", text, re.I):
        if not re.match(r"\s*gnatprove\s*,\s*(?:hide_info|unhide_info)\s*,", match[1], re.I):
            hits.append((match.start(), "Annotate (only GNATprove Hide_Info/Unhide_Info allowed)"))
    return [f"line {text.count(chr(10), 0, offset) + 1}: {kind}"
            for offset, kind in sorted(set(hits))]
