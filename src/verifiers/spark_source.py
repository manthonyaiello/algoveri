"""Assemble SPARK answers and check source constructs outside proof coverage."""

import re


SLOTS = ("helpers", "proofs", "code")
TAG = re.compile(r"^[ \t]*--[ \t]*<(/?\w+)>[ \t]*$", re.M)


def mask_ada(source):
    """Blank comments, strings and character literals while preserving offsets."""
    reserved = set("abort abs abstract accept access aliased all and array at begin body case "
                   "constant declare delay delta digits do else elsif end entry exception exit "
                   "for function generic goto if in interface is limited loop mod new not null "
                   "of or others out overriding package parallel pragma private procedure protected "
                   "raise range record rem renames requeue return reverse select separate some "
                   "subtype synchronized tagged task terminate then type until use when while with xor".split())
    token = re.compile(r'--[^\n]*|"(?:[^"\n]|"")*"|\w+|\s+|.', re.S)
    masked, offset, prefix = [], 0, False
    while offset < len(source):
        if (not prefix and source[offset] == "'" and offset + 2 < len(source)
                and source[offset + 2] == "'" and source[offset + 1] != "\n"):
            masked.append("   ")
            offset += 3
            prefix = True
            continue
        value = token.match(source, offset)[0]
        if value.startswith(("--", '"')):
            masked.append(re.sub(r"[^\n]", " ", value))
            if value.startswith('"'):
                prefix = True
        else:
            masked.append(value)
            if not value.isspace():
                prefix = (value[0].isalnum() and value.lower() not in reserved) or value.lower() in {")", "]", "all"}
        offset += len(value)
    return "".join(masked)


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
    if mask_ada(outside).strip():
        raise ValueError("Return only the tagged helpers, proofs and code sections. "
                         "Put declarations and nested packages inside those sections. "
                         "Context clauses and separate compilation units are forbidden.")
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
        "suppressed checks": r"\bpragma\s+(?:suppress|suppress_all|assertion_policy|check_policy)\b|"
                             r"\b(?:suppress|suppress_all|assertion_policy|check_policy)\s*=>",
        "suppressed warnings": r"\bpragma\s+(?:unreferenced|unmodified|unused)\b|"
                               r"\b(?:unreferenced|unmodified|unused)\s*(?:=>|[,;])|"
                               r"\bwarnings\s*(?:=>\s*off\b|\([^;]*\boff\b)",
        "proof policy": r"\bpragma\s+(?:overflow_mode|assume_no_invalid_values|restrictions|"
                        r"unsuppress|initialize_scalars|address)\b|"
                        r"\b(?:overflow_mode|assume_no_invalid_values|restrictions|unsuppress|"
                        r"initialize_scalars|address)\s*(?:=>|[,;])|\bfor\b[^;]*'\s*address\s+use\b",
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
