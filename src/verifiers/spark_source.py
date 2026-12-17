"""Assemble SPARK answers and check source constructs outside proof coverage."""

import re


SLOTS = ("helpers", "proofs", "code")
CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f\u2028\u2029]")
TAG = re.compile(r"^[ \t]*--[ \t]*<(/?\w+)>[ \t]*$", re.M)


def mask_ada(source):
    """Blank comments, strings and character literals while preserving offsets."""
    reserved = set("abort abs abstract accept access aliased all and array at begin body case "
                   "constant declare delay delta digits do else elsif end entry exception exit "
                   "for function generic goto if in interface is limited loop mod new not null "
                   "of or others out overriding package parallel pragma private procedure protected "
                   "raise range record rem renames requeue return reverse select separate some "
                   "subtype synchronized tagged task terminate then type until use when while with xor".split())
    token = re.compile(r'--[^\n]*|"(?:[^"\n]|"")*"|%(?:[^%\n]|%%)*%|\w+|\s+|.', re.S)
    masked, offset, prefix = [], 0, False
    while offset < len(source):
        if (not prefix and source[offset] == "'" and offset + 2 < len(source)
                and source[offset + 2] == "'" and source[offset + 1] != "\n"):
            masked.append("   ")
            offset += 3
            prefix = True
            continue
        value = token.match(source, offset)[0]
        if value.startswith(("--", '"', "%")):
            masked.append(re.sub(r"[^\n]", " ", value))
            if not value.startswith("--"):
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
    """Reject hidden lines, context clauses and subunits in an editable fragment."""
    control = CONTROL.search(source)
    if control:
        raise ValueError(f"Control character U+{ord(control[0]):04X} forbidden on line "
                         f"{source.count(chr(10), 0, control.start())} of its block; "
                         "use newlines, spaces and tabs.")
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
    answer = answer.replace("\r\n", "\n")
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


def aspect_sites(text):
    """Yield aspect names and values while respecting expression delimiters."""
    tokens = list(re.finditer(r"\w+|=>|[^\s]", text))
    stack = []
    for index, token in enumerate(tokens):
        word = token[0].lower()
        if word in {"(", "["}:
            stack.append(index)
        elif word in {")", "]"} and stack:
            stack.pop()
        if word != "with":
            continue
        if stack and not any(t[0].lower() in {"declare", ":", ";"}
                             for t in tokens[stack[-1] + 1:index]):
            continue
        cursor = index + 1
        while cursor + 1 < len(tokens):
            name, after = tokens[cursor], cursor + 1
            if after + 1 < len(tokens) and tokens[after][0] == "'" and tokens[after + 1][0].lower() == "class":
                after += 2
            if after >= len(tokens):
                break
            following = tokens[after][0].lower()
            if not re.fullmatch(r"\w+", name[0]) or following not in {"=>", ",", ";", "is", "begin", ")", "]"}:
                break
            end, depth = after, 0
            if following == "=>":
                end += 1
                while end < len(tokens):
                    value = tokens[end][0].lower()
                    if not depth and value in {",", ";", "is", "begin", ")", "]"}:
                        break
                    if value in {"(", "["}:
                        depth += 1
                    elif value in {")", "]"}:
                        depth -= 1
                    end += 1
            value_start = tokens[after].end() if following == "=>" else tokens[after - 1].end()
            value_end = tokens[end].start() if end < len(tokens) else len(text)
            yield name[0], name.start(), text[value_start:value_end]
            if end >= len(tokens) or tokens[end][0] != ",":
                break
            cursor = end + 1


# Any other pragma could attach a property to a fixed declaration, such as a
# predicate that excludes values the contract covers.
PRAGMAS = {"assert", "assert_and_cut", "loop_invariant", "loop_variant", "annotate",
           "unevaluated_use_of_old", "inline", "spark_mode", "warnings"}


def source_errors(source, *, opaque_elements=False):
    """Return construct names and source lines for proof bypasses in Ada text."""
    text = mask_ada(source)
    forbidden = {name.lower(): name for name in (
        "Assume", "Suppress", "Suppress_All", "Assertion_Policy", "Check_Policy",
        "Unreferenced", "Unmodified", "Unused", "Overflow_Mode", "Assume_No_Invalid_Values",
        "Restrictions", "Unsuppress", "Initialize_Scalars", "Address", "Import", "Export",
        "Interface", "Convention", "Rename_Pragma")}
    # GNATprove assumes that a volatile read returns a value of its type and
    # that iteration through an Iterable aspect ends.
    forbidden.update({name.lower(): name for name in (
        "Iterable", "Volatile", "Volatile_Components", "Volatile_Full_Access", "Atomic",
        "Atomic_Components", "Async_Readers", "Async_Writers", "Effective_Reads",
        "Effective_Writes")})
    if opaque_elements:
        forbidden.update({name.lower(): name for name in (
            "Size", "Object_Size", "Value_Size", "Alignment", "Component_Size",
            "Storage_Size", "Storage_Pool", "Simple_Storage_Pool", "Stream_Size",
            "Bit_Order", "Scalar_Storage_Order", "Pack", "Independent", "Independent_Components",
            "Unchecked_Union")})
    sites = []
    for match in re.finditer(r"\bpragma\s+(\w+)\b", text, re.I):
        end = text.find(";", match.end())
        sites.append((match[1], match.start(), text[match.end():end if end >= 0 else len(text)]))
    hits = [(offset, "Pragma forbidden: " + name) for name, offset, _ in sites
            if name.lower() not in PRAGMAS | forbidden.keys()]
    sites.extend(aspect_sites(text))
    for match in re.finditer(r"\bfunction\b", text, re.I):
        operator = re.match(r'''(?:\s|--[^\n]*\n)*(["%][^"%\n]*["%])''', source[match.end():])
        if operator:
            hits.append((match.start(), "Operator declaration forbidden: function " + operator[1]))
    # A call through an access value can reach a body before its elaboration
    # without a warning.
    for match in re.finditer(r"'\s*((?:unchecked_|unrestricted_)?access)\b", text, re.I):
        hits.append((match.start(), "Attribute forbidden: " + match[1]))
    if opaque_elements:
        attributes = {"old", "result", "loop_entry", "first", "last", "range", "length",
                      "pos", "val", "succ", "pred", "min", "max", "base", "update",
                      "mod", "modulus"}
        for match in re.finditer(r"'\s*(\w+)", text):
            if match[1].lower() not in attributes:
                hits.append((match.start(), "Attribute forbidden in generic answers: " + match[1]))
    for name, offset, value in sites:
        name = name.lower()
        if name in forbidden:
            hits.append((offset, forbidden[name]))
        elif name in {"spark_mode", "warnings"} and re.search(r"\boff\b", value, re.I):
            hits.append((offset, "SPARK_Mode Off" if name == "spark_mode" else "Warnings Off"))
        elif name == "annotate" and not re.match(
                r"\s*\(\s*gnatprove\s*,\s*(?:hide_info|unhide_info)\s*,", value, re.I):
            hits.append((offset, "Annotate (only GNATprove Hide_Info/Unhide_Info allowed)"))
    for kind, pattern in (
            ("Address clause", r"\bfor\s+[\w.]+(?:\s*\([^;]*\))?\s*'\s*address\s+use\b"),
            ("Unchecked_Conversion", r"\bunchecked_conversion\b")):
        hits.extend((m.start(), kind) for m in re.finditer(pattern, text, re.I))
    return [f"line {text.count(chr(10), 0, offset) + 1}: {kind}"
            for offset, kind in sorted(set(hits))]
