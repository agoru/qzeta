"""The closer chains `first | a | b | ...` of a generated Lean file, each written as its first alternative.

The generator (qpp/kernel.py) writes a step that it decides by a rule as the first alternative of a chain, and after it
the tactics that a source outside the library may need. Lean would try them in order until one closes the goal, a
search at build time. In the Lean of the library no chain is left: each is written as its first alternative alone
(cut), and a step that no rule gives is refused by the generator (by_rules). A hedge `try t` is the chain
`first | t | skip` that Lean defines it as, and is written as t, a rewriting so that it changes nothing where it has
nothing to rewrite (total). The statements do not change; only the proof text does.

declarations and theorem read a generated file by its declarations (qpp/modlean.py cuts it in parts at them, and
audit.py lists its theorems).
"""
import re

OPEN, CLOSE = "([{\u27e8", ")]}\u27e9"
FIRST = re.compile(r"(?<![\w.'\u2080-\u2089!?])first(?=\s*\|(?![|>]))")
DECL = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|public|partial|unsafe|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|example|opaque|axiom|class)\b"
                  r"(?:\s+([^\s:({\[]+))?", re.M)
THEOREM = re.compile(r"(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|public|nonrec)\s+)*(?:theorem|lemma)\b")


class Chain:
    """a chain `first | ...`: its alternatives, each a list of parts (text and nested chains), and the text around
    each alternative (the separator before it, with its `|`, and the blank after it)"""

    def __init__(self):
        self.seps, self.alts, self.trails = [], [], []

    def render(self):
        return "first" + "".join(s + render(a) + t for s, a, t in zip(self.seps, self.alts, self.trails))


def render(parts):
    return "".join(p if isinstance(p, str) else p.render() for p in parts)


def skip_comment(s, i):
    """the end of a comment or a string that starts at i, or i"""
    if s.startswith("--", i):
        j = s.find("\n", i)
        return len(s) if j < 0 else j
    if s.startswith("/-", i):
        depth, j = 0, i
        while j < len(s):
            if s.startswith("/-", j):
                depth, j = depth + 1, j + 2
            elif s.startswith("-/", j):
                depth, j = depth - 1, j + 2
                if depth == 0:
                    return j
            else:
                j += 1
        return len(s)
    if s[i] == '"':
        j = i + 1
        while j < len(s) and s[j] != '"':
            j += 2 if s[j] == "\\" else 1
        return j + 1
    return i


def parse(s, i=0, in_chain=False, col=0):
    """the parts of s from i: text, and the chains in it, up to the end of s, or (in an alternative of a chain) up to
    the `|` of the next alternative, the end of the line that does not go on with one (a line that starts with `|` at
    the column col of the first `|` of the chain or further right, as Lean reads `first`), or a closing bracket that
    closes nothing opened here; returns (parts, end)"""
    parts, start, depth, j = [], i, 0, i
    while j < len(s):
        k = skip_comment(s, j)
        if k != j:
            j = k
            continue
        c = s[j]
        m = FIRST.match(s, j) if c == "f" else None
        if m:
            parts.append(s[start:j])
            chain, j = parse_chain(s, m.end())
            parts.append(chain)
            start = j
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            if depth == 0 and in_chain:
                break
            depth = max(depth - 1, 0)
        elif in_chain and depth == 0:
            if c == "|" and s[j + 1:j + 2] not in ("|", ">") and s[j - 1:j] not in ("<", "|"):
                break
            if c == "\n":
                more = re.match(r"([ \t]*)\|(?![|>])", s[j + 1:j + 1 + 4096])
                if not more or len(more.group(1)) < col:
                    break
        j += 1
    parts.append(s[start:j])
    return [p for p in parts if not isinstance(p, str) or p], j


TRY = re.compile(r"(?<![\w.'\u2080-\u2089!?])try(?=[ \t]+\S)")


def try_chains(s):
    """s with each `try t` written as the chain `(first | t | skip)`, which it is (Lean defines try so), so that it is
    cut like any other chain. Its extent is that of an alternative of a chain: up to a `|` of the chain it is in, the
    end of its line, or a closing bracket that closes nothing opened in it, as Lean reads the tactic sequence after
    `try`"""
    out, start, j = [], 0, 0
    while j < len(s):
        k = skip_comment(s, j)
        if k != j:
            j = k
            continue
        m = TRY.match(s, j) if s[j] == "t" else None
        if m:
            lead = re.compile(r"[ \t]*").match(s, m.end()).end()
            _, end = parse(s, lead, in_chain=True, col=1 << 30)
            body = s[lead:end].rstrip(" \t")
            out += [s[start:j], f"(first | {try_chains(body)} | skip)", s[lead + len(body):end]]
            j = start = end
            continue
        j += 1
    out.append(s[start:])
    return "".join(out)


def parse_chain(s, i):
    """the chain whose word `first` ends at i; returns (chain, end)"""
    chain, j, col = Chain(), i, None
    while True:
        m = re.compile(r"\s*\|(?![|>])").match(s, j)
        if not m:
            break
        sep_end = m.end()
        if col is None:
            col = sep_end - 1 - (s.rfind("\n", 0, sep_end - 1) + 1)
        lead = re.compile(r"[ \t]*").match(s, sep_end).end()
        body, k = parse(s, lead, in_chain=True, col=col)
        text = render(body)
        trail = len(text) - len(text.rstrip(" \t"))
        if trail:
            # the blank before the next `|` belongs to the separator, not to the alternative
            last = body[-1]
            if isinstance(last, str):
                body[-1] = last[:len(last) - trail]
                body = [p for p in body if not isinstance(p, str) or p]
            else:
                trail = 0
        chain.seps.append(s[j:lead])
        chain.alts.append(body)
        chain.trails.append(s[k - trail:k] if trail else "")
        j = k
        if k >= len(s) or s[k] != "|":
            break
    if not chain.alts:
        raise ValueError(f"qpp.closers: no alternative after `first` at {i}")
    return chain, j


def declarations(s):
    """(name, start, end) of each declaration of a Lean text, from its header to the next one"""
    heads = [(m.start(), m.group(1) or f"_{m.start()}") for m in DECL.finditer(s)]
    names = {}
    out = []
    for (a, name), (b, _) in zip(heads, heads[1:] + [(len(s), None)]):
        n = names[name] = names.get(name, 0) + 1
        out.append((name if n == 1 else f"{name}#{n}", a, b))
    return out


def theorem(text):
    """whether a declaration is a theorem"""
    return THEOREM.match(text) is not None


def by_rules(module):
    """whether the Lean of module is written by the rules of the generator alone: a module of the library (the examples
    exercise every alternative that the generator writes)"""
    return module.startswith(("QppModules.", "QppIgusa."))


def cut(text):
    """the text of a generated file with each chain written as its first alternative, the step that the rules of the
    generator decide from the Q++ alone, and no other tried"""
    parts, _ = parse(try_chains(text))
    return first_only(parts)


def is_try(chain):
    """whether a chain is a try written as a chain, `first | t | skip` (try_chains)"""
    return len(chain.alts) == 2 and render(chain.alts[1]).strip() == "skip"


def first_only(parts):
    """the text of parts with each chain written as its first alternative alone"""
    out = ""
    for k, p in enumerate(parts):
        if isinstance(p, str):
            out += p
            continue
        raw = first_only(p.alts[0])
        alt = total(raw.strip()) if is_try(p) else raw.strip()
        line = out[out.rfind("\n") + 1:]
        after = parts[k + 1] if k + 1 < len(parts) else ""
        if re.fullmatch(r"[ \u00b7]*", line) and isinstance(after, str) and re.match(r"[ \t]*(\n|\Z)", after):
            # a step on a line of its own
            sep = p.seps[0].rsplit("\n", 1)
            col = len(sep[1]) + len(raw) - len(raw.lstrip()) if len(sep) == 2 else None
            out += laid(alt, col, len(line))
        else:
            out += alt if alt.startswith("(") and closes(alt) else f"({alt})"
    return out


def laid(alt, col, at):
    """the tactics alt, which stood at the column col of their file (None: the column of their second line), at the
    column at, without the parentheses around them"""
    while alt.startswith("(") and closes(alt) and not (typed(alt[1:-1])):
        inner = alt[1:-1]
        col = None if col is None else col + 1 + len(inner) - len(inner.lstrip())
        alt = inner.strip()
    head, *rest = alt.split("\n")
    if not rest:
        return alt
    pads = [len(x) - len(x.lstrip()) for x in rest if x.strip()]
    if col is None or min(pads) < col:
        col = min(pads)
    return "\n".join([head] + [" " * (at + len(x) - len(x.lstrip()) - col) + x.lstrip() if x.strip() else x
                               for x in rest])


def typed(text):
    """whether text is a term with its type, `t : T`, whose parentheses are its own"""
    depth = 0
    for i, ch in enumerate(text):
        depth += {"(": 1, "[": 1, "{": 1, "\u27e8": 1, ")": -1, "]": -1, "}": -1, "\u27e9": -1}.get(ch, 0)
        if ch == ":" and depth == 0 and text[i + 1:i + 2] != "=" and "\n" not in text and " by " not in text:
            return True
    return False


def total(t):
    """a rewriting that a try hedges, written so that it changes nothing where it has nothing to rewrite (simp fails
    there; push_cast does not); any other tactic as it is"""
    return re.sub(r"\A(d?simp)\b(?! \(failIfUnchanged)", r"\1 (failIfUnchanged := false)", t)


def closes(text):
    """whether text is one group (...) with nothing after its closing parenthesis"""
    depth = 0
    for i, ch in enumerate(text):
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth == 0:
            return i == len(text) - 1
    return False
