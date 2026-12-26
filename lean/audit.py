"""The axiom audits of the Lake project: every theorem uses no axiom other than propext, Classical.choice and Quot.sound.

    python3 audit.py WORK      (from lean/, after `lake build` and `lake build Palomar`)

Two kinds of audit:
- a file of `#print axioms` commands, each report read here: Axioms.lean (every theorem of the modules, written by the
  generator), the audits of the examples (QppExamples/*Axioms.lean), and one written in WORK for every theorem of the
  Lean of modules/igusa (QppIgusa), of the bridges of the entry (QppBridge/Igusa, QppBridge/Pencil) and of the
  Palomar entry (palomar/comparator.json);
- a file that walks every declaration of a library and fails on another axiom: QppBridge/Axioms.lean (the bridge) and
  qpp/lean/QppTests/Axioms.lean (the kernel of Q++ and its checks).
Prints one line per audit; exit status 1 if an audit fails.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent
sys.path.insert(0, str(LEAN))
from qpp import closers, modlean  # noqa: E402

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'(.+?)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.M | re.S)
WALK = re.compile(r"(\d+) declarations of [^:]+: only propext, Classical.choice, Quot.sound")


def theorems(text):
    """the full names of the theorems of a Lean text that are not private (namespace and name)"""
    spaces = [(m.start(), m.group(1)) for m in re.finditer(r"(?m)^namespace (\S+)\n", text)]
    out = []
    for name, a, b in closers.declarations(text):
        if closers.theorem(text[a:b]) and not text[a:b].startswith("private "):
            ns = next((n for at, n in reversed(spaces) if at < a), "")
            base = name.split("#")[0]
            out.append(base[len("_root_."):] if base.startswith("_root_.") else (f"{ns}.{base}" if ns else base))
    return list(dict.fromkeys(out))


def igusa_audit(work):
    """the file of `#print axioms` of QppIgusa, the bridges of the entry and the entry, written in WORK"""
    files = [(f"QppIgusa.{f.stem}", modlean.read_parts(f)) for f in sorted((LEAN / "QppIgusa").glob("*.lean"))]
    files += [(f"QppBridge.{d}.{f.stem}", f.read_text(encoding="utf-8"))
              for d in ("Igusa", "Pencil") for f in sorted((LEAN / "QppBridge" / d).glob("*.lean"))]
    names = [n for _, text in files for n in theorems(text)]
    config = json.loads((LEAN / "palomar" / "comparator.json").read_text(encoding="utf-8"))
    names += [n for n in config["theorem_names"] if n not in names]
    path = Path(work) / "IgusaAxioms.lean"
    path.write_text("".join(f"import {m}\n" for m, _ in files) + "import Solution\n\n"
                    + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
    return path


def audit(project, path):
    """the problems of one audit, and its line of report"""
    src = path.read_text(encoding="utf-8")
    out = subprocess.run(["lake", "env", "lean", str(path)], cwd=project, capture_output=True, text=True)
    text = out.stdout + out.stderr
    problems = [line for line in text.splitlines() if re.search(r":\d+:\d+: error", line)]
    if out.returncode:
        problems.append(f"lean exited with {out.returncode}")
    names = re.findall(r"^#print axioms\s+(\S+)", src, re.M)
    if names:
        reports = {n: {a.strip() for a in ax.split(",") if a.strip()} for n, ax in REPORT.findall(text)}
        for name in names:
            if name not in reports:
                problems.append(f"{name}: no report")
            elif reports[name] - ALLOWED:
                problems.append(f"{name}: depends on {', '.join(sorted(reports[name] - ALLOWED))}")
        used = sorted(set().union(*reports.values())) if reports else []
        line = f"{len(names)} theorems; axioms used: {', '.join(used) or 'none'}"
    else:
        walk = WALK.search(text)
        if not walk or walk.group(1) == "0":
            problems.append("no declaration audited")
        line = walk.group(0) if walk else "no report"
    return problems, line


def main(argv):
    if len(argv) != 1:
        print(__doc__)
        return 2
    audits = [(LEAN, LEAN / f) for f in ("Axioms.lean", "QppBridge/Axioms.lean")]
    audits += [(LEAN, f) for f in sorted((LEAN / "QppExamples").glob("*Axioms.lean"))]
    audits.append((LEAN / "qpp" / "lean", LEAN / "qpp" / "lean" / "QppTests" / "Axioms.lean"))
    audits.append((LEAN, igusa_audit(argv[0])))
    bad = 0
    for project, path in audits:
        problems, line = audit(project, path)
        shown = path.relative_to(LEAN) if path.is_relative_to(LEAN) else path.name
        print(f"axioms {shown}: {line}" + ("" if not problems else f": {len(problems)} problems"))
        for p in problems[:20]:
            print("  " + p)
        bad += len(problems)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
