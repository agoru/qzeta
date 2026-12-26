"""The Lean of the Q++ sources, written again: the modules and the formed corner (modules/igusa).

    python3 lean/generate.py           writes QppModules/ (one file per module of modules/), QppModules.lean and
                                       Axioms.lean, then QppIgusa/ (one file per file of modules/igusa, in parts under
                                       10,000 lines)
    python3 lean/generate.py --check   the same, then fails if the Lean written is not the committed Lean, byte for byte

It runs from any folder; the generator runs in lean/, the root of its sources (modules/, qpp/) and of the Lake
project. It needs Python 3.12 or later and its standard library alone; it does not run Lean.
"""
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent
LINE = LEAN / "modules" / "igusa"
PREFIX = "QppIgusa"


def run(*args):
    print("+", " ".join(args), flush=True)
    return subprocess.run([sys.executable, *args], cwd=LEAN).returncode


def papers():
    """(source, Lean module) of each file of modules/igusa: its statement, its proofs, the proof of each item"""
    srcs = [LINE / "statement" / "igusa.qpp", *sorted((LINE / "proof").glob("*.qpp")), LINE / "palomar" / "solution.qpp"]
    return [(s, f"{PREFIX}.{s.stem[:1].upper()}{s.stem[1:]}") for s in srcs]


def main(argv):
    status = run("-m", "qpp.modlean", "--all")
    for src, module in papers():
        out = Path(*module.split(".")).with_suffix(".lean")
        code = run("-m", "qpp.kernel", str(src.relative_to(LEAN)), "-o", str(out), "--module", module)
        # the statement proves no row of its own: its items are proved by the file of the proof of each item
        if code and src.parent.name != "statement":
            status = 1
    if "--check" in argv:
        changed = subprocess.run(["git", "status", "--porcelain", "--", "."], cwd=LEAN, capture_output=True,
                                 text=True, check=True).stdout
        if changed:
            print(changed, end="")
            print("generate: the Lean written is not the committed Lean")
            status = 1
        else:
            print("generate: the Lean written is the committed Lean, byte for byte")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
