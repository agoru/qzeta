"""The checks of the Q++ sources and of their fixtures, in exact arithmetic: run from any folder.

    python3 tests/run.py

1. the module sources: the modules they use, their vocabulary, the keys of their rows, no hole in a statement or a proof,
   and the closed list of primitives (python3 -m qpp.modules check);
2. the fixtures of every module M on its rows (python3 -m qpp.modfix M): tests/fixtures/M holds exact rational data for
   the rows of lean/modules/M/M.qpp, each with its expected verdict, and every `fix` line of the module names one.

Each check runs in lean/, the root of the generator. The run ends by printing `ALL True` when every check passes, and
`ALL False` otherwise. It needs Python 3.12 or later and its standard library alone.
"""
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"


def check(label, *args):
    print(f"== {label}", flush=True)
    code = subprocess.run([sys.executable, *args], cwd=LEAN).returncode
    print(f"{label}: {'True' if code == 0 else 'False'}", flush=True)
    return code == 0


def main():
    results = [check("the module sources", "-m", "qpp.modules", "check")]
    for d in sorted((LEAN / "modules").iterdir()):
        if (d / f"{d.name}.qpp").is_file():
            results.append(check(f"the fixtures of {d.name}", "-m", "qpp.modfix", d.name))
    print(f"{sum(results)} of {len(results)} checks pass")
    print("ALL True" if all(results) else "ALL False")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
