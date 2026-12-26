#!/usr/bin/env bash
# The Lean of this repository, built and audited, from any folder:
#
#   bash lean/check.sh [WORK]
#
# 1. the kernel of Q++ (qpp/lean, Lean core alone) and its checks;
# 2. Mathlib from its build cache, then every library of the Lake project: the bridge, the modules, the Lean of
#    modules/igusa (QppIgusa), the bridges of the entry, the examples, and the Palomar entry (palomar/);
# 3. no `sorry` but those of the Challenge, one for each theorem of palomar/comparator.json;
# 4. the axiom audits (audit.py): only propext, Classical.choice and Quot.sound;
# 5. the kernel's checks replayed in Lean's kernel, NanoDa and con-ron (qpp/lean/QppTests/kernels.sh).
# WORK (default: a new temporary folder) keeps the logs and the generated audit. Ends with `ALL GOOD` when every step
# passes. Needs Lean 4.35.0 (lean-toolchain) on PATH and Python 3.12 or later.
set -euo pipefail
cd "$(dirname "$0")"
WORK=${1:-$(mktemp -d)}
mkdir -p "$WORK"

echo "== the kernel of Q++ and its checks"
(cd qpp/lean && lake build QppKernel QppTests) > "$WORK/kernel.log" 2>&1 || { tail -40 "$WORK/kernel.log"; exit 1; }

echo "== Mathlib from its cache, and the Lake project"
lake exe cache get > "$WORK/cache.log" 2>&1 || { tail -40 "$WORK/cache.log"; exit 1; }
lake build > "$WORK/build.log" 2>&1 || { grep -E "error" "$WORK/build.log" | head -40; exit 1; }
lake build Palomar > "$WORK/palomar.log" 2>&1 || { grep -E "error" "$WORK/palomar.log" | head -40; exit 1; }

echo "== sorry only in the Challenge"
python3 - "$WORK" <<'PYTHON'
import json, re, sys
from pathlib import Path
work = Path(sys.argv[1])
config = json.loads(Path("palomar/comparator.json").read_text())
short = {n.rsplit(".", 1)[-1] for n in config["theorem_names"]}
challenge = Path("palomar/Challenge.lean").read_text().splitlines()
stated = {k for k, line in enumerate(challenge, 1) if (m := re.match(r"^\s*theorem\s+(\S+)", line)) and m.group(1) in short}
sorry = re.compile(r"warning: (?:\S*/)?([^/\s:]+\.lean):(\d+):\d+: declaration uses [`']sorry[`']")
log = (work / "build.log").read_text() + (work / "palomar.log").read_text()
stray = [f"{f}:{l}" for f, l in sorry.findall(log) if not (f == "Challenge.lean" and int(l) in stated)]
for s in stray:
    print(f"{s}: declaration uses sorry, and is not a statement of comparator.json")
if len(stated) != len(short):
    print(f"the Challenge states {len(stated)} of the {len(short)} theorems of comparator.json")
print(f"sorry: {len(stated)} statements of the Challenge, {len(stray)} elsewhere")
sys.exit(1 if stray or len(stated) != len(short) else 0)
PYTHON

echo "== the axiom audits"
python3 audit.py "$WORK"

echo "== the kernel's checks in Lean's kernel, NanoDa and con-ron"
(cd qpp/lean
 QppTests/kernels.sh QppTests.Resultant Qpp.Tests.res_member Qpp.Tests.res_product Qpp.Tests.res_loss
 QppTests/kernels.sh QppTests.Farkas Qpp.Tests.lp_cover Qpp.Tests.box_bernstein
 QppTests/kernels.sh QppTests.Sparse Qpp.Tests.sixty Qpp.Tests.alias_square) > "$WORK/kernels.log" 2>&1 \
  || { tail -40 "$WORK/kernels.log"; exit 1; }

echo "ALL GOOD"
