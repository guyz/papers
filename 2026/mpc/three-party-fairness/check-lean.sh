#!/bin/sh
# With a prebuilt Mathlib cache, compile the eight local lemmas.
set -eu
cd "$(dirname "$0")/Lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
if [ -z "${LEAN_PATH:-}" ]; then
    LEAN_PATH=$(lake env printenv LEAN_PATH)
    export LEAN_PATH
fi
lean --version
lean -DwarningAsError=true -o "$work/FairStops.olean" FairStops.lean >"$work/report.txt" 2>&1 ||
    { cat "$work/report.txt"; exit 1; }
cat "$work/report.txt"
python3 -B - "$work/report.txt" <<'PY'
from pathlib import Path
from sys import argv
import re
names = {"joint", "individual", "recovery", "terminal_one", "cut_test",
         "proper_subset", "remove", "transpose_projection"}
reports = re.findall(r"'FairStops\.(\w+)' depends on axioms: \[([^\]]*)\]",
                     Path(argv[1]).read_text())
if {name for name,_ in reports} != names:
    raise RuntimeError("A theorem report is missing")
for name, axioms in reports:
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError((name, axioms))
PY
