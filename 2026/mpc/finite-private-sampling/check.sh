#!/bin/sh
# Build the manuscript's proof file in a new directory, replay it, then
# export the headline theorems with all their dependencies for two kernels.
set -eu
cd "$(dirname "$0")"
python3 -B -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
python3 -B tests.py
source_dir=$PWD
cd Lean
mod=FiniteSampling
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
unset LEAN_PATH
export LEAN_NUM_THREADS
: "${LEAN_NUM_THREADS:=4}"
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
    lake exe cache get
fi
libs=$(lake env printenv LEAN_PATH)
bin="$(lean --print-prefix)/bin"
cp "$mod.lean" "$work/"
cd "$work"
export LEAN_PATH="$work:$libs"
python3 -B - "$mod" <<'PY'
from pathlib import Path
from hashlib import sha256
import re, sys
f = Path(sys.argv[1] + ".lean")
s = f.read_text()
assert re.findall(r"^import (.*)", s, re.M) == ["Mathlib"]
assert not re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b", s)
print(sha256(f.read_bytes()).hexdigest(), f)
PY
"$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" > build.log 2>&1 ||
    { cat build.log; exit 1; }
cat build.log
python3 -B - "$mod" <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1] + ".lean").read_text()
names = re.findall(r"^#print axioms (\S+)$", s, re.M)
assert len(names) == len(set(names)) == 40
required = {"propext", "Classical.choice", "Quot.sound"}
lines = re.sub(r"\n +", " ", Path("build.log").read_text()).splitlines()
assert len(lines) == len(names), (len(lines), len(names))
for line, name in zip(lines, names):
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
    if line == f"'{name}' does not depend on any axioms":
        continue
    assert match and match[1] == name and set(match[2].split(", ")) <= required, line
Path("names").write_text("\n".join(names) + "\n")
PY
"$bin/leanchecker" -v "$mod" > replay.log 2>&1 || { cat replay.log; exit 1; }
cat replay.log
grep -Fxq "replaying $mod" replay.log
set -- "$work/upstream" --jobs 5
if [ -n "${PCP4_SOURCE:-}" ]; then set -- "$@" --pcp4 "$PCP4_SOURCE"; fi
if [ -n "${PCP5_SOURCE:-}" ]; then set -- "$@" --pcp5 "$PCP5_SOURCE"; fi
LEAN_BIN="$bin/lean" python3 -B "$source_dir/external/replay.py" "$@"
export LEAN_PATH="$work/upstream/lib:$LEAN_PATH"
cp "$source_dir/external/Unconditional.lean" .
"$bin/lean" -DwarningAsError=true -o Unconditional.olean Unconditional.lean >end.log 2>&1 ||
    { cat end.log; exit 1; }
cat end.log
grep -Fq "'finite_private_sampling_undecidable' depends on axioms:" end.log
"$bin/leanchecker" -v Source
"$bin/leanchecker" -v Unconditional
echo "Exporting 40 selected declarations and the unconditional endpoint with transitive dependencies."
set -- Unconditional -- $(cat names) finite_private_sampling_undecidable
"$bin/leanexport" "$@" > proof.ndjson
"$bin/leanchecker" --from-export proof.ndjson > leancheck.log 2>&1 ||
    { cat leancheck.log; exit 1; }
cat leancheck.log
grep -Fq 'Lean default kernel accepts the solution' leancheck.log
cat > strict.json <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$bin/nanoda_bin" strict.json < proof.ndjson > nanoda.log 2>&1 ||
    { cat nanoda.log; exit 1; }
cat nanoda.log
grep -Eq '^Checked [1-9][0-9]* declarations with no errors' nanoda.log
echo "All checks for $mod passed."
