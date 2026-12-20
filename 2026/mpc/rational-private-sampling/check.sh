#!/bin/sh
# Build a clean copy and replay both the local modules and the exported theorem dependencies.
set -eu
cd "$(dirname "$0")/Lean"
unset LEAN_PATH
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
    lake exe cache get
fi
libdirs=$(lake env printenv LEAN_PATH)
bin="$(lean --print-prefix)/bin"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
cp -R RankSampling RankSampling.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$libdirs"
modules="Tree Basic Arithmetic Padding Likelihood Design Stopping Lower Upper Construction Exact Channel Window Binary Privacy Records PrivateCost"
python3 -B - "$modules" <<'PY'
from pathlib import Path
import re, sys
mods = sys.argv[1].split()
files = [Path("RankSampling") / (m + ".lean") for m in mods] + [Path("RankSampling.lean")]
if set(files) != set(Path().rglob("*.lean")):
    raise RuntimeError("Source manifest and Lean files disagree")
seen = set()
for file in files:
    src = file.read_text()
    if re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b", src):
        raise RuntimeError(f"Unexpected declaration in {file}")
    for imp in re.findall(r"^(?:public )?import (\S+)", src, re.M):
        if not (imp == "Mathlib" or imp.startswith("Mathlib.") or imp in seen):
            raise RuntimeError(f"Unexpected dependency {imp} in {file}")
    seen.add(".".join(file.with_suffix("").parts))
PY
for name in $modules; do
    echo "Compiling RankSampling.$name"
    "$bin/lean" -DwarningAsError=true -o "RankSampling/$name.olean" "RankSampling/$name.lean"
done
"$bin/lean" -DwarningAsError=true -o RankSampling.olean RankSampling.lean > axioms.log 2>&1 ||
    { cat axioms.log; exit 1; }
cat axioms.log
python3 -B <<'PY'
from pathlib import Path
import re
names = re.findall(r"^#print axioms (\S+)$", Path("RankSampling.lean").read_text(), re.M)
lines = re.sub(r"\n +", " ", Path("axioms.log").read_text()).splitlines()
if len(names) != len(lines) or len(set(names)) != len(names) or not names:
    raise RuntimeError("Incomplete axiom report")
for name, line in zip(names, lines):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
    if not (match and match[1] == name and set(match[2].split(", ")) <=
            {"propext", "Classical.choice", "Quot.sound"}):
        raise RuntimeError(line)
Path("names").write_text("\n".join(names) + "\n")
PY
# Replay one module per process. The 4.36 macOS checker can crash
# when replaying multiple modules concurrently.
for name in $modules; do
    "$bin/leanchecker" -v "RankSampling.$name" > replay.log 2>&1 ||
        { cat replay.log; exit 1; }
    cat replay.log
    grep -Fxq "replaying RankSampling.$name" replay.log
done
"$bin/leanexport" RankSampling -- $(cat names) > proof.ndjson
"$bin/leanchecker" --from-export proof.ndjson > kernel.log 2>&1 ||
    { cat kernel.log; exit 1; }
cat kernel.log
grep -Fq 'Lean default kernel accepts the solution' kernel.log
cat > strict.json <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$bin/nanoda_bin" strict.json < proof.ndjson > nanoda.log 2>&1 ||
    { cat nanoda.log; exit 1; }
cat nanoda.log
grep -Eq '^Checked [1-9][0-9]* declarations with no errors' nanoda.log
echo 'All rank and communication proof checks passed.'
