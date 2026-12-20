#!/bin/sh
# Recompile from source outside Lake's project cache. Replay each proof module
# and check the selected theorems with their dependencies in both kernels.
set -eu
cd "$(dirname "$0")/Lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
unset LEAN_PATH
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Topology/Algebra/Module/FiniteDimension.olean ]; then
    lake exe cache get
fi
libs=$(lake env printenv LEAN_PATH)
bin="$(lean --print-prefix)/bin"
cp -R StatisticalRounds StatisticalRounds.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$libs"
cat > names <<'THEOREMS'
StatisticalRounds.finite_conic_sum
StatisticalRounds.sparse_sum
StatisticalRounds.sparse_slots
StatisticalRounds.sparse_branch
StatisticalRounds.leaf_scale
StatisticalRounds.Tree.scale
StatisticalRounds.bound_eq
StatisticalRounds.Tree.compress
StatisticalRounds.compression_iff
StatisticalRounds.fixed_compact
StatisticalRounds.realized_compact
StatisticalRounds.minimum_on_closed
StatisticalRounds.correct_closed
StatisticalRounds.minimum_error
StatisticalRounds.Discrete.tv_project
StatisticalRounds.Discrete.tv_extend
StatisticalRounds.Discrete.rectangle_mass
StatisticalRounds.Discrete.recover
StatisticalRounds.Discrete.lift_exact
StatisticalRounds.Discrete.simulation_iff
StatisticalRounds.FairBit.tv_eq
StatisticalRounds.FairBit.lower
StatisticalRounds.FairBit.attains
StatisticalRounds.Encoding.magnitude_iff
StatisticalRounds.Encoding.terminal_iff
StatisticalRounds.Encoding.branch_iff
StatisticalRounds.Encoding.encode_correct
StatisticalRounds.Encoding.query_iff
StatisticalRounds.Encoding.message_query_iff
StatisticalRounds.Encoding.bit_query_iff
StatisticalRounds.shortBound_eq
StatisticalRounds.Tree.compress_errors
StatisticalRounds.error_query_iff
StatisticalRounds.least_threshold
StatisticalRounds.algebraic_least
StatisticalRounds.algebraic_threshold
THEOREMS
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
import re

for f in sorted(Path(".").rglob("*.lean")):
    s = f.read_text()
    if re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b", s):
        raise SystemExit(f"Unexpected declaration or tactic in {f}")
    print(sha256(f.read_bytes()).hexdigest(), f)

names = Path("names").read_text().split()
if not names or len(names) != len(set(names)):
    raise SystemExit("Empty or duplicate theorem names")
Path("Audit.lean").write_text("import StatisticalRounds\n" +
    "".join(f"#print axioms {name}\n" for name in names))
PY
for mod in StatisticalRounds/Core StatisticalRounds/Encoding StatisticalRounds/Consequences StatisticalRounds
do
    "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
"$bin/lean" -DwarningAsError=true Audit.lean > audit.log 2>&1 || { cat audit.log; exit 1; }
python3 -B - <<'PY'
import re
from pathlib import Path

names = Path("names").read_text().split()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = re.sub(r"\n +", " ", Path("audit.log").read_text()).splitlines()
if len(lines) != len(names):
    raise SystemExit(lines)
for line, name in zip(lines, names):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
    if not match or match[1] != name or not set(match[2].split(", ")) <= allowed:
        raise SystemExit(line)
print(f"Checked dependencies of {len(names)} named theorems.")
PY
for mod in StatisticalRounds.Core StatisticalRounds.Encoding StatisticalRounds.Consequences
do
    "$bin/leanchecker" -v "$mod" > replay.log 2>&1 || { cat replay.log; exit 1; }
    grep -Fx "replaying $mod" replay.log
done
"$bin/leanexport" StatisticalRounds -- $(cat names) > proof.ndjson
"$bin/leanchecker" --from-export proof.ndjson > kernel.log 2>&1 || { cat kernel.log; exit 1; }
grep -F 'Lean default kernel accepts the solution' kernel.log
cat > strict.json <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$bin/nanoda_bin" strict.json < proof.ndjson > nanoda.log 2>&1 || { cat nanoda.log; exit 1; }
grep -E '^Checked [1-9][0-9]* declarations with no errors' nanoda.log
echo 'All checks passed.'
