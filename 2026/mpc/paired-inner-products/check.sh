#!/bin/sh
# Compile the formalization with the pinned Lean and Mathlib.
set -eu
cd "$(dirname "$0")"
python3 -B tests.py
cd Lean
project="$PWD"
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT HUP INT TERM
unset LEAN_PATH
# A local checkout with the same locked dependencies can save a download.
mathlib_project=${MATHLIB_PROJECT:-"$project"}
python3 -B - "$mathlib_project" <<'PY'
from pathlib import Path
import json, sys
p = Path(sys.argv[1])
assert (p / 'lean-toolchain').read_text() == Path('lean-toolchain').read_text()
def locked(dirpath):
    entries = json.loads((dirpath / "lake-manifest.json").read_text())["packages"]
    return {x["name"]: x["rev"] for x in entries}
assert locked(p) == locked(Path.cwd()), "Use the supplied Mathlib lockfile"
PY
cd "$mathlib_project"
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
    lake exe cache get
fi
libs=$(lake env printenv LEAN_PATH)
compiler="$(lean --print-prefix)/bin"
cp "$project"/*.lean "$tmpdir/"
cd "$tmpdir"
export LEAN_PATH="$tmpdir:$libs"
modules="VariablePacking Adaptive Simulator Batch Bundled Oracle Masks"
for module in $modules; do
  "$compiler/lean" -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" 2>&1 ||
    { cat "$module.log"; exit 1; }
  cat "$module.log"
done
python3 -B - $modules <<'PY'
from pathlib import Path
import re, sys
total = 0
mods = sys.argv[1:]
assert set(mods) == {p.stem for p in Path('.').glob('*.lean')}
for module in mods:
    source = Path(module + '.lean').read_text()
    assert not re.search(r'\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b', source)
    names = re.findall(r'^#print axioms (\S+)$', source, re.M)
    lines = re.sub(r'\n +', ' ', Path(module + '.log').read_text()).splitlines()
    assert len(lines) == len(names) > 0, (module, lines)
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        assert m and m[1] == name and set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'}, line
    total += len(lines)
assert total == 38
labels = [n for m in mods for n in re.findall(r'^#print axioms (\S+)$', Path(m+'.lean').read_text(), re.M)]
assert total == len(set(labels))
Path("names").write_text("\n".join(labels)+"\n")
print(f'Checked dependencies for {total} declarations in {len(mods)} modules.')
PY
for module in $modules; do
  "$compiler/leanchecker" -v "$module" > replay.log 2>&1 || { cat replay.log; exit 1; }
  cat replay.log
  grep -Fxq "replaying $module" replay.log
done
printf 'import Oracle\nimport Masks\n' > ReleaseProofs.lean
"$compiler/lean" -DwarningAsError=true -o ReleaseProofs.olean ReleaseProofs.lean
"$compiler/leanexport" ReleaseProofs -- $(cat names) > proof.ndjson
"$compiler/leanchecker" --from-export proof.ndjson > kernel.log 2>&1 || { cat kernel.log; exit 1; }
grep -F 'Lean default kernel accepts the solution' kernel.log
cat > strict.json <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$compiler/nanoda_bin" strict.json < proof.ndjson > nanoda.log 2>&1 || { cat nanoda.log; exit 1; }
grep -E '^Checked [1-9][0-9]* declarations with no errors' nanoda.log
echo 'All checks passed.'
