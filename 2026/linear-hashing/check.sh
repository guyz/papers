#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B checks/flags.py
python3 -B checks/occupancy.py
cd Lean
unset LEAN_PATH
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_SYSROOT="$(lean --print-prefix)"
bin="$LEAN_SYSROOT/bin"
export PATH="$bin:$PATH"
"$bin/lean" --version
# MATHLIB_PACKAGES can point to a matching prebuilt Lake packages directory.
if [ -n "${MATHLIB_PACKAGES:-}" ]; then
  pkgs="$(cd "$MATHLIB_PACKAGES" && pwd)"
  python3 -B - "$pkgs" <<'PY'
import sys, json, subprocess
from pathlib import Path
for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    directory = Path(sys.argv[1]) / p["name"]
    head = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
    if head != p["rev"]:
        raise SystemExit(f"Unexpected revision in {directory}")
PY
  libs=$(printf '%s:' "$pkgs"/*/.lake/build/lib/lean)
else
  if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/MeanInequalitiesPow.olean ]; then
    lake exe cache get
  fi
  libs=$(lake env printenv LEAN_PATH)
fi
cp ./*.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$libs"
modules="Contain Moment Sparse Sampling Potential Binary Threshold Lower"
python3 -B - $modules <<'PY'
from pathlib import Path
import sys, re
modules = sys.argv[1:]
assert {f.stem for f in Path(".").glob("*.lean")} == set(modules)
names = []
for module in modules:
    text = Path(module + ".lean").read_text()
    if re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b",text):
        raise SystemExit("Unexpected declaration in " + module)
    ns, = re.findall(r"^namespace (\w+)",text,re.M)
    decls = re.findall(r"^theorem (\w+)",text,re.M)
    if not decls:
        raise SystemExit("No declarations in " + module)
    names.extend(ns+"."+name for name in decls)
if len(names) != len(set(names)):
    raise SystemExit("Duplicate declaration")
Path("names").write_text("\n".join(names)+"\n")
Path("Results.lean").write_text("".join("import "+m+"\n" for m in modules))
Path("Audit.lean").write_text("import Results\n"+"".join("#print axioms "+n+"\n" for n in names))
PY
for mod in $modules Results
do
  echo "Checking $mod"
  "$bin/lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
"$bin/lean" -DwarningAsError=true Audit.lean > audit.log 2>&1 || { cat audit.log; exit 1; }
python3 -B - <<'PY'
import re
from pathlib import Path
names = Path("names").read_text().split()
lines = re.sub(r"\n +", " ", Path("audit.log").read_text()).splitlines()
allowed = {"propext","Classical.choice","Quot.sound"}
if len(lines) != len(names):
    raise SystemExit(lines)
for name, line in zip(names,lines):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
    if not match or match[1] != name or not set(match[2].split(", ")) <= allowed:
        raise SystemExit(line)
print(f"Checked dependencies of {len(names)} named theorems.")
PY
for mod in $modules
do
  "$bin/leanchecker" -v "$mod" > replay.log 2>&1 || { cat replay.log; exit 1; }
  grep -Fx "replaying $mod" replay.log
done
"$bin/leanexport" Results -- $(cat names) > proof.ndjson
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
