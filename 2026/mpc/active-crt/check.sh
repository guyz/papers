#!/bin/sh
# Run from the source checkout or the paper's release directory.
set -eu
cd "$(dirname "$0")"
if test -d Lean; then cd Lean; fi
case "${1-}" in
  ""|--audit-only|--nanoda) ;;
  *) echo 'Usage: sh check.sh [--audit-only|--nanoda]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=4
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
lean --version
bin="$(lean --print-prefix)/bin"
lake build
lake env lean -DwarningAsError=true Audit.lean > "$work/audit" 2>&1 || { cat "$work/audit"; exit 1; }
python3 -B - "$work" <<'PY'
from pathlib import Path
import sys, re
tmp=Path(sys.argv[1])
names=re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M)
assert len(names)==len(set(names))>0
assert any(n=="CRTActive.Protocol.Experiment.security" for n in names)
assert any(n=="CRTActive.Ideal.Machine.adaptive" for n in names)
for n in ["Source.statisticalUC","Source.Participants.universal",
          "Source.Participants.privateInput","Source.Participants.noSupply","Source.adaptiveLinearUC","Source.bufferedExecution",
          "Source.Varying.statisticalUC","Source.Varying.realizedStarts","Source.PrimeSupply.supply",
          "Source.PrimeSupply.Request.existsLinear","Source.Program.realTraffic",
          "Source.Program.canonicalWord","Source.Program.serviceCapacity",
          "Source.Program.boundRoundTrip","Source.Program.zeroRoundTrip","Source.Program.allHonest","Source.Program.idealOutput",
          "Source.Program.linear","Cache.sameRun","Residues.adaptive","Authority.noEarlyPreview",
          "Population.jointDisclosure","Alignment.delivery","Population.Allocation.adaptiveStarts"]:
    assert "CRTActive.Hybrid.Wire."+n in names, n
expected=[]
for p in [Path("Core.lean"), *sorted(Path("Adaptive").glob("*.lean"))]:
    current=[]
    src=p.read_text()
    if re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom|unsafe)\b",src):
        raise SystemExit("Unexpected proof dependency in "+str(p))
    for line in src.splitlines():
        if m:=re.match(r"^namespace\s+([\w.]+)",line): current.append(m[1])
        if m:=re.match(r"^end\s+([\w.]+)",line):
            if current and m[1]==current[-1]: current.pop()
        if m:=re.match(r"^(?:@\[[^]]*\]\s*)?(?:theorem|lemma)\s+([^\s(:{]+)",line):
            expected.append(".".join(current+[m[1]]))
assert sorted(expected)==sorted(names), "Refresh Audit.lean after changing declarations"
lines=re.sub(r"\n +"," ",(tmp/"audit").read_text()).splitlines()
assert len(lines)==len(names)
for name,line in zip(names,lines):
    if line==f"'{name}' does not depend on any axioms": continue
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
    if not m or m[1]!=name or not set(m[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(line)
if Path("Axioms.txt").read_text().splitlines()!=lines: raise SystemExit("Audit differs from Axioms.txt")
(tmp/"names").write_text("\n".join(names)+"\n")
print("Checked dependencies of",len(names),"named theorems.")
PY
if test "${1-}" = "--audit-only"; then exit 0; fi
echo 'Exporting the named theorems and their dependencies.'
lake env "$bin/leanexport" Adaptive -- $(cat "$work/names") > "$work/proof.ndjson"
cat > "$work/strict.json" <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
echo 'Checking the full export with Nanoda.'
"$bin/nanoda_bin" "$work/strict.json" < "$work/proof.ndjson" > "$work/nanoda.log" 2>&1 || { tail -60 "$work/nanoda.log"; exit 1; }
grep -E '^Checked [1-9][0-9]* declarations with no errors' "$work/nanoda.log"
if test "${1-}" = "--nanoda"; then exit 0; fi
echo 'Replaying the same export with Lean from an empty environment. This step can take substantially longer.'
"$bin/leanchecker" --from-export "$work/proof.ndjson" > "$work/kernel.log" 2>&1 || { tail -60 "$work/kernel.log"; exit 1; }
grep -F 'Lean default kernel accepts the solution' "$work/kernel.log"
