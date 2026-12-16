#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lean Cuts.lean > "$scratch/axioms.txt"
lean MergeAudit.lean >> "$scratch/axioms.txt"
diff -u evidence/axioms.txt "$scratch/axioms.txt"
python3 checks.py > "$scratch/checks.txt"
diff -u evidence/checks.txt "$scratch/checks.txt"
echo 'Lean reports and numerical summaries agree with the supplied evidence.'
tectonic -o "$scratch" Improved_Constants_for_ECDLP.tex
test -s "$scratch/Improved_Constants_for_ECDLP.pdf"
tectonic -o "$scratch" Cost_Comparison.tex
test -s "$scratch/Cost_Comparison.pdf"
echo 'The paper and standalone figure compile.'
