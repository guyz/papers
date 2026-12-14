#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
export LEAN_PATH="$work"
lean --version
check_module () {
    lean -DwarningAsError=true -o "$work/$1.olean" "$1.lean" >"$work/$1.log" 2>&1 ||
       { cat "$work/$1.log"; exit 1; }
    cat "$work/$1.log"
    if grep -E 'sorryAx|ofReduceBool|ofReduceNat|native_decide|_native\.' "$work/$1.log" > /dev/null; then
        echo "Unexpected axiom in $1" >&2
        exit 1
    fi
}
set -- Ordered Majority Short Pass Intervals Privacy Contraction Lookup Decode Budget Cutoff Review
for module in "$@"
do
    check_module "$module"
done
# Check the transitive proof dependencies, including the parts of Std
# actually used by the listed declarations. Do not export the whole library.
tools="$(lean --print-prefix)/bin"
"$tools/leanchecker" -v "$@"
# These files declare each named theorem at the start of a line.
# Gather every such name, including helper proofs with no print command.
awk '
  /^namespace / {ns[++depth]=$2}
  /^end / {if (ns[depth]!=$2) exit 1; depth--}
  /^theorem / {for (i=1; i<=depth; ++i) printf "%s.", ns[i]; print $2}
  END {if (depth!=0) exit 1}
' ./*.lean > "$work/names"
test -s "$work/names"
printf 'Exporting %s named theorems and their dependencies.\n' "$(awk 'END {print NR}' "$work/names")"
set -- "$@" -- $(cat "$work/names")
"$tools/leanexport" "$@" > "$work/proofs.ndjson"
"$tools/leanchecker" --from-export "$work/proofs.ndjson"
cat > "$work/strict.json" <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$tools/nanoda_bin" "$work/strict.json" < "$work/proofs.ndjson"
python3 -B -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
python3 -B verify.py
python3 -B row_check.py
python3 -B protocol_check.py
python3 -B review/checks.py
python3 -B review/checks_mutation.py
python3 -B review/compare_words.py
python3 -B review/checks_local.py
python3 -B review/frozen_slots.py
python3 -B review/checks_row.py
