#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
for item in check:checks stress:stress independent:independent restart:restart toy:toy; do
    script=$(printf '%s' "$item" | cut -d : -f 1)
    log=$(printf '%s' "$item" | cut -d : -f 2)
    python3 "$script.py" > "$temp/$log.txt"
    diff -u "$log.txt" "$temp/$log.txt"
    printf '%s passed\n' "$script"
done
here=$(pwd)
cd "${1:-.}"
lake env lean --version
lake env lean -DwarningAsError=true "$here/Arithmetic.lean"
printf '%s\n' 'Arithmetic.lean passed'
