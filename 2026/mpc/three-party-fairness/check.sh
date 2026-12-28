#!/bin/sh
# The finite checks require Python 3 and use its standard library.
set -eu
cd "$(dirname "$0")/checks"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
check_capture() {
    report=$1
    shift
    python3 -B "$@" >"$work/$report.txt"
    diff -u "$report.txt" "$work/$report.txt"
    cat "$work/$report.txt"
}
check_capture binary check.py
check_capture larger check.py --larger
check_capture randomized check.py --randomized
check_capture histories histories.py
check_capture histories-randomized histories.py --randomized
check_capture paired paired.py
check_capture two-pairs check.py --two-pairs
