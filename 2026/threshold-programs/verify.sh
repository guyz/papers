#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d -t threshold-proofs)
trap 'rm -rf "$build"' EXIT
(
    cd Lean
    lean --version
    lean -o "$build/Anchors.olean" Anchors.lean
    LEAN_PATH="$build" lean Cells.lean
    lean Transfers.lean
    echo "Lean checks passed"
)
(
    cd code
    "${CXX:-c++}" -std=c++20 -Wall -Wextra -O3 cells.cpp -o "$build/cells"
    "$build/cells"
    ./check.sh
    python3 -B extension_tests.py
    python3 -B conserved_tests.py
)
