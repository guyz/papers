#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d -t scan-tests)
trap 'rm -rf "$build"' EXIT
for variant in DIAGONAL POINTER ROUTED; do
    "${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra "-D$variant" check.cpp -o "$build/check"
    echo "$variant"
    "$build/check"
    if [[ "$variant" != ROUTED ]]; then "$build/check" long; fi
done
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra reuse.cpp -o "$build/reuse"
echo "REUSED TABLES"
"$build/reuse"
