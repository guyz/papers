#!/bin/bash
set -eu
cd "$(dirname "$0")"
out=${1:-build}
mkdir -p "$out"
brew_prefix=$(brew --prefix)
crypto=$(brew --prefix openssl@3)
args=(-std=c++17 -O3 -Wall -Wextra -isystem "$brew_prefix/include" -L"$brew_prefix/lib"
      -lgmpxx -lgmp -framework Accelerate -isystem "$crypto/include" -L"$crypto/lib" -lcrypto)
metal=(-fobjc-arc -framework Foundation -framework Metal -fblocks)
if [[ ${PARALLEL_ROWS:-0} == 1 ]]; then args+=(-DPARALLEL_ROWS); fi
for log in 11 14 12 13; do
    clang++ "${args[@]}" "${metal[@]}" -DLOG_N=$log -DROUNDED_OUTPUT prover.mm -o "$out/rounded$log"
    clang++ "${args[@]}" -DLOG_N=$log -DROUNDED_OUTPUT rounded_audit.cpp -o "$out/rounded_audit$log"
    clang++ "${args[@]}" "${metal[@]}" -DLOG_N=$log prover.mm -o "$out/packed$log"
    clang++ "${args[@]}" "${metal[@]}" -DLOG_N=$log -DFULL_GRID prover.mm -o "$out/square$log"
done
clang++ "${args[@]}" audit.cpp -o "$out/audit"
if [[ ${PARALLEL_ROWS:-0} == 1 ]]; then
    for log in 11 14; do
        clang++ "${args[@]}" -DLOG_N=$log row_test.cpp -o "$out/row_test$log"
    done
fi
