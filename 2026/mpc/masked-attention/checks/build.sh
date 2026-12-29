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
for log in 11 14 12 13; do
    clang++ "${args[@]}" "${metal[@]}" -DLOG_N=$log prover.mm -o "$out/packed$log"
    clang++ "${args[@]}" "${metal[@]}" -DLOG_N=$log -DFULL_GRID prover.mm -o "$out/square$log"
done
clang++ "${args[@]}" audit.cpp -o "$out/audit"
