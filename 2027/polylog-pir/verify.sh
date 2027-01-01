#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for entry in check:checks independent_handoff:handoff independent_majority:majority \
             independent_grid:grid stream_test:stream bounds_test:bounds \
             fast_test:fast forest_test:forest circuit_test:circuit cuts_test:cuts \
             schedule_test:schedule trace_test:trace ordered_test:ordered \
             radix_test:radix wide_test:wide test_batches:batches preliminary_test:preliminary
do
    name=$(printf "%s" "$entry" | cut -d: -f1)
    log=$(printf "%s" "$entry" | cut -d: -f2)
    printf 'Checking %s\n' "$name"
    python3 "$name.py" > "$log.txt"
    tail -n 1 "$log.txt"
done
lean --version
for f in Batch.lean Tensor.lean Cut.lean Batches.lean earlier/Contraction.lean earlier/Privacy.lean earlier/Lookup.lean
do
    lean "$f"
done
