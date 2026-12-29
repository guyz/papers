# Perfectly Smooth Three-Query Decoding over the Integers

**Guy Zyskind** · University of Miami

[Hexagon 2612.11611v1](https://hexagonmath.org/abs/2612.11611v1) · [Paper](main.pdf) · [LaTeX](main.tex) · [Lean](checks/OneReply.lean) · [Reference implementation](checks/one_reply.py) · [AI disclosure policy](../../../AGENTS.md#statement-on-ai-use)

Three noncolluding replicas can each return one group element. Each query is uniform on the same finite space for every requested index. The client adds the three replies and applies a sign it knows. The identity holds over the integers, so the queries and coefficients work unchanged in any abelian group, including groups with torsion. Each coefficient is between −2 and 2.

[Su](https://hexagonmath.org/abs/2612.10344v1) gives disjoint recovery triples covering three eighths of the code positions per target with a zero-one matrix. The construction here allows signed matrix entries and partitions all the positions into triples. It gives relative distance at least one third and a perfectly smooth three-query decoder. The query length is subpolynomial in the number of records. [Li](https://hexagonmath.org/abs/2612.03534v1) gives an asymptotically smaller query bound for a known fixed finite exponent via a modular distributed point function.

## Checking the result

Run from this directory. The Python program uses only the standard library. Its pseudorandom seeds are for testing. The Lean project pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
tectonic main.tex
python3 -B checks/one_reply.py
cd checks
lake exe cache get
lake env lean -DwarningAsError=true OneReply.lean
```

Appendix A describes the declarations and hypotheses. The [axiom output](checks/lean.log) covers the table, the permutations, the integer identity, group recovery, uniformity, the count of corrupted triples, the rectangular layout, the construction from short separating controls, the seed count and a zero-mean condition. The choice of separating sets and asymptotic estimates are proved in the text.

## Reproducing the rectangular comparison

[Source](checks/pir_bench.cpp) · [Raw measurements](checks/pir_bench.txt)

The C++ program uses a separate square-root layout for the finite benchmark. Compile with Apple Clang and assertions enabled. Arguments are the number of records, bytes per record and measured trials. The last run needs a 4 GiB database. Replicas are timed sequentially on one machine. Each method uses the same data and target and the program checks every recovered word.

```sh
clang++ -O3 -Wall -Wextra -std=c++17 checks/pir_bench.cpp -o /tmp/integer-pir-bench
/tmp/integer-pir-bench 1048576 8 11
/tmp/integer-pir-bench 1048576 256 7
/tmp/integer-pir-bench 65536 4096 7
/tmp/integer-pir-bench 1048576 4096 5
```

For 4 KiB records on the million-record test, the one-sum layout transfers 14,670 bytes across three replicas. Sending both sums separately uses 26,259 bytes. Direct XOR retrieval of ordinary bit strings uses 13,377 bytes. At 8 bytes per record even the two-sum method uses less bandwidth than the one-sum layout. No throughput record is claimed.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
