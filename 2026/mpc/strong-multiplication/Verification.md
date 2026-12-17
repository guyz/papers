# Verification of strong multiplication in secret sharing

[Paper, Appendix A](Strong_Multiplication.pdf) · [Main theorem](Lean/Strong23/Growth.lean) · [Build](build.txt) · [Verification output](verification.txt)

## Reproduce the proofs

Use Lean via elan and Python 3.10 or newer. The project pins Lean 4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 in the toolchain and Lake manifest. From the root of this directory run

    (cd Lean && lake exe cache get)
    sh check.sh

The first command can be omitted with the pinned dependencies already installed. Set REPLAY_JOBS=4 for four concurrent replay processes if memory permits. The project can take several minutes to check. To run only the independent finite tests use

    python3 -B Lean/checks/independent23check.py

[The verifier](Lean/verify.py) builds with warnings as errors, matches the 218 theorem declarations with the [audit](Lean/Audit.lean), checks the axiom dependencies, and replays the 38 modules with declarations, one process per module. The root Strong23 file only imports the library. The recorded build began with fresh project outputs and cached mathlib dependencies. Kernel replay uses the imported Lean environment. The only dependencies permitted by the audit are propext, Classical.choice and Quot.sound.

## Statement and proof

- [Growth](Lean/Strong23/Growth.lean) proves Strong23.noPolynomialConversion. For each proposed polynomial majorant and player threshold, one policy beyond the threshold works over all finite input fields and all output fields. The polynomial is evaluated at the actual input row count. The output cost is measured per secret coordinate, allowing every finite positive packing length.
- [Family](Lean/Strong23/Family.lean) provides the explicit examples. [Expansion](Lean/Strong23/Expand.lean) discharges the cut and two-color partition hypotheses. Lean uses closed sets of at most 16 black vertices. The paper also gives the individual cycle lengths.
- [Ordinary sharing](Lean/Strong23/Ordinary.lean), [span programs](Lean/Strong23/Span.lean) and [dimensions](Lean/Strong23/Dimensions.lean) establish perfect privacy, authorized recovery, linearity, row and column bounds and representation of every player.
- [Model](Lean/Strong23/Model.lean) and [reduction](Lean/Strong23/Reduction.lean) express joint privacy and exact recombination over all pairs of samples in the supports. [Rank](Lean/Strong23/Rank.lean) proves the packed bound. [Result](Lean/Strong23/Result.lean) collects the bounds on the same policy. [Replication](Lean/Strong23/Replication.lean) supplies an output satisfying privacy, recovery and multiplication. [Average](Lean/Strong23/Average.lean) gives the per-player consequences.

The [additional statement check](Lean/checks/ModelReview.lean) derives the polynomial obstruction and existence of a qualifying output together from the public results. [Small examples](Lean/check.py) test the replacement graph, policies, projection and local cancellation. The [second suite](Lean/checks/independent23check.py) independently constructs examples, including a nonlinear dealer, and checks the two groupings of local products. These examples complement the general Lean proof.

The formal result is for exact linear recombination of local products. Arbitrary local operations, interactive protocols, running time, the separate enumeration of cycle lengths and historical comparisons are outside the checked theorem.
