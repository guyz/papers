# Deciding Statistical Security in Bounded-Round Two-Party Computation

Guy Zyskind · University of Miami

[Paper](Statistical_Security.pdf) · [LaTeX](Statistical_Security.tex) · [Lean](Lean/StatisticalRounds.lean) · [Verification](Verification.md) · [Mathworks policy](Policy.md)

[Basu, Khorasgani, Maji and Nguyen](https://www.cs.purdue.edu/homes/hmaji/papers/BKMN23.pdf#page=5) asked whether one can decide if $r$ messages suffice for statistical security at a given error. For a finite rational table and the passive simulation experiment in this paper, the answer is **yes**. The minimum error is attained and is a computable real algebraic number. The result also covers a separate exact correctness requirement when feasible.

A message may have countably many possible values. With input sizes $u,v$ and output sizes $a,b$, it suffices to keep at most $\max(u,v)+ua+vb+2uv+uvab$ choices per turn. Scaling a real branch and both simulators together preserves all projected errors and the real output law. A finite system of polynomial constraints then suffices.

The [earlier sampling example](https://hexagonmath.org/2612.03926v2) has errors tending to zero as the interaction grows, with no perfect protocol terminating almost surely. The decision procedure here optimizes over a prescribed interaction bound.

## Reproduce

Run `sh check.sh` with Python 3 and Elan. The first run may fetch Lean 4.36.0, the pinned Mathlib dependencies and the build cache. The script compiles the sources, audits axiom dependencies, replays the modules and checks the export with Lean and Nanoda. Run pdfLaTeX three times on the single source to rebuild the paper.

Lean checks compression, attainment, the polynomial encoding, discrete simulation under the rectangle hypothesis and the scalar fair-bit example. Algebraicity takes a stated consequence of real quantifier elimination as a hypothesis. The [verification guide](Verification.md) distinguishes these proofs from the algorithmic and general tape arguments in the paper.
