# Undecidability of Private Randomized Two-Party Computation

Guy Zyskind, University of Miami

[Paper](Private_Sampling.pdf) · [LaTeX](Private_Sampling.tex) · [Lean source](Lean/PrivateSampling.lean) · [Verification guide](Verification.md) · [Prior work](Novelty.md)

Two parties want to sample a prescribed common output with independent private randomness. Even for mixtures of seven fixed rational tables, no algorithm can decide whether perfect passive privacy is possible with almost-sure termination. Every positive instance has an exact protocol using at most 47/35 expected bits on every input. Every negative instance has positive distance from statistical feasibility. The size of this gap depends on the instance.

The proof uses [Rote's fixed-automaton theorem](https://doi.org/10.4230/LIPIcs.MFCS.2025.86). Lean tracks this premise explicitly. The verification guide details the simulation model and the formalized bounds. An appendix records a consequence for finite laminates.

For a fixed set of 1,344 rational $2\times189$ matrices, membership of a rational point in the functional rank-one convex hull is not computably enumerable. This question specifies the point alone. The result uses [Rote’s fixed-automaton theorem](https://doi.org/10.4230/LIPIcs.MFCS.2025.86). See also the [24-point example](../rank-one-hull/).

The fixed-hull proof now covers arbitrary rational matrices with 378 free entries. The existence of the hard automaton remains an explicit external premise.

## Reproduce

Run pdfLaTeX three times on the LaTeX source. The bibliography is included. For the mathematical checks install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later and run the following in this directory.

```sh
sh check.sh
```

The script runs exact finite examples with the Python standard library and rebuilds the proof in a temporary directory. It checks the exported statements with Lean and Nanoda. The first run may download the pinned Lean toolchain, libraries and Mathlib cache. See [the project policy](Policy.md) for the format and disclosure standard.
