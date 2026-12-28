# Complete Fairness for Three Parties and at the Half-Corruption Threshold

**Guy Zyskind** · University of Miami

Published on December 28, 2026, as [Hexagon 2612.10644v1](https://hexagonmath.org/abs/2612.10644v1). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean lemmas](Lean/FairStops.lean) · [Exact checks](checks/) · [AI disclosure policy](../../../AGENTS.md#statement-on-ai-use)

Which finite computations can proceed fairly after a participant stops sending messages? The paper gives two classifications for static malicious adversaries with private authenticated channels, broadcast, ordinary synchronous rounds and rushing.

- For three parties receiving one shared random bit, test the two-group cuts and the faces selected by fixing the third input. The criterion covers every downward-closed corruption family. In particular it covers collusion by any two of the three.
- For arbitrary joint private outputs, test every allowed complementary pair. This suffices when any two allowed corrupt sets covering everyone are disjoint. Examples include half of any even number of parties and positive weighted half thresholds.

More generally, a supporting-face condition is necessary for every pair of allowed sets covering all parties. Its sufficiency for arbitrary private outputs with overlapping covering sets remains open here. The positive results assume computationally secure OT and give guaranteed output delivery. The model fixes the rational table and the number of parties before the security parameter grows.

## Closest comparisons

[Asharov, Beimel, Makriyannis and Omri, Theorem 5.1](https://opencryptology.org/2014/1000) treat the half threshold for deterministic common outputs and randomized common bits. [Alon](https://opencryptology.org/2026/3370) studies finite two-party tables and three parties with a designated recipient. [Zyskind](https://hexagonmath.org/2612.03613v3) gives the finite two-party centered-score test used at complementary cuts. The setup uses [Alon, Omri and Paskin-Cherniavsky, Theorem 4.2](https://opencryptology.org/2020/701), with the extra observer set empty.

## Reproduction

Compile the single source with `tectonic main.tex`. Run `sh check.sh` with Python 3.10 or later and assertions enabled. The script recomputes the seven text reports in a temporary directory and compares them byte for byte. The programs require only the Python standard library.

- [check.py](checks/check.py) uses exact rational arithmetic and enumerates small convex decompositions. It runs on deterministic and randomized tables and can restrict the legal corruptions to two maximal pairs. The proof's polynomial-time decision procedure uses linear programming.
- [histories.py](checks/histories.py) recomputes the real one masses at all four first-failure positions and searches for admissible mixtures on the specified immediate histories. Use `--randomized` to add the nonintegral fourth row.
- [paired.py](checks/paired.py) checks a four-party private-output example with nonzero reverse projections and the structural assertions for all 121 admissible four-party families. Its density calculation bounds the sum of absolute perturbations even across incompatible sets of cuts.

The [Lean project](Lean/) pins Lean 4.36.0 and Mathlib. With the pinned packages and their compiled cache installed, run `sh check-lean.sh`. To prepare a fresh Lean environment with network access, run `lake exe cache get` once in `Lean/`. The eight lemmas cover local algebra and the set-removal argument. Appendix B states their exact scope. The probabilistic, protocol and computational simulation arguments are given in the paper.
