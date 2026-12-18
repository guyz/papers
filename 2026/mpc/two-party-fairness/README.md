# Complete Fairness for Finite Two-Party Functionalities

Guy Zyskind · University of Miami

[Paper](Two_Party_Fairness.pdf) · [LaTeX](Two_Party_Fairness.tex) · [Lean proof](Lean/Fairness.lean) · [Coverage](Verification.md) · [Prior work](Novelty.md) · [Mathworks policy](Policy.md)

For a fixed rational joint output table, test whether every pair of centered local scores has zero pairing. The paper proves necessity for ordered messages and constructs both simulators assuming malicious-secure string OT. The finite probability and algebra arguments are formalized. The machine reductions are given in the paper.

Section 8 characterizes polynomial-size deterministic families by a quantitative score bound. It also covers randomized families with inverse-polynomial positive reference marginals. Two common-output Boolean families show that deciding each fixed table separately can fail in either direction.

Lean checks the family-wide criterion, dyadic stopping tests, bounded rational witnesses, history-dependent release, substitute laws and the conditional security reduction. The [guide](Verification.md) specifies the required computational reductions and the use of a polynomial-time LP solver.

Run pdfLaTeX three times on the single TeX file. Use Python 3.10 or newer, elan, and the pinned Lean project. Run `sh check.sh` in this directory. A first build fetches the pinned Mathlib cache. The script compiles the proof in a new directory with warnings as errors, inspects 35 fixed-table and 49 growing-table dependency reports, replays the module, exports the named results with dependencies, and checks the export with Lean and Nanoda. Run `python3 -B tests.py` for the separate rational five-by-five experiment.

The same command also checks the [growing-table results](Lean/Approximate.lean) and [exact tests for the Boolean families](extension.py).
