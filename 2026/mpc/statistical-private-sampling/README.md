# Statistical and Perfect Privacy in Two-Party Sampling

Guy Zyskind · University of Miami

[Paper](Statistical_Privacy.pdf) · [LaTeX](Statistical_Privacy.tex) · [Lean](Lean/SamplingGap.lean) · [Verification](Verification.md) · [Arithmetic checks](tests.py) · [Mathworks policy](Policy.md)

For one fixed, strictly positive $3\times3$ table with nine common outputs, two parties can sample the exact law with arbitrarily small passive simulation error. No perfectly private protocol terminates almost surely. The optimal expected message count at error $\varepsilon$ grows as $\Theta(\log(1/\varepsilon))$, even for uniform inputs.

The [exact table](nine-label-table.csv) lists one conditional law per input pair. A label such as A01 denotes $A_0^1$. The question appears in [Basu, Khorasgani, Maji and Nguyen](https://www.cs.purdue.edu/homes/hmaji/papers/FOCS%3ABKMN25.pdf).

Lean checks the separation in the [companion protocol model](../eventual-private-sampling/Lean/PrivateSampling.lean), including exact agreement and the output law, simulation of both tape views, a binary protocol using at most $2\lceil\log_2(9/\varepsilon)\rceil+9$ bits, and a logarithmic lower bound for expected messages. See the [verification guide](Verification.md) for the hypotheses. Keep the two sampling directories together when running the checks.

## Reproduce

Run `sh check.sh` with Python 3.10 or later, Git and Elan. The first run may fetch the pinned Lean 4.36.0 toolchain, Mathlib and its build cache. The script runs the exact arithmetic checks, compiles the Lean sources with warnings treated as errors, checks the axiom reports and replays the exports with Lean and Nanoda. Run pdfLaTeX three times on the single LaTeX source to rebuild the paper.
