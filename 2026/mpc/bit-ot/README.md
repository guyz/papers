# Bit Oblivious Transfer Lower Bounds for Explicit and Random Functions

Guy Zyskind · University of Miami

[Paper](Bit_OT.pdf) · [LaTeX](Bit_OT.tex) · [Lean](Lean/BitOT.lean) · [Verification](Verification.md) · [Arithmetic checks](tests.py) · [Mathworks policy](Policy.md)

For Boolean functions of two $m$-bit inputs we bound the number of ideal bit oblivious transfers under perfect passive security, with one output recipient. Ordinary interaction is free and calls in either direction count. An explicit polynomial-time family requires $2m-O(\sqrt{m\log m})$ calls. Almost all tables require at least $3.006085032014m-O(\log m)$.

[Aggarwal, Gupta, Mukherjee, Nguyen and Obremski](https://eprint.iacr.org/2026/3038) give the earlier almost-all lower bound of about $1.262m$ in this model.

Lean proves the explicit finite bound $q\ge 2m-8kh-2kM-3$ from the local probability and privacy equations. For random functions it covers compatible list counts, the product-sampling second moment and the decimal constant. The [verification guide](Verification.md) identifies the protocol, information and asymptotic arguments supplied by the paper.

## Reproduce

Run `sh check.sh` with Python 3.10 or later, Git and Elan. The first run may fetch the pinned Lean 4.36.0 toolchain, Mathlib and its build cache. The script runs the exact arithmetic checks, compiles the Lean sources with warnings treated as errors, checks the axiom reports and replays the exports with Lean and Nanoda. Run pdfLaTeX three times on the single LaTeX source to rebuild the paper.
