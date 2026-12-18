# Perfect One-Bit Secret Sharing with Exponent 0.362571

Guy Zyskind · University of Miami

[Paper](One_Bit_Sharing.pdf) · [LaTeX](One_Bit_Sharing.tex) · [Syndrome proofs](Lean/Syndrome.lean) · [Conditional sampling](Lean/OneBitSharing.lean) · [Verification](Verification.md) · [Prior work](Novelty.md) · [Mathworks policy](Policy.md)

Every monotone access structure on $n$ players rejecting the empty coalition admits perfect sharing of one bit with total fixed binary length at most $(9/7)^n 2^{o(n)}$. The public description and dealer computation are unrestricted.

The [first version](https://github.com/guyz/papers/tree/mpc-v1/2026/mpc/one-bit-sharing) proved an exponent of 0.464. This revision reuses its conditional sampling argument and introduces a common syndrome for the entire view.

[`Syndrome.binary_policy`](Lean/Syndrome.lean) proves the full improved rate for arbitrary monotone policies rejecting the empty set. It includes individual binary shares, reconstruction, joint privacy and the fixed-length cost. The [guide](Verification.md) explains the fixed-block proof and the differences from the paper's finite estimates.

## Reproduce

Run `sh check.sh` with Python 3.10 or later, Git and Elan. The first run may fetch the pinned Lean 4.36.0 toolchain, Mathlib and its build cache. The script runs the exact arithmetic checks, compiles the Lean sources with warnings treated as errors, checks the axiom reports and replays the exports with Lean and Nanoda. Run pdfLaTeX three times on the single LaTeX source to rebuild the paper.
