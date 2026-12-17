# Perfect One-Bit Secret Sharing with Exponent 0.464

Guy Zyskind · University of Miami

[Paper](One_Bit_Sharing.pdf) · [LaTeX](One_Bit_Sharing.tex) · [Lean proof](Lean/OneBitSharing.lean) · [Verification](Verification.md) · [Prior work](Novelty.md) · [Mathworks policy](Policy.md)

Every monotone access structure on n players rejecting the empty coalition admits perfect sharing of one bit with total fixed binary length $2^{0.464n+o(n)}$. Public description and dealer computation are unrestricted.

Run pdfLaTeX three times on the single TeX file. With Python 3.10 or newer, elan and the pinned Lean toolchain, run `sh check.sh` from this directory. The first build fetches Mathlib if needed. The script runs a rational interval check, compiles the whole proof from source with warnings as errors, inspects the axioms of 40 results, replays the module and checks the exported proof with Lean and Nanoda. The top declaration is `BitShare.Rate.binary_policy`.
