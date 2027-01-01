# The Exponential Cost of Strong Multiplication in Secret Sharing

Guy Zyskind · University of Miami

[Hexagon 2612.03588v2](https://hexagonmath.org/abs/2612.03588v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Paper](Strong_Multiplication.pdf) · [LaTeX](Strong_Multiplication.tex) · [Formal verification](Verification.md) · [Lean theorem](Lean/Strong23/Growth.lean)

Can every linear sharing scheme for a Q3 access structure support strong multiplication with a polynomial increase in size? The paper gives explicit access structures for which ordinary sharing has linear size and strong multiplication requires exponential size. The bound holds per secret element even if many secrets are packed together.

Section 2 gives the rank argument. Sections 3 and 4 construct the policy and the witness. Section 5 supplies the graph. Appendix A lists the formal results and describes where the checked construction differs in detail.

The January 1, 2027 revision explains how the construction meets the original span-program definition and why results for a fixed number of interchangeable classes do not apply. The separation and the Lean development are unchanged.

## Reproduce

Run `tectonic Strong_Multiplication.tex` or run pdfLaTeX twice on the same source. The bibliography and appendix are included. The Lean proof and small experiments can be run from this directory.

    (cd Lean && lake exe cache get)
    sh check.sh

The [verification guide](Verification.md) gives the toolchain, proof scope and test commands. Run `shasum -a 256 -c SHA256SUMS.txt` to check the included files before rebuilding.
