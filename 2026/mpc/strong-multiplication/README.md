# The Exponential Cost of Strong Multiplication in Secret Sharing

Guy Zyskind · University of Miami

[Paper](Strong_Multiplication.pdf) · [LaTeX](Strong_Multiplication.tex) · [Formal verification](Verification.md) · [Lean theorem](Lean/Strong23/Growth.lean)

Can every linear sharing scheme for a Q3 access structure support strong multiplication with a polynomial increase in size? The paper gives explicit access structures for which ordinary sharing has linear size and strong multiplication requires exponential size. The bound holds per secret element even if many secrets are packed together.

Section 2 gives the rank argument. Sections 3 and 4 construct the policy and the witness. Section 5 supplies the graph. Appendix A lists the formal results and describes where the checked construction differs in detail.

## Reproduce

Run pdfLaTeX twice on Strong_Multiplication.tex. The bibliography and appendix are included. The Lean proof and small experiments can be run from this directory.

    (cd Lean && lake exe cache get)
    sh check.sh

The [verification guide](Verification.md) gives the toolchain, proof scope and test commands. Run `shasum -a 256 -c SHA256SUMS.txt` to check the included files before rebuilding.
