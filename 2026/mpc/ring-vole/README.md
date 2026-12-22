# Simultaneous Chosen-Input VOLE and Outer Products from Ring-LWE

Guy Zyskind · University of Miami

[Paper](Simultaneous_VOLE.pdf) · [LaTeX](Simultaneous_VOLE.tex) · [Lean](Lean/) · [Verification](Verification.md) · [Mathworks policy](Policy.md)

Two parties choose a vector $x$ and a scalar $y$ after a public setup. Each sends one message before seeing the other's message. Their outputs satisfy $S-R=xy$ except with negligible probability. Both parties may change their inputs on each use of the same public string.

Under a direct Ring-LWE assumption, **the uniform setup and each message have $\widetilde O(\lambda)$ bits** for polynomially bounded dimensions and modulus. The vector holder sends one ring element. Both parties use $\widetilde O(n+\lambda)$ bit operations for a length-$n$ vector. The vector message has statistical privacy even given the setup coins. Privacy for the scalar message is computational.

For a second vector of length $d$, the same first message length and $\widetilde O(\lambda+d)$ bits in the other direction suffice to share the entire outer product. Each party uses $\widetilde O(nd+\lambda)$ bit operations. An optional scalar variant uses stronger obfuscation and pseudorandomness assumptions.

The paper uses the message privacy games of [Liu and Liu](https://eprint.iacr.org/2026/3353). These games impose no uniformity requirement on the output shares. The precise SXDH question with constant group-element communication and linear setup remains open. Section 6 compares the protocol with direct packing under the same assumption and explains when the tree saves total communication. The tradeoff is asymptotic.

## Reproduce

Run `sh check.sh` here with Elan and Python 3.10 or later. The Lean sources use the standard library in Lean 4.36.0. The script replays the proofs, checks the exports with Lean and Nanoda and runs the small arithmetic tests. The [verification guide](Verification.md) describes the scope of those checks.

Run Tectonic on the single LaTeX source, or run pdfLaTeX until the references stabilize.
