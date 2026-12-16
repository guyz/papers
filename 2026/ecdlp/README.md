# Improved Constants for Elliptic Curve Discrete Logarithms

## $L_q[1/2,\sqrt{6}]$ Time for Curves with Short Frobenius Relations

Guy Zyskind · University of Miami · December 16, 2026

[Read the paper](Improved_Constants_for_ECDLP.pdf) · [LaTeX source](Improved_Constants_for_ECDLP.tex) · [Figure 1](Cost_Comparison.pdf) · [Verification](#verification)

How much does a smaller asymptotic constant tell us about the work required at 256 bits? Section 2 specifies the curve families in the comparison with [Kaiyi Zhang's preprint](https://hexagonmath.org/pdf/2612.02490v1). Figure 1 shows the leading factors at a reference field size of $q=2^{256}$. Both omit lower-order costs.

![Leading factors at 256 bits. The exponent falls from 151.50 to 107.13 for curves with a suitable short Frobenius relation.](Cost_Comparison.png)

Theorem 1.1 counts node visits and label pairs for two particular evaluation rules. Proposition 5.2 explains why the pair count alone cannot establish a large matrix rank. Section 7 reports timings for individual sums. The paper gives no end-to-end runtime estimate at 256 bits.

## Verification

Appendix B lists the formal statements and their assumptions. Both Lean files import only the standard library.

- [Cuts.lean](Cuts.lean) checks the arithmetic behind the node count and three elementary identities used in the counting argument.
- [MergeAudit.lean](MergeAudit.lean) checks the binary tree argument assuming the stated injections. The proof that the injections exist in the mathematical application is in the paper.
- [checks.py](checks.py) checks the figure, finite counts, small examples and timing summaries against the [recorded data](evidence/). It uses saved measurements and does not rerun the benchmarks.

The Lean proofs cover these parts of the lower bounds. The asymptotic time bounds and the complete elliptic curve arguments remain outside the formalization.

Run the following commands from this directory with Lean 4.37.0, Python 3.9 or later and Tectonic installed.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
./verify.sh
~~~

The script compares the Lean axiom reports and numerical summaries with the saved outputs, then builds the paper and the standalone figure in a temporary directory. To keep a local build, run these commands with both LaTeX files in the same directory.

~~~sh
tectonic Improved_Constants_for_ECDLP.tex
tectonic Cost_Comparison.tex
~~~
