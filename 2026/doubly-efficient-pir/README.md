# Doubly-Efficient Multi-Server PIR with $2^{O((\log\log n)^2)}$ Communication

Guy Zyskind · University of Miami · December 14, 2026

[Read the paper](Multi_Server_DE_PIR.pdf) · [LaTeX source](Multi_Server_DE_PIR.tex) · [Formal verification](Verification.md)

For doubly-efficient two-server PIR, we reduce the power of $\log\log n$ in the communication exponent from three to two. The same bound holds for every fixed number $p$ of servers with perfect privacy against any $p-1$. After polynomial preprocessing, each server answers in $O_{p,\varepsilon}(n^\varepsilon)$ time for any fixed $\varepsilon>0$. The storage exponent depends on $p$ and $\varepsilon$.

The companion paper [Quasi-Polylogarithmic Multi-Server PIR at the Cost of Two](https://hexagonmath.org/2612.02062v1) gives the bound without preprocessing and applies it to distributed point functions with an honest majority.

## Reading the proof

1. Lemma 2.1 accounts for the movement of interval boundaries in the sum of products of differences. Lemma 2.2 specializes it to majority on a single old bit.
2. Theorem 3.2 handles a large ratio of old to incoming slots. The length estimate and the list-size estimate are different. Both matter for the later passes. Appendices A and B construct the row used in Lemma 3.1.
3. Sections 4 and 5 give the masks, the public schedule and the two sets of passes. Products of bounded length are included as explicit query coordinates only in the first set.
4. Lemma 6.1 sums the descendant choices from the leaves up. It uses the fact that all remaining incoming names have been fixed on the slice. Lemma 6.2 reduces the field before lookup.
5. Appendix C and Verification.md state the exact scope of the formal and finite checks.

## Rebuilding

The single source file Multi_Server_DE_PIR.tex includes the appendices and bibliography. Run Tectonic on it or run pdfLaTeX twice with Latin Modern installed.

## Checking

Run **sh check.sh** with the standard Lean 4.36.0 distribution and Python 3.10 or newer. The script builds the local modules, replays their declarations, checks the exported proofs with Lean and Nanoda, then runs the Python checks. All generated proof objects go in a temporary directory. The file checks.txt records the run.

- verify.py checks the ordered formulas symbolically, exhausts a gap-two example and checks lookup with overlapping supports.
- row_check.py tests the flag and interpolation arguments, including all 131,072 inputs to a two-slot gap-two example.
- protocol_check.py checks a three-party example, a finite privacy instance and repeated-index contractions. These tests check identities on small inputs.
- review/checks.py contains independent finite tests by Claude Fable 5.2. The sensitivity test in review/checks_mutation.py verifies that dropping any one summand in five small flag lists changes an evaluation. The comparison in review/compare_words.py relates the word counts before and after cancellation.
- review/checks_local.py reconstructs the flag histories. review/frozen_slots.py tests invalid records.
- review/checks_row.py tests the weight identities over binary extensions of the dimensions in Appendix A.

Run **shasum -a 256 -c SHA256SUMS.txt** to check file integrity before rebuilding.
