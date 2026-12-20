# Rational Probabilities and the Communication Cost of Private Sampling

Guy Zyskind · University of Miami

[Paper](Rational_Private_Sampling.pdf) · [LaTeX](Rational_Private_Sampling.tex) · [Lean](Lean/RankSampling.lean) · [Verification](Verification.md) · [Exact example](example.py) · [Mathworks policy](Policy.md)

Can irrational transition probabilities save a bit when Alice and Bob privately sample the same answer from a **rational** table? For a strictly positive table with 12 Alice inputs, 258 Bob inputs and 628 outputs, the minimum is **13 bits with real transitions and 14 with rational transitions**. Four messages suffice. The lower bounds allow any number of messages. The restriction concerns the conditional probabilities of bits on the wire.

For a normalized $n\times m$ nonnegative matrix $P$, the paper constructs a table whose exact cost over $K=\mathbb Q$ or $\mathbb R$ is

$$
2+\lceil\log_2 n\rceil+\lceil\log_2 m\rceil+\lceil\log_2 r_K(P)\rceil,
$$

where $r_K$ denotes nonnegative rank over $K$. The earlier [finite sampling result](https://hexagonmath.org/2612.03589v1) asks whether any finite budget works. Here every instance of the hardness reduction has a bounded rational protocol.

[Shitov’s theorem](https://arxiv.org/abs/1606.09068) connects the rank test to polynomial equations. The rational budget problem is computably equivalent to Hilbert’s tenth problem over the rationals. [OpenAI’s result](https://github.com/openai/math/tree/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026) implies undecidability. Using [Bhargava and Burungale, Corollary 1.2](https://arxiv.org/pdf/2611.16130v2#page=2), the problem is complete for computably enumerable sets even at some fixed dimensions and budget. Those fixed parameters are independent of the explicit 13-bit example.

## Reproduce

Run `sh check.sh` with Python 3 and Elan. The first run may fetch Lean 4.36.0, the pinned Mathlib dependencies and the build cache. The script compiles the sources, audits axiom dependencies, replays the modules and checks the export with Lean and Nanoda. Run pdfLaTeX three times on the single source to rebuild the paper.

Run `python3 example.py` to check the [matrix and factorization](matrix.json), positivity, normalization and the reference output masses of both constructions by exact arithmetic. The minimum ranks come from [Chistikov et al., Theorem 2](https://arxiv.org/abs/1605.06848). Lean checks the cost formula with transcript simulators for both parties, the reconstruction of finite records under the local factorization hypothesis, the rank reduction, the one-bit distinction and the bounded polynomial transformation. The [verification guide](Verification.md) lists the hypotheses and identifies the external results and remaining arguments in the paper.
