# Linear Communication for Paired Binary Inner Products in the Random Oracle Model

Guy Zyskind · University of Miami

[Paper](Paired_Inner_Products.pdf) · [LaTeX](Paired_Inner_Products.tex) · [Lean](Lean/) · [Verification guide](Verification.md) · [Mathworks policy](Policy.md)

Each of $n$ parties holds an $\ell$-bit vector. The parties form $n/2$ disjoint pairs and want the sum of their binary inner products. Each party privately chooses whether to receive the result.

**Total communication is at most $(1+o(1))n\ell$ bits for $\ell=\Omega(n(\log\lambda)^5)$**, including every message used to generate correlations. This covers the large-input case of [Hoover, Persiano and Yeo, Section 6.3](https://arxiv.org/pdf/2611.04052v1#page=36) when the number of parties exceeds the logarithm of the security parameter. Their [Corollary 6.5](https://arxiv.org/pdf/2611.04052v1#page=35) already gives the leading term $n\ell$ with exponentially small error for polynomial query budgets. Its setup can grow exponentially in $n$ near the corruption threshold.

## Guarantees

For even $n$ and polynomially bounded $n,\ell$, Theorem 1.1 gives the upper bound

$$ (1+o_\lambda(1))n\ell+o_\lambda(n^2(\log\lambda)^5). $$

The protocol uses independent private coins, private channels and a classical random oracle. Correctness holds for every oracle and every random tape. For fewer than half the parties corrupted adaptively and passively, the privacy error is at most $\min(1,Q2^{-K})$ for $Q$ classical queries and $K=\omega(\log\lambda)$. This is negligible for every polynomial query budget. The simulator can program the oracle. Honest computation is polynomial, although a single table can have up to $\lambda$ entries.

The construction varies the base dimension of the [binary tensor for random OT](https://hexagonmath.org/2612.03910v1). One party sends about one correction bit per coordinate. Its partner returns one masked bit per coordinate. The other parties help with small private selections and final delivery. Direct reconstruction of masked polynomial shares keeps this additional cost below the leading term for the stated lengths.

Short vectors and exponentially small error at the same leading cost remain open. The theorem concerns the specified binary function. It leaves the general Boolean circuit question open.

## Reproduce

Run `sh check.sh` in this directory with Elan and Python 3.10 or later. The first run downloads the pinned Lean toolchain and Mathlib dependencies if needed. The [verification guide](Verification.md) distinguishes the formal statements from the written protocol arguments. Compile the single LaTeX file with Tectonic or run pdfLaTeX until references stabilize.
