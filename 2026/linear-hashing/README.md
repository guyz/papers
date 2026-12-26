# Logarithmic Symbol Loss for Random Linear Hashing

**Guy Zyskind** · University of Miami

Submitted to Hexagon on December 26, 2026, as `2612.08510`.

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean proofs](Lean/) · [Verification guide](Verification.md)

How much of a source’s Rényi entropy can a random linear hash retain? [Pathegama and Barg](https://arxiv.org/pdf/2405.04406v2#page=7) gave a sufficient loss linear in the order $p$ and asked in Remark 4 whether a sublinear loss suffices.

For fixed field size $q$ and fixed positive error, the optimal worst-case loss is **$\log_q p+O(1)$ symbols**. Over the binary field it is $\log_2(p/\varepsilon)+O(1)$ bits uniformly for $0<\varepsilon\le 1/4$. These results hold for integer $p\ge 2$.

## A sharp example

Consider a 512-bit source with at least 256 bits of order-128 Rényi entropy. At error 0.01, the earlier sufficient condition certifies 121 output bits. With the same family of linear hashes, **243 bits are guaranteed**. There is a fixed source meeting the entropy requirement for which 244 bits fail.

The gain is in the output length one can certify. A dense matrix with more output rows takes more work to apply.

## What the error measures

The source is fixed independently of a uniformly random surjective linear map $H$. For each map, let $L_H$ be the density of the output relative to uniform. The error is $\mathbb E_H[\|L_H\|_p-1]$, where the norm uses uniform probability on the output space. There is no side information.

Taking the norm before averaging is essential. Rare maps that send a whole subspace to zero can dominate an average of $p$-th powers. The proof bounds the norm through maxima on random affine subspaces of mean dimension at most $2p$. This lets us use [Lund’s discrepancy estimate](https://arxiv.org/pdf/2609.20351v1#page=5) without a dependence on output length. The sharper binary bound uses [Kumar’s log potential](https://arxiv.org/pdf/2610.34750v1#page=10) and a separate bound for large point masses.

## Reading and reproducing the paper

Page ii describes the author’s and model’s contributions under the [research paper guidelines](../../AGENTS.md). Appendix A and the [verification guide](Verification.md) distinguish the Lean theorems, exact integer computations and remaining written arguments. To build the paper, run `pdflatex main.tex` twice or use `tectonic main.tex`.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
