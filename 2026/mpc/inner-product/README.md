# The One-Sided AND Complexity of Binary Inner Product

Guy Zyskind · University of Miami · December 2026

[Paper](Inner_Product.pdf) · [LaTeX source](Inner_Product.tex) · [Lean proof](Lean/InnerProduct.lean) · [Verification](Verification.md)

The minimum number of one-sided AND calls per input bit for perfectly private binary inner product tends to $1/\log_2(3/2)=1.709511\ldots$. This holds even with adaptive calls and free public communication. A single nonadaptive layer with no ordinary messages attains the same leading constant.

[Aggarwal, Gupta, Mukherjee, Nguyen and Obremski](https://opencryptology.org/2026/3038/versions/20261128T181011Z.pdf) obtained this upper coefficient in the proof of their Theorem 6.6. The new lower bound matches it. The single-layer construction also reduces the additive term of their upper bound from $O((\log m)^2)$ to $O(\log m)$.

## The result

Alice and Bob hold $m$-bit vectors. Alice receives their inner product modulo two. An AND call returns the product of a private bit from each party to Alice alone. The parties use independent finite private randomness and require perfect correctness and perfect privacy against either passive party.

Write $T(m)$ for the minimum worst-case number of calls and $L(m)$ for the minimum in one nonadaptive layer with deterministic Alice queries, a uniform finite Bob seed and no ordinary messages. With $C=\log_2(3/2)$ and $m\ge1$, Theorem 1.1 proves

$$
\frac{\log_2(2^m+1)-1}{C}
\le T(m)\le L(m)\le
\frac{m+\tfrac32\log_2 m+20}{C}+3.
$$

Section 3 attaches random marks to calls after execution. Each party can replay its own view from a fixed marked transcript. Comparing the two local predictions of the marks bounds the mass of every such transcript. Section 4 uses a matrix whose selected columns have exactly one nonzero dependence. The resulting random masks hide all the selected answers except their parity.

## Reproduction

From the distribution root run

```sh
sh check.sh
```

Use the standard Lean 4.36.0 distribution and Python 3.10 or newer. The first run needs network access to fetch the pinned Mathlib dependencies and cache. The script runs [finite tests](tests.py), builds the proof from source, replays the module and checks the exported declarations with Lean and the independent Nanoda kernel. [Verification.md](Verification.md) identifies the precise statements and hypotheses, including how the formalization counts calls on paths that actually occur.

The LaTeX source includes the appendix and references. With pdfLaTeX and Latin Modern installed, run

```sh
pdflatex -no-shell-escape Inner_Product.tex
pdflatex -no-shell-escape Inner_Product.tex
```
