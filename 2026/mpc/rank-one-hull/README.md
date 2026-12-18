# A Finite Set with a Nonsemialgebraic Rank-One Convex Hull

Guy Zyskind · University of Miami

[Paper](Rank_One_Hull.pdf) · [LaTeX source](Rank_One_Hull.tex) · [Lean proof](Lean/Sturmfels.lean) · [Verification guide](Verification.md)

There is a set of **24 rational $2\times13$ matrices** whose rank-one convex hull is not semialgebraic. This disproves the general conjecture of Sturmfels recorded by [Meroni and Raiță, Conjecture 1.3](https://arxiv.org/pdf/2509.07541v2#page=1).

The hull is defined by all real-valued functions convex on every rank-one line in the full matrix space. For a quadratic map $Z$ and $0<t<1/4$, we obtain

$$
Z(t)\in K^{\mathrm{rc}}\quad\Longleftrightarrow\quad
t\notin\bigcup_{n\ge0}\left(\tfrac34\,2^{-n},\tfrac54\,2^{-n}\right).
$$

The infinitely many gaps also rule out definability in every o-minimal expansion of the real field. The paper first gives the construction with fifteen columns, then removes two columns. Both versions have the same gap formula. The case of arbitrary $2\times2$ matrices remains open in this work.

For a different fixed set of 1,344 rational $2\times189$ matrices, membership of a rational point in the functional rank-one convex hull is not computably enumerable. This question specifies the point alone. The result uses [Rote’s fixed-automaton theorem](https://doi.org/10.4230/LIPIcs.MFCS.2025.86). See [the companion paper, Appendix B](../eventual-private-sampling/Private_Sampling.pdf).

## Verification

From this directory, with Python 3.10 or later and the Lean toolchain manager Elan available, run

```sh
sh check.sh
```

The project pins Lean 4.36.0 and Mathlib. The [script](check.sh) runs [exact arithmetic tests](tests.py), builds the proof in a fresh directory, checks axiom dependencies and replays the exported declarations with the Lean kernel and Nanoda.

The two main theorems are `Sturmfels.counterexample` and `Sturmfels.Compression.counterexample13`. The [verification guide](Verification.md) maps the paper to the formal statements. The o-minimal consequence is proved in the paper.

For the additional fixed-set result in dimension $2\times189$, run `sh ../eventual-private-sampling/check.sh` from this directory. The [shared proof](../eventual-private-sampling/Lean/PrivateSampling.lean) handles arbitrary rational queries and assumes the hard automaton. The 24-point example in dimension $2\times13$ is independent of this premise.

To build the paper, run `pdflatex Rank_One_Hull.tex` twice. The bibliography is included in the source.
