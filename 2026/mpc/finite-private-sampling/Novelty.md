# Comparison with the literature

Checked on December 15, 2026. The quantifier is existence of some deterministic finite worst-case communication bound for the supplied table. Inputs are finite, the output is common, security is perfect and passive, and the protocol has no setup.

| Reference | What it establishes and why the distinction matters |
| --- | --- |
| [Aumann and Hart, 1986](https://www.ma.huji.ac.il/hart/papers/bi-co.pdf) | The separately convex geometry of bi-martingales predates this problem. The proof here uses finite combinations and a cone that need not be closed. |
| [Data and Prabhakaran, PKC 2018](https://opencryptology.org/2017/692) | Characterizations for small output kernels and restricted round counts. The reduction uses a larger fixed alphabet. |
| [Basu, Khorasgani, Maji and Nguyen, FOCS 2022](https://www.cs.purdue.edu/homes/hmaji/papers/BKMN22.pdf#page=3) | The algorithms take an explicit bit or round bound. Their finite-stage results still supply the positive semidecision. |
| [FOCS 2025, Theorem 1 and Corollary 1](https://www.cs.purdue.edu/homes/hmaji/papers/FOCS%3ABKMN25.pdf#page=5) | The announcement states a general finite membership algorithm and derives the existential finite-communication decision. This is the closest apparent conflict. |
| [Full version, Theorem 2](https://arxiv.org/pdf/2608.07794#page=8) and [Remark 1.27, footnote 1](https://arxiv.org/pdf/2608.07794#page=10) | The authors identify an error and require one-dimensional summands outside the common component. Our fixed example has two higher-dimensional summands and common component zero. It disproves the unrestricted generalization while preserving the corrected result. |
| [Halava and Salo, Theorem 1](https://arxiv.org/pdf/2612.09469#page=1) | Four-pair binary PCP gives small fixed dimensions. We use their proof as an external dependency. Our result is a reduction to the geometric and private-sampling questions. |

Earlier work in this project on almost-sure termination concerns protocols whose worst-case duration may be unbounded. It does not imply this existential finite bound result. Functional rank-one convexity, topological closure, approximation and the classical two-by-two rank-one problem require separate arguments. The current fixed example concerns the smallest separately convex set closed under finite splits.

I searched indexed preprints, the primary conference texts and updated full versions using finite lamination hull, separately convex hull, effective semialgebraicity, undecidability, private sampling, common-output computation and existence of a secure protocol. I found no earlier proof of the same negative results. Recent submissions, unpublished corrections and work under different terminology can escape this search.
