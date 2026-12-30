# Polynomial Degree and Broadcast Length in Index Coding

**Guy Zyskind** · University of Miami

[Paper](main.pdf) · [LaTeX](main.tex) · [Prior work](Prior-work.md) · [Proofs and checks](checks/)

A sender has many files. Each receiver wants one file and already knows some information about the others. Everyone hears the same broadcast. How much can the sender save by multiplying input symbols together?

## Results

* **Ordinary graphs.** Each receiver knows just the files at its neighbors. For each fixed $0<\varepsilon<1/2$ and $0\le\rho<1/2$, there are graphs on every sufficiently large number $n$ of vertices where an unrestricted code uses at most $n^\varepsilon$ symbols per file symbol. An encoder of degree at most $c_{\varepsilon,\rho}\log_2 n$ over any single finite field needs at least $n^{1-\varepsilon}$. This allows arbitrary block length, arbitrary decoding and average symbol error up to $\rho$ on uniform inputs.
* **Coded side information.** Receivers can also know differences of coordinates. On a new binary family, degree four costs $O(\log^3 N)$ bits per copy for $N$ receivers. Degree three needs at least $N^{1/4-o(1)}$. The paper gives matching exponents at every power of two up to a prescribed power of two. The unrestricted cubic exponent is open.
* **Li's instance.** For $2^{2k+1}$ receivers, the minimum linear length per copy over every field is $(2+o(1))2^k/k$. This determines the leading term in [Li's first question](https://hexagonmath.org/pdf/2612.10899v1#page=10). A single copy suffices to attain the asymptotic rate. Exact finite lengths remain open. Li's binary quadratic code still uses only $2k+2$ bits.

All three results come from evaluating the broadcast on perturbations indexed by receivers. The dimension of the resulting columns limits how much information an encoder can transmit. In Li's case, a partition into groups almost attains the dimension bound using one sum per group.

These are asymptotic communication results. The graph construction may require very large instances. The cyclic construction uses a public matching computed in time polynomial in the number of receivers, which is exponential in the word length. It gives no measured speedup for a deployed system.

## Verification

Appendix A gives the hypotheses and conclusions checked in Lean. The complete proofs are in the paper. The formal files cover selected steps. The entropy calculation, asymptotic choices, counting of words and assembly of the codes remain written arguments.

| File | What it checks |
| --- | --- |
| [Degree.lean](checks/Degree.lean) | Counting and dimension for a recoverable table, degree under substitution and support of binomial columns |
| [Binomial.lean](checks/Binomial.lean) | Values of both modular filters, including small competing characteristics |
| [Composition.lean](checks/Composition.lean) | The odd-cycle identity and the propagation of a common shift up the restriction tree |
| [Odd.lean](checks/Odd.lean) | Cancellation of odd terms of degree at least three on a direction of constant difference |
| [Windows.lean](checks/Windows.lean) | Placement of a minimum subword, exclusion of competing starts and existence of many translated hits under the stated potential bound |
| [Matching.lean](checks/Matching.lean) | Hall assignment under the degree hypotheses and the private window property |

From this directory, build the paper with Tectonic or run pdfLaTeX twice. The Lean project pins Lean 4.36.0 and Mathlib in [its manifest](checks/lake-manifest.json). With Lean and Lake installed, run

~~~sh
tectonic main.tex
cd checks
lake build
~~~

The following commands run from the same checks directory with Python 3.10 or later and the standard library. Keep assertions enabled.

~~~sh
python3 check_degree.py
python3 check_graph.py
python3 check_odd.py
python3 check_selectors.py
python3 check_windows.py
~~~

The tests check specific examples. They do not establish the asymptotic bounds.

* [Degree](checks/check_degree.py) recovers all 512 demands in four binary databases, checks 2,970 modular cases and verifies row reconstruction on 131,908 ordered graph pairs.
* [Graph](checks/check_graph.py) interpolates nine broadcast columns on full Boolean cubes over three fields. Inputs include nonzero base files and mixed copies.
* [Odd degrees](checks/check_odd.py) tests all 32,768 multilinear polynomials of degree at most three on four bits, for every nonzero direction.
* [Selection](checks/check_selectors.py) checks the boundary rule on all 262,144 binary words of length 18 and 531,441 ternary words of length 12 with finite test parameters. A separate matching test starts with two chosen patterns and serves all 2,048 receivers over each of the fields of orders 2, 3 and 101.
* [Windows](checks/check_windows.py) tests a simpler variant using runs of zeros for the two boundaries. The finite counts printed by this script are for that variant. The closed syncmer construction used for the asymptotic bound is in the selection test.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Page ii describes the use of AI under the [repository policy](../../AGENTS.md#statement-on-ai-use).
