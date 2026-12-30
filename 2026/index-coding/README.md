# Polynomial Degree and Broadcast Length in Index Coding

**Guy Zyskind** · University of Miami

[Paper](main.pdf) · [LaTeX](main.tex) · [Prior work](Prior-work.md) · [Proofs and checks](checks/) · [Hexagon 2612.12355v1](https://hexagonmath.org/abs/2612.12355v1)

A sender has many files. Each receiver wants one file and already knows some information about the others. Everyone hears the same broadcast. How much can the sender save by multiplying input symbols together?

## Results

* **Ordinary graphs.** Each receiver knows just the files at its neighbors. For each fixed $0<\varepsilon<1/2$ and $0\le\rho<1/2$, there are graphs on every sufficiently large number $n$ of vertices where an unrestricted code uses at most $n^\varepsilon$ symbols per file symbol. An encoder of degree at most $c_{\varepsilon,\rho}\log_2 n$ over any single finite field needs at least $n^{1-\varepsilon}$. This allows arbitrary block length, arbitrary decoding and average symbol error up to $\rho$ on uniform inputs.
* **Coded side information.** Receivers can also know differences of coordinates. On a new binary family, degree four costs $O(\log^3 N)$ bits per copy for $N$ receivers. Degree three needs at least $N^{1/4-o(1)}$. The paper gives matching exponents at every power of two up to a prescribed power of two. The unrestricted cubic exponent is open.
* **Li's instance.** For $2^{2k+1}$ receivers, the minimum linear length per copy over every field is $(2+o(1))2^k/k$. This determines the leading term in [Li's first question](https://hexagonmath.org/pdf/2612.10899v1#page=10). A single copy suffices to attain the asymptotic rate. Exact finite lengths remain open. Li's binary quadratic code still uses only $2k+2$ bits.

All three results come from evaluating the broadcast on perturbations indexed by receivers. The dimension of the resulting columns limits how much information an encoder can transmit. In Li's case, a partition into groups almost attains the dimension bound using one sum per group.

These are asymptotic communication results. The graph construction may require very large instances. The cyclic construction uses a public matching computed in time polynomial in the number of receivers, which is exponential in the word length. It gives no measured speedup for a deployed system.

## Verification

Appendix A gives the hypotheses and conclusions checked in Lean. The complete proofs are in the paper. The formal files cover selected steps. The entropy calculation, asymptotic choices, counting of words and portions of the code constructions remain written arguments.

| File | What it checks |
| --- | --- |
| [Degree.lean](checks/Degree.lean) | Counting and dimension for a recoverable table, degree under substitution and support of binomial columns |
| [Binomial.lean](checks/Binomial.lean) | Values of both modular filters, including small competing characteristics |
| [Composition.lean](checks/Composition.lean) | The odd-cycle identity and the propagation of a common shift up the restriction tree |
| [Odd.lean](checks/Odd.lean) | Cancellation of odd terms of degree at least three on a direction of constant difference |
| [Windows.lean](checks/Windows.lean) | Placement of a minimum subword, exclusion of competing starts and existence of many translated hits under the stated potential bound |
| [Matching.lean](checks/Matching.lean) | Hall assignment under the degree hypotheses and the private window property |

## Additional formal proofs

After the initial deposit, four more files extended the checks in Appendix A. They use the same pinned environment. The manuscript has not changed.

* [Graph.lean](checks/Graph.lean) proves **ModularComponent.converse**, the finite zero-error case of Proposition 3.2. The vertices have distinct labels of the same size $s$ in a finite ground set $I$. Two distinct labels are neighbors if the modulus $h$ divides the size of their set difference. The theorem assumes $h>0$, a finite field of prime characteristic $p$, $s/h < p^a$ with integer division, and $ch+1\equiv0\pmod{p^a}$. It constructs the invisible shift and checks recovery from just the broadcast and neighboring files. It allows additional file coordinates outside the component. The ground set has size $2s$ in the paper. The lemma uses the binomial congruences and the table bound from Appendix A. The choice of modulus and inverse is external.
* [Coded.lean](checks/Coded.lean) defines a common model for both coded examples. A restriction has an index in $J$ and a pattern in $P$. The observation lists the directly known coordinates and the differences of pairs of hidden coordinates, with zeros in the other positions. **Coded.polynomial** proves the exact zero-error lower bound of Proposition 4.2 over finite fields on substituting the leaf restrictions and $|P|=2^r$. The proof counts patterns on sets of at most $t$ restrictions, including ones that may never occur. **Coded.linear** proves the corresponding dimension inequality over any field given a subspace containing the individual agreement indicators. Both use arbitrary decoders and the observation map directly.
* [WindowBound.lean](checks/WindowBound.lean) proves **WindowBound.converse** for windows read by iterating any successor function. The Lean parameter $k$ counts the positions after the first, so the paper's width is $k+1$. The proof spans all functions of one window by the constant and full pattern indicators with a nonzero first letter. Subtracting the value at a reference letter leaves a function that vanishes there, and the remainder uses one fewer position. This gives the dimension upper bound required for Theorem 5.1. **WindowBound.binary** instantiates the cyclic case over two letters and proves the finite lower bound of Theorem 1.3 in the permuted coordinates. The permutation from Li's indexing is a written step.
* [Schedule.lean](checks/Schedule.lean) proves **Schedule.from_slots**. Given the incidence bounds and within-translation separation hypothesis in Section 5, it applies the formal Hall assignment in [Matching.lean](checks/Matching.lean), constructs a linear encoder sending one symbol per group and copy, and verifies decoding directly from **Coded.observe**. The word construction and its asymptotic count still require the paper's argument.

These statements use Mathlib's finite sums and products, cardinalities of powersets and dependent sums, bounds on dimensions of spans and linear maps, and the finite Hall theorem. The statements concern exact recovery. They do not formalize the entropy proof or the error tradeoff.

## Reproduction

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
