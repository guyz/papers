# Verification of bounded-round statistical security

[Paper](Statistical_Security.pdf) · [Lean entry point](Lean/StatisticalRounds.lean) · [Verification script](check.sh)

The Lean development checks exact message compression, compactness, attainment and the reduction to finite existential polynomial constraints in the projected transcript model. It separately checks the projection and lifting argument for discrete private tapes under the rectangle hypothesis below. The final algebraicity theorem takes a precise consequence of real quantifier elimination as a hypothesis.

## Reproducing the checks

Run the following command from the directory containing this file. Use Python 3 and the official Lean 4.36.0 distribution through Elan, including `leanchecker`, `leanexport` and `nanoda_bin`. The first run needs access to the pinned dependencies and the Mathlib cache.

~~~sh
sh check.sh
~~~

For ordinary elaboration, run `lake build` in [Lean](Lean/). The [toolchain](Lean/lean-toolchain) and [manifest](Lean/lake-manifest.json) pin Lean and all dependencies. The Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The script compiles fresh copies of the project sources with warnings treated as errors. It prints the source hashes, checks the axiom dependencies of 36 named theorems and replays all three proof modules. It then exports those theorems with their dependencies and checks the export with Lean's kernel and Nanoda. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. On the pinned toolchain Nanoda checked 25,387 declarations.

## Statements and assumptions

All names below are in the `StatisticalRounds` namespace. The four finite alphabets `X`, `Y`, `A` and `B` have cardinalities $u,v,a,b$. The paper takes all four to be nonempty. Compression needs only a nonempty `X`. Taking the worst-case error uses nonempty `X` and `Y`. Constructing an initial feasible protocol without exact correctness also uses nonempty `A` and `B`. The arithmetic works over arbitrary real tables $F$. Its probability interpretation uses a nonnegative table whose entries sum to one on each input pair.

### Projecting a private view

In [Core.lean](Lean/StatisticalRounds/Core.lean), `Discrete.Dist` is a nonnegative real mass function with sum one. Fix one corrupted party. Its tape and the other tape have independent laws `p` and `q`. For each input pair $i$, `run i` maps those tapes to an output pair $o$ and transcript $t$. The hypothesis `Discrete.Rect` says that the event of observing $(o,t)$ is a rectangle. Its first factor depends only on the corrupted party's local key `key i o` and $t$. The second factor can depend on the entire observation and $i$.

`Discrete.rectangle_mass` factors this probability. The proof of `Discrete.recover` uses the conditional law of the first tape on its local factor, with a default distribution when that factor has zero probability. `Discrete.tv_project` and `Discrete.tv_extend` prove contraction under projection and equality under extension by a common kernel. `Discrete.lift_exact` lifts one simulator without changing its projected errors. `Discrete.simulation_iff` proves the equivalence of the two existence tests with a single simulator required to meet the thresholds on all input pairs. The argument applies to either party.

### Compressing a protocol

`Tree F alphabet r w z` describes a projected behavioral protocol with at most $r$ messages, incoming reach probabilities $w$ and subtree totals $z$. At a send node, the local edge probabilities sum to one on every input of the sender. At a stop node, the output laws are local and independent. Each simulator assigns a nonnegative mass to this leaf for each local input and output. `Realizes` requires unit reach at the root and normalizes both simulator families there. Thus a leaf can have zero real probability and still have positive simulator mass.

* `finite_conic_sum` turns an unconditionally convergent sum in a finite-dimensional Hausdorff real topological vector space into an exact finite nonnegative combination of its summands. It reserves a basis for the span and absorbs the tail into its coefficients. `sparse_sum` removes linear dependencies until the number of summands is at most the dimension of the space.
* `sparse_slots` and `sparse_branch` give one choice of coefficients preserving every edge normalization and every tracked child total. `leaf_scale` and `Tree.scale` justify scaling both the real reach probabilities and the simulator masses by the same nonnegative number.
* `bound_eq`, `Tree.compress` and `compression_iff` show that the attainable root totals for countable message alphabets agree with those for `Fin k` whenever $k\ge H=\max(u,v)+ua+vb+2uv+uvab$. This preserves simulator normalizations, both projected errors on every input pair and the entire real output law.
* In [Consequences.lean](Lean/StatisticalRounds/Consequences.lean), `shortBound_eq`, `Tree.compress_errors` and `error_query_iff` show that $H-uvab$ choices suffice when the output law need not be preserved.

### Attainment and the fair-bit example

`fixed_compact` and `realized_compact` prove compactness of attainable root statistics at a fixed branching bound and for countably branching protocols, respectively. `minimum_error` gives an optimizer on the bounded alphabet. `minimum_on_closed` allows any feasible closed restriction on the root statistics, and `correct_closed` verifies this condition for exact output laws. `least_threshold` gives a least feasible threshold under either correctness convention whenever the feasible set is nonempty.

For a product of two Bernoulli laws with parameters $p,q\in[0,1]$, `FairBit.tv_eq` expresses its distance from a common fair bit using clipped diagonal masses. `FairBit.lower` and `FairBit.attains` give the sharp value $\sqrt{2}-1$ and the witness $p=q=\sqrt{2}/2$. These scalar lemmas start with the product law. The paper explains why this optimization describes the zero-message example.

### From trees to polynomial constraints

[Encoding.lean](Lean/StatisticalRounds/Encoding.lean) defines `Encoding.Term` and `Encoding.Formula` with finite indexing, polynomial operations, comparisons, conjunctions, disjunctions and existential real tuples. The table and threshold are free parameters. `Encoding.magnitude_iff` encodes $d=|a|$ by $d\ge 0$ and $d^2=a^2$, giving equality even when the threshold has slack.

`Encoding.terminal_iff` and `Encoding.branch_iff` verify the two recursive cases. `Encoding.encode_correct` proves correctness for all depths. `Encoding.query_iff` adds the root constraints, including a Boolean option to require exact output probabilities. `Encoding.message_query_iff` proves that a single finite formula tests feasibility for countably branching trees of the given message depth. `Encoding.bit_query_iff` proves the analogous result for binary trees of a given bit depth with unrestricted changes of speaker.

`algebraic_least` proves that a least element of a set described by finitely many rational polynomial signs is algebraic. `algebraic_threshold` applies this result to rational tables and either correctness convention, assuming feasibility and `UnivariateElimination`. The latter hypothesis states that once all other parameters have rational values, truth of a formula with one free real parameter depends on the signs of finitely many univariate rational polynomials. The proof of attainment does not require this hypothesis.

## Scope

The development uses Mathlib's finite-dimensional linear algebra and topology, unconditional sums, compactness results and continuity of polynomial evaluation. The paper supplies the passage from interactive tape protocols to rectangles and behavioral trees, including general measurable tapes. The combined bit and message budget, public-output and honest-output variants, formula size and complexity estimates, quantifier elimination and algorithms for isolating algebraic numbers remain mathematical arguments in the paper. The Lean files verify the reduction to the stated syntax and do not implement a decision procedure.
