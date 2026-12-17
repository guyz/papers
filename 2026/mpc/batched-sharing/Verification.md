# Verification guide

The module [VectorSharing.lean](Lean/VectorSharing.lean) imports Mathlib alone. All declarations described below belong to `MultilinearSharing`. Binary logarithms in the text correspond to natural logarithms divided by `Real.log 2` in the exponent estimates.

## Start at the result

* `tradeoff` quantifies over any finite field. It chooses positive constants $B,C$ before $n,\theta$, then a common positive integer $d$ before the access structure. The bounds are $d\le C2^{B\theta n}$ and normalized total length at most $C(n+1)2^{(1/2-(1/2-0.34533)\theta)n}$. At $\theta=1$ it also supplies $C2^{0.34533n}$ for this same $d$. The more general `LocalRate.tradeoff_of_rate` permits any exponent strictly greater than 0.345326.
* `LocalRate.capped` chooses $d\le2^{\rho n}$ for every $n$ for any prescribed $\rho>0$. It uses a scalar construction on the finite initial range. Both results cover monotone predicates rejecting the empty coalition, including the degenerate identically false predicate.
* `Universal` gives a common integral bound on the number of share vectors. In `Scheme`, the linear dealer acts on the product of the secret space and a finite uniform tape space. Each share vector has the secret dimension. The label map allocates each vector to its player. An authorized decoder can tolerate arbitrary values in the unavailable slots. For unauthorized coalitions, counts of tapes giving each event on the entire observed vector are equal for every pair of secrets. Division by the common positive number of tapes gives perfect privacy.

## From the local construction to the dealer

1. `LocalRate.local_rate` constructs both supported expansions with equal values on comparable pairs. Its only size assumption on the field is $|K|\ge2^H$. The integer proof uses segment lengths divisible by 20, rational bounds for logarithms and a counting proof for the lists covering the prescribed profiles. It uses Lagrange interpolation at distinct field points. The segment price estimate is uniform over the two orientations. The recursive construction uses the potential inequality `balance_step`, sums lengths after zero extension and pads both expansions to their combined length. This last factor of at most two is absorbed in $H$.
2. `Cyclic.diagonal` and `Cyclic.commute` verify the commutation identities on functions indexed by a power of `ZMod p`. The raising shift wraps modulo $p$. The characteristic makes the lowering coefficient zero at the wrap. `Cyclic.read_blend` extends the table identity to signed coefficients of unit sum. `Cyclic.dimension` counts $p^{m2^H}$ coordinates.
3. `ordinary`, `last_budget` and `nest_budget` maintain the two oriented expansions and a decomposition of their difference into products of operators. In `outer` each product is charged to a player present on the row and absent on the column. In place of telescoping each word at once the proof uses the ordered product identity at each commutator. The bound before simplification is $(2C_H)^m(mH2^H+s)2^{\lceil s/2\rceil}$ products.
4. `certified` assigns one vector per product. It corrects one independent pad to make the sum of all pads equal the secret. For each unauthorized column, a translation of the full random tape is a bijection preserving all visible shares. `fixed_extension` uses a degree-$H$ extension and counts the exact dimension $Hp^{m2^H}$ over the base field.

## Comparisons and external inputs

`Sharing` permits unequal finite share spaces. `matrix_certificate` realizes the image-rank bound of the paper. `rank_comparison`, `rect_rank` and `Universal.rank_bound` give the supported rank comparison including change of field. `Sharing.pad` proves the factor-two guarantee for every prescribed larger dimension. `Sharing.span` extracts a scalar monotone span program with at most the total number of field elements as rows. `Sharing.scalar_lower` transfers any supplied row lower bound. The almost-all counting estimate is [Nir's Theorem 1.8](https://eccc.weizmann.ac.il/report/2026/146/). It is used only for the converse and separation. No scalar lower bound is a hypothesis of the construction.

## Checks

[check.sh](check.sh) treats Lean warnings as errors and verifies every printed axiom list against the subset of `propext`, `Classical.choice` and `Quot.sound`. It replays the module with `leanchecker`, exports the indicated declarations with transitive dependencies, then uses `leanchecker --from-export` and `nanoda_bin` with a strict allowlist. The pinned Lean toolchain is 4.36.0 and the Mathlib commit is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

[tests.py](tests.py) separately clears denominators in nine comparisons with 0.345326 and compares integer products. It enumerates all 1, 4, 18 and 166 proper monotone policies on one through four players, both local orientations and the fields of two and three elements. It assembles and factors the player matrices and tests their supports, identity sum and cost. These finite cases and the [source comparison](Novelty.md) are separate from the formal proofs.
