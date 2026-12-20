# What Lean checks

The main theorem is [`RankSampling.private_exact`](Lean/RankSampling/PrivateCost.lean). For a nonnegative matrix of total mass one and minimum nonnegative rank $r$, a binary protocol can realize the constructed law with a common output and exact transcript simulation for either party at worst-case depth at most $B$ if and only if
$$
 2+\lceil\log_2 |I|\rceil+\lceil\log_2 |J|\rceil+\lceil\log_2 r\rceil\le B.
$$
Here $I,J$ are the finite nonempty row and column sets. Put $d=\lceil\log_2 |I|\rceil+\lceil\log_2 |J|\rceil$. The theorem takes a finite set $L$ of size $2^d$ and an embedding of $J$ into $L$. The proof works over any linearly ordered field, in particular the rationals and reals. The rank hypotheses are an explicit factorization predicate and its minimality. A separate theorem, `minimum`, supplies a minimal rank for any nonnegative matrix.

## The formal model

[`Binary`](Lean/RankSampling/Binary.lean) records a finite public tree. Each node chooses a bit with a probability in the unit interval that depends only on the speaker's input at that node. The two child transcript spaces are disjoint, even when their outputs coincide. A leaf carries a common label. A leaf may occur before the budget runs out.

[`PrivateBits`](Lean/RankSampling/Privacy.lean) requires two simulators. Given a local input and the common output, each simulator returns a probability distribution on transcripts. Multiplying it by the prescribed output probability must reproduce the exact joint law of output and transcript at every input pair. Summing over transcripts gives correctness.

For any strictly positive target $C$, `private_multipliers` proves the fixed-tree test. There must exist nonnegative constants $c_t$ summing to one over the transcripts for each label. On inputs $i,j$, the probability of transcript $t$ with label $z$ must equal $c_t C(i,j,z)$. These conditions suffice for simulation, and both simulator equations together force them.

For a table $p_z F_i(z)G_j(z)$, `private_iff` assumes strictly positive factors and reference inputs on which the respective factors are one. The two simulator equations force the probability of every transcript with label $z$ to be its reference probability times $F_i(z)G_j(z)$. Conversely, the reference transcript distribution conditioned on $z$ supplies a simulator for either party. Labels with $p_z=0$ are permitted. The simulator is arbitrary there because the joint law vanishes. This covers the construction's zero cells, whose labels the paper omits.

[`Flow`](Lean/RankSampling/Likelihood.lean) records the chain rules for the prefix likelihoods, with initial likelihood one and the prescribed product likelihood at each leaf. `Binary.flow` recovers the equations by summing over individual transcripts below a prefix. It removes branches of reference probability zero. `Flow.realize` constructs a binary protocol from those equations. [`Tree`](Lean/RankSampling/Tree.lean) then represents the reference law by its expectations on functions of a label. The two children of a split agree on the conditional means of one party's coordinates.

### Private records

Two [separate lemmas](Lean/RankSampling/Records.lean) concern private records. Given product supports at a transcript, `common_label` derives a single output label from agreement on all pairs of consistent records. For finite records, `records_iff` assumes that transcript probability has the form
$$
 w_{ij}(t)=\left(\sum_r a_i(t,r)\right)b_j(t)
$$
with nonnegative local weights $a_i(t,r)$. It proves equivalence between transcript simulation and simulation of the joint weights $a_i(t,r)b_j(t)$ on transcript and local record. The reverse construction draws the local record conditionally using only $i$ and $t$. The lemma applies again with the parties exchanged.

The exact-cost theorem uses the common-label transcript model directly. The paper derives the product support and weight hypotheses from independent tapes. Lean does not model tape execution, infinite record spaces or the implementation of field-valued choices by fair bits.

## Theorem map

All names below are in the namespace `RankSampling`.

| Argument | Checked declarations |
| --- | --- |
| Split identities and binary serialization | [`Tree.prod`, `Tree.support`, `Tree.ignore`, `Tree.choose`](Lean/RankSampling/Tree.lean) |
| Reference law and weights | [`wide_probability`, `block_target`](Lean/RankSampling/Design.lean) and [`target_weights`, `weight_nonneg`, `weight_sum`, `balanced_target_aux`, `target_row`, `target_right`](Lean/RankSampling/Upper.lean) |
| Finite binary protocols and transcript likelihoods | [`Binary.probability`, `Flow.realize`, `Binary.flow`](Lean/RankSampling/Binary.lean) |
| Transcript and local-record simulation | [`private_multipliers`, `Private.ratios`, `Ratios.private`, `private_iff`](Lean/RankSampling/Privacy.lean) and [`common_label`, `records_iff`](Lean/RankSampling/Records.lean) |
| Likelihoods and reference inputs | [`Flow.sound`, `Tree.flow`, `compilation`, `tree_recode`](Lean/RankSampling/Likelihood.lean) and [`channel_iff`](Lean/RankSampling/Channel.lean) |
| Forced continuation and factorization at the first fixed sign | [`balanced_of_mixed`, `cell_half`, `column_mean`, `each_slot`, `remaining`, `block_rank_one`](Lean/RankSampling/Stopping.lean) |
| Rank and depth accounting over the entire prefix partition | [`stopping_bound`](Lean/RankSampling/Lower.lean) and [`bound`](Lean/RankSampling/Exact.lean) |
| Construction from a normalized factorization | [`component_tree`, `mixture_target`, `construction`](Lean/RankSampling/Construction.lean) |
| Normalization and identity padding | [`lowRank_iff_mixture`, `lowRank_diag_iff`, `normalized_diag_iff`](Lean/RankSampling/Padding.lean) |
| Exact depth and rank-threshold decision | [`exact_cost`, `budget_iff`, `padded_iff`](Lean/RankSampling/Exact.lean), [`protocol_exact`, `protocol_reduction`, `one_bit`, `example_cost`](Lean/RankSampling/Window.lean) |
| Exact depth and reduction with transcript simulators | [`private_protocol`, `private_exact`, `private_reduction`, `private_one_bit`](Lean/RankSampling/PrivateCost.lean) |
| Compactification of rational polynomial solvability | [`Cube.den_ne`, `Cube.fit`, `Cube.scale`, `Cube.rational_iff`, `Cube.real_zero`](Lean/RankSampling/Arithmetic.lean) |

For a nonzero matrix, `private_one_bit` assumes a positive padding size $t$ and $2^b=k+t$, with $k\le t$ and at most $2^b$ original rows. It proves the precise budget test for every $B$. The optimum for the normalized padded matrix is $2+d+b$ when the original rank is at most $k$ and one more otherwise. Here $d$ is computed from the padded dimensions.

The theorem `example_cost` specializes the general calculation to any nonnegative $6\times11$ matrix with supplied minimum rank five or six. It computes the depths after adjoining a $3\times3$ identity block. The published rank bounds on the specific matrix are external to the formalization. The construction shows how to group the choices into four messages in the paper. Lean charges bits and places no limit on the number of speaker changes.

The cube argument handles a finite list of monomials with integer coefficients. The supplied degree bound must dominate each total degree, and the real-zero result assumes a positive degree bound. The proofs of universality, rational Diophantine undecidability and the rank bounds from the literature are external. The paper gives the effective encodings, complexity and fixed-size arguments. Lean checks the mathematical transformations listed above.

## Reproduction

Use Elan with the release pinned in [lean-toolchain](Lean/lean-toolchain), Python 3 and the Mathlib revision in [lakefile.toml](Lean/lakefile.toml). From this directory run

```sh
sh check.sh
```

The script uses the Mathlib cache if needed. It builds all local modules in a temporary directory, checks the dependencies reported by [the entry point](Lean/RankSampling.lean) and replays the proof declarations. The only allowed foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The full checks require the Lean 4.36.0 tools `leanchecker`, `leanexport` and `nanoda_bin`. For ordinary elaboration alone, run `lake build` in the Lean directory.
