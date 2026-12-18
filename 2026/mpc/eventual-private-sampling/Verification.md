# Checking the private-sampling theorem

[PrivateSampling.lean](Lean/PrivateSampling.lean) imports Mathlib with [Lean 4.36.0](Lean/lean-toolchain) and the revisions in the [Lake manifest](Lean/lake-manifest.json). Unless stated otherwise, names below are relative to `PrivateSampling`. Run [check.sh](check.sh) from this directory. It calls [tests.py](tests.py), builds from source with warnings as errors, inspects the dependencies of the named results and replays the compiled module. It exports the proofs with their dependencies for the Lean kernel and the independent Nanoda checker. The allowed foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

## The premise

`Reduction.Machine` consists of six rational stochastic maps on seven states. A word violates the cutpoint when its first state has probability strictly above $1/7$. A start is safe if no word violates the cutpoint. `Reduction.Hard A` says that validity of a rational starting distribution together with existence of a violating word is not a computable predicate. The existence of such an automaton is the external input from [Rote, Theorem 1(b) and Table 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=3). The paper explains column conventions, state indexing and the empty word.

This hypothesis is an argument to the hardness theorems. No special axiom, particular set of transition entries or proof of the underlying undecidability of automata is added to Lean. The construction and its correctness for each supplied machine are independent of this hardness assumption. In particular `Reduction.Machine.realization` and `Reduction.Fixed.realization` work for an arbitrary machine.

## What to read

The main statement is `Reduction.Machine.paper`. Inspect `Reduction.FullResult`, `TapeCost`, `TapeDepth`, `Regular` and `NoTapeGap` in the same namespace. A single family witnesses linear independence of seven rational tables, the two privacy alternatives, non-enumerability, the gap obstruction and both depth estimates. `Reduction.Machine.paper_with_slack` chooses the edge probability before the family, for each positive real slack. The chosen probability is rational. The count of 169 by 22 inputs and 1,353 outputs is part of the statement.

| Claim | Where to audit it |
| --- | --- |
| Full views and termination | `TapeProtocol.record_product`, `TapeProtocol.almost_sure_iff`, `TapeProtocol.secure_iff` and `tape_achieves_iff`. Countably many transcripts and two local outputs are retained. Projection and extension by the local conditional tape preserve attainable errors for probability rows and nonempty outputs. |
| From approximate security to all paths | `Protocol.cut_error`, `Statistical.hull`, `Graph.necessary`, `Graph.hull_iff`. The formal proof uses global tests restricted to the posterior domain. Shifted tests on finite cuts handle missing branches. |
| From a safe machine to the actual law | `Reduction.Machine.clock`, `path_iff`, `solution_rat`, `payout_bound`, `exists_scale`, `sampler_mix` and `independence`. The tensor identity `Graph.normalize_tensor` and forecast recursion `Graph.prediction_rec` discharge the hypotheses of the random walk construction. `Walk.exact_walk` implements local likelihoods and proves simulation. |
| Communication | `Reduction.Machine.cheap_fixed` and `Protocol.coded_tape`. The next-message code is injective on feasible letters, with width from one to four fixed by the prefix. `Protocol.Expected` bounds every finite partial sum of nonnegative path costs. `Protocol.Tail` bounds the unfinished mass after $n$ messages by $4(3/4)^n$. |
| Both sides of the logarithmic rate | `Graph.depth_lower` and `Reduction.Machine.duration` give the explicit lower estimate for any protocol of bounded depth. The formal proof projects to block sums and uses a sup-norm distance. `Protocol.clip_tape` gives an approximation after any $n$ messages at cost at most $4n$ bits. Taking logarithms of these inequalities gives the asymptotic notation in the paper. |
| Non-enumerability and distance | `Reduction.Machine.safe_not_re` uses search for a violating word. `Reduction.Nonseparable` allows arbitrary answers outside the promise. `Gap.tape_zero_iff` and `Gap.tape_gap_iff` identify the distance alternatives. `Reduction.Machine.no_tape_gap` uses a primitive recursive verifier for rational finite protocols and simulators together with `Protocol.truncate`. |
| Smaller family | `Reduction.Fixed.sizes`, `Reduction.Fixed.realization` and `Reduction.Fixed.undecidable`. The homogeneous quadratic map gives 168 by 21 inputs and 1,344 outputs. Its weights are affine before the posterior embedding. |
| Appendix on finite laminates | `MatrixTest.Laminate` tests all real-valued functions convex on lines of matrix rank one at the actual weighted barycenter. `Graph.prescribed_iff` proves the equivalence with legal products, using `Graph.legal_jensen` for the prescribed masses. `Reduction.Fixed.laminate_iff`, `laminate_not_re` and `undecidable_laminates` give the fixed support, the promise and the computational conclusion. |
| Supplementary midpoint example from the [source comparison](Novelty.md) | `Midpoint.jensen`, `Midpoint.contract` and `Midpoint.strict_approach` treat one coordinate matrix in dimension two by two. The cost can be any nonnegative function vanishing exactly at the two atoms. The strict limit claim assumes the indicated step is allowed at both intermediate points. |

Rational data are coded by triples of naturals representing $(a-b)/(c+1)$. An arbitrary fixed ordering of the finite table coordinates or the support may be used. The rational mixture and weight maps are primitive recursive in the codes, even though the correctness promises concern only probability inputs.

## Scope of verification

The tape construction uses independent uniform real variables and measurable local rules. The program that implements a rational draw with successive fair bits and the running time of local computation are outside the proof. The geometric necessity argument uses the global version of separate convexity, which suffices for the claimed protocol consequences. The formal depth estimates apply to the explicit construction. They avoid the need to mechanize a general result on arbitrary unions of convex products. The matrix argument uses direct ambient tests and verifies their continuity. It imports no extension theorem from the geometry literature.

The [source comparison](Novelty.md), the interpretation of prior papers and attribution decisions are outside Lean. The 72 rational examples exercise the equations independently of the formal proof. Their toy machines have no special computability significance.

## Membership for a fixed matrix set

The shared [PrivateSampling.lean](../eventual-private-sampling/Lean/PrivateSampling.lean) uses the namespace `PrivateSampling.Reduction.Fixed`. Given `Hard A` for a machine `A`, `fixed_matrix_set` proves that the 1,344 matrices are rational and distinct and the rational point predicate is not recursively enumerable. Each of the 378 entries of the query may vary independently.

* `inFunctionalHull` quantifies over real functions convex along all lines of rank-one direction. `slice_iff` identifies the old test on the synchronized slice.
* `readMatrix_onto` covers all rational matrices for any enumeration of the entries. `pad_prim` supplies the primitive recursive map to those codes. `ambient_not_re` reduces the earlier block predicate `matrix_hull_not_re` to the unrestricted one.
* [Rote's Theorem 1(b)](https://doi.org/10.4230/LIPIcs.MFCS.2025.86) supplies the existence of the machine outside Lean. Run `sh check.sh` in [eventual-private-sampling](../eventual-private-sampling/) to check the shared result.
