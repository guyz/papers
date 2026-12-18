# Verification of Statistical and Perfect Privacy in Two-Party Sampling

[Paper](Statistical_Privacy.pdf) · [Lean source](Lean/SamplingGap.lean) · [Reproduction script](check.sh)

Run `sh check.sh` with the sibling [eventual-private-sampling](../eventual-private-sampling/) directory in place. [SamplingGap.lean](Lean/SamplingGap.lean) imports `PrivateSampling`, built from source against the same pinned Mathlib. All names below are relative to `SamplingGap.Nine`.

## Lower bound

* `model` and `floor` verify the table, uniform prior, positive marginals, Bayes identities and floor. `marks` checks both potentials on every target.
* `next_step` and `report_step` prove the two local inequalities on unnormalized vectors. `keep` and `growth` compare a shallow cut to a deeper cut. `terminal` uses the product discrepancy. `axis` uses the projection of Alice's simulator to control the on-axis mass. `budget` applies the companion theorem `Protocol.cut_error` at the explicit floor.
* `tail` assumes termination on each input and simulation error at most $\varepsilon$. On any finite cut of depth $n$, the missing mass is at least $1/2-(48150002+48150000\cdot 5^{n+1})\varepsilon$. `depth_cost` gives the resulting truncated lower bound. `impossible` excludes perfect simulation in this model. `tape_impossible` applies `tape_perfect_iff` to exclude it on measurable tapes.

## Upper bound

* `Splits` records a binary posterior tree, its depth limit, masses and successful mark totals. `stage` and `construction` construct these trees at all depths. `recurrence`, `dominated`, `total` and `deficit` compute their exact truncation properties, using parity-dependent closed forms.
* `implement` gives a local split on a positive prior. `matching` checks the weights on a finite successful fiber given its mass. `repair` and `arbitrarily_small` prove exact completion of every input row and arbitrarily small residual mass. The statement quantifies over finite trees and repair distributions.
* `compile` implements each split by a binary fork, including zero-mass branches. On failure Alice reveals her input in two bits and Bob samples and sends the label in four. `Plan.draw` proves the binary draw by induction on the depth with a support-size bound.
* `Plan.Ready.exact_law` proves the exact joint output law. `Plan.overlap` and `Plan.Ready.secure` bound the distance from the simulator by the failure mass. `binary_tapes` uses `Protocol.to_tape_sharp` to give full simulated views, exact agreement and law, and depth at most $2\lceil\log_2(9/\varepsilon)\rceil+9$ for every positive error. `nine_outputs` proves rationality, the lower bound on all entries, statistical privacy and the impossibility of perfect privacy together.

## Expected length

For $0<\varepsilon\le 5^{-30}$, `logarithmic` gives a finite partial sum of length times transcript probability at least $\log_5(1/\varepsilon)/16$. Under uniform independent inputs, `expected_messages` proves the same bound on a finite subsum using probabilities of the terminal tape events. It assumes a countable message alphabet, almost-sure termination and the two view simulation guarantees. It requires no integrability or exact output hypothesis.

The upper bound uses independent uniform real tapes. The implementation of a local rational draw with independent fair bits is described mathematically. The Python calculation checks the first 64 truncations independently.
