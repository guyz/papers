# Scope of the Lean verification

All names in the fixed-table development are in `Fairness8`. The single file [Lean/Fairness.lean](Lean/Fairness.lean) imports Mathlib. Run `sh check.sh` from the distribution root for the arithmetic tests, build, replay, export and independent kernel check. The file contains 35 `#print axioms` checks. Lean 4.36.0 accepted the assembled file with warnings as errors, and `leanchecker` replayed it. The named results use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The package pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Table and exact hybrid

`Table` has nonempty finite input sets X and Y, finite local output types I(x) and J(y), and a nonnegative rational joint law at each input pair with its normalized marginals. Joint draws can have zeros, dependence and distinct outputs. Each retained local label must have positive marginal probability for at least one peer input. Restricting the alphabets to these labels is a preliminary mathematical convention. `Table.point` covers deterministic functions with these output ranges.

* `scores_iff` proves that `Passes C D N`, meaning kC = Dh = 0 implies kNh = 0 over the rationals, is equivalent to N = CS + RD. `Table.passes_iff` gives the bounded-score form with independent uniform inputs.
* `release_iff` and `Table.certificate` construct a positive rational r and both substitution matrices H and K. `Table.legal`, `Table.marginals`, `Table.alice_stop` and `Table.bob_stop` establish the laws and stopping identities.
* `Table.plan` draws one schedule ahead of time with hazard r/(1+r). `viewA` and `viewB` implement the two ordered releases and rollback. `Table.alice_schedule` and `Table.bob_schedule` analyze this same schedule. `Table.simulateA` and `Table.simulateB` include initial backups, optional blocking after receipt, fresh honest fallback and the joint law of the entire recorded local view and honest output. A `Behavior` chooses from the received history, and its arbitrary terminal record can retain all fixed local material and the trace. A `Query` consists of one submitted input and a continuation that sees only the corresponding local ideal output.
* `Table.hybrid_iff` proves `Passes t.C t.D t.N ↔ ∃ r H, t.Hybrid r H` for this schedule family. The forward direction allows any finite rational prior on the corrupt input and local strategy. One simulator must work for every honest input and every rational joint test. `Table.honest_correct` bounds the honest error on [0,1] tests by (1+r)⁻ⁿ for every horizon n. The converse uses two one-round Alice policies, one releasing only on a selected label and the other always refusing. `Table.select_delta` and `Table.kill_joint` eliminate the ideal and dummy terms without assuming the certificate.

## Necessity for arbitrary ordered protocols

`Protocol` uses independent finite rational tapes, local deterministic state machines, a fixed public sender at each of L slots, silence as a possible message and an optional local output. `Protocol.stable` derives invariance of the sender's own silent continuation, and `Protocol.start` factors the initial expectation. `Protocol.chargeA` and `Protocol.chargeB` identify the two differences in the telescope with the corresponding attacks.

`Table.Tested` assumes signed test loss δ for honest correctness and η for six particular corruptions under independent uniform inputs. These are immediate silence on each side and two variants of a uniformly chosen slot on each side. The corrupt sender may release one more message with probability 1/2 or (1+score)/2. The ideal comparisons retain the honest output, allow failure and require one substitute-input distribution independent of the honest input. Tests and local scores have absolute value at most one.

`Table.necessary_bound` gives |E[kh]| ≤ δ + 8Lη + η² for every pair of null scores. `Table.obstruction` gives a fixed pair and positive rational lower bound when the matrix test fails. `Table.necessary` derives the test from `Table.Vanishing`, which asks that the displayed error be arbitrarily small for each fixed pair. This argument does not restrict the protocol to the schedule family.

## Packets and finite randomness

`Packet.correct` and `Packet.hide` prove decoding and independence of the full outbound vector for independent uniform masks and tag tables in finite abelian groups. `Packet.forgery`, `Packet.altered` and `Packet.integrate` give a single 1/|T| loss for the first attempted change, allowing any bounded continuation after a successful guess. The attempt can inspect every supplied packet. `Table.senderA` and `Table.senderB` combine this comparison with the exact simulations.

`Bits.trial` represents any finite rational choice by a fair bit block with rejection probability at most 1/2. `Bits.Calls.compile` gives error d·2⁻ᵐ for d adaptive choices capped at m trials each. `Table.prepare_calls`, `Table.simulatorA_calls` and `Table.simulatorB_calls` give d = 2n+2. `Table.compile` provides a common certificate, authenticated hybrid and bounded binary programs for every n and m.

`Packet.transfer` accepts adjacent game advantages εᵢ for the chosen test, with the last game explicitly equal to the packet experiment. The chain can be empty. `Table.correct_bits` bounds honest loss by Σ εᵢ + (2n+2)·2⁻ᵐ + (1+r)⁻ⁿ. `Table.securityA` and `Table.securityB` bound joint [0,1] test loss by Σ εᵢ + 1/|T| + (4n+5)·2⁻ᵐ. In each corruption the simulator is selected before the honest input and test. These packet bounds are pointwise in the local submitted input and strategy, with the visible outbound vector averaged explicitly.

## External steps

Lean proves finite probability and algebraic statements. The following steps belong to the paper's cryptographic argument.

* Identify a static malicious execution with the local strategy, retained auxiliary state and first attempted change in the packet game. This uses the preparation interface, fixed encoding and decoding, and termination on the first missing or invalid release. Independent incoming keys and the corrupt tape can be fixed in this reduction.
* Instantiate the uniform masks and tags by bit strings, implement the fixed finite tables, and show efficient running times. The binary bounds count random blocks along each branch. They do not certify circuit size, uniformity or machine code.
* Supply maliciously secure preparation with abort, its implementation from the assumed OT primitive and the sequential composition argument justifying adjacent advantages in the full retained context. The formal transfer theorem adds the supplied advantages. It does not assert the security of OT.
* Relate computational correctness and security to the six finite tests, including efficient approximation of the attack coins, and derive the asymptotic negligible errors from the finite estimates. No computational hardness axiom is imported.

## Growing tables

The separate file [Approximate.lean](Lean/Approximate.lean) imports Mathlib. In `Approximate`, `stopping` linearizes the error term. `clip` bounds the coefficient and residual from one entry of the singular basis. `release` computes the signed discrepancy from the centered identity. `refuse` bounds the effect of refusal and `survival` sums the weights. The manuscript proves the singular-basis decomposition, uniform recovery by linear programming, full asymptotic security argument and the two families. [extension.py](extension.py) checks all 682 Boolean tables with one to three rows and columns, and both families at 64 sizes.
