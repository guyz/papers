# Formal coverage

[RandomOT.lean](Lean/RandomOT.lean) is the combined proof. All names below are in namespace `RandomOT`. The development works with a single execution, independent finite uniform randomness, classical query trees and event probabilities. A test is fixed, so randomized tests are covered by averaging. The two final security statements have no hypothesis equating intermediate probabilities or prescribing the desired advantage.

## Main theorems

| Endpoint | Inputs and conclusion |
| --- | --- |
| `Layout.always_accepts` and `Layout.random_OT` | Start with arbitrary complete leaf and checking tapes. Honest equations pass for every secret and checking selection. Uniform flips and output cells give a joint law of uniform choices, pairs and their selected entries, for any fixed original choice vector. |
| `Analysis.Bob.security` | One adaptive strategy interleaves setup, commitment and output queries. Input is a typed setup plan with a ranked forest, an injection of tagged addresses, distinct gate occurrences, and a bijective decoding of disjoint terminal coordinates. Hidden calls number at most P. Combined prefix and visible log size is at most P+Q, and commitment and pre-opening output row logs have size at most Q. The theorem links raw gates, simulated gates, the delayed digest and programmed branches for the same strategy. |
| `Analysis.ReceiverSession.security` | One adaptive strategy interleaves commitment and output queries. The chosen setup may supply arbitrary streams, packets and a function W of the secret. Setup oracle and private coins can be fixed. The log bounds in `ReceiverSession.Limited` are Q on the commitment reads, output prefix and each predecision plus final cell log. Extraction, the change of column and the final coupling are proved on this strategy, including the delivery test. |
| `Cost.traffic` and `Cost.improvement` | The charged budget is at most 32Nλ/k^(1+ε) + 5000λ²k^(5/2) for k ≥ 16, λ = 2^k and ε = log₇(24/23). Its ratio to Nλ/k tends to zero for any batch sequence eventually at least λk⁴. |

Both security statements assume k ≥ 16, P ≥ 1 and P,Q ≤ 2^(λ/4). They bound absolute event probability difference by 36/2^(6⌊λ/4⌋) and the scheduled communication budget as above. P bounds honest setup calls, and Q includes external preprocessing and later queries. Output rows may be revealed more broadly in the proof than by ordinary point queries. Both ideal experiments use a local answer table, with earlier hits charged. The release does not assume a globally shared unprogrammable oracle.

## Proof map

* `Base.gadget_valid` constructs the quadratic forms on eight bits. `Base.tensor_packing` proves the binary identity at arbitrary depth. `Base.run_labels` and `Base.setup_bound` give the stacked labels and circuit recurrence. `Layout.base_count` bounds the ideal batch.
* `Gate.correct`, `Tree.recover_all`, `Tags.opposite` and `Tags.missing` verify gate evaluation, punctured recovery and its connection to the tagged oracle. `Gate.Stage.prefixed_security` covers selections made after an adaptive prefix. `Layout.stream_ports` and `Layout.uniform_streams` verify the terminal coordinates and reindex their random bits.
* `Batch.correlation`, `Layout.bit_encode` and `Layout.packet_count` connect the packed binary data to the matrix relation and correction count. `Check.mask_uniform`, `Check.SenderSession.mask_first` and `Check.SenderSession.security` allow β and the challenge to depend on the packets and later reads.
* `Commit.hide_nonce` and `Commit.extract_change` prove the two digest bounds. `Joint.agree` links the verified receiver to the original opening on the same tapes. `Analysis.Bob.Run.security` first gives a three-view proof. `Analysis.Bob.security` constructs all three views and discharges their consistency conditions.
* `Check.locator_exists`, `Check.locator_recovers` and `Check.decode_correct` cover simultaneous decoding. `Check.Setup.verify_bound` and `Check.Setup.common` establish the exception estimate and equality across all accepting secrets. `Check.Receiver.hit_bound` and `Check.Receiver.coupling` include queries after delivery. `Check.Receiver.read_pairs` relates selected and opposite values to branch order.

## Boundary

The sole import is Mathlib. The proof uses finite sums, fields of characteristic two, finite vector spaces, polynomial interpolation, degree bounds and real limits. The formal statements quantify over typed messages, local base transfers, a setup interface and bounded adaptive tests. The paper identifies the concrete wiring of the circuit with the setup plan and explains how to turn classical algorithms into the finite strategies. Polynomial work, field construction algorithms, rounding the requested security parameter, and literature comparisons are paper arguments. No runtime implementation or concrete cryptographic primitive is certified.

Run [check.sh](check.sh) to rebuild, inspect all 77 named assumption sets, replay the module and check the transitive proof export with the Lean kernel and Nanoda. The only admitted foundational declarations are propext, Classical.choice and Quot.sound.
