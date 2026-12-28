# Lean verification for the MPC collection

The following papers each contain an independent Lean project with pinned dependencies and a script that replays the proofs and checks the exported declarations with Lean and Nanoda.

| Paper | Proof guide |
|---|---|
| [Linear Communication for Paired Binary Inner Products in the Random Oracle Model](paired-inner-products/) | [Binary tensor packing, the finite adaptive privacy experiment and private reconstruction](paired-inner-products/Verification.md) |
| [Actively Secure MPC with Linear Communication and Quasilinear Computation in the UC Hybrid Model — From $n^2\log n$-Bit to $n\log n$-Bit Prime Fields via CRT](active-crt/) | [Adaptive statistical UC for concurrent three-service sessions, circuit compilation, honest completion and the traffic bound](active-crt/Verification.md) |
| [Depth-Succinct Distributed Garbling for Arbitrary Boolean Circuits](depth-succinct-garbling/) | [Authentication, routing, packed arithmetic and adaptive checks](depth-succinct-garbling/Verification.md) |
| [Simultaneous Chosen-Input VOLE and Outer Products from Ring-LWE](ring-vole/) | [Coordinate reading, exact conversion error, packing and table identities](ring-vole/Verification.md) |
| [Deciding Statistical Security in Bounded-Round Two-Party Computation](statistical-rounds/) | [Compression, optimal error, simulation and the polynomial encoding](statistical-rounds/Verification.md) |
| [Rational Probabilities and the Communication Cost of Private Sampling](rational-private-sampling/) | [Exact cost, rank reduction, privacy and the bounded polynomial transformation](rational-private-sampling/Verification.md) |

## Partial Lean proofs for private sampling and fairness

Each paper’s appendix gives the hypotheses and names of the checked statements. The linked directories give the commands to reproduce the checks.

- [Arbitrary Repetition Thresholds for Perfectly Private Sampling](repeated-private-sampling/) — Nine Lean declarations cover the algebra and the four integer coupling certificates. The proof of privacy and the threshold argument are in the paper.

- [Complete Fairness for Three Parties and at the Half-Corruption Threshold](three-party-fairness/) — Eight Lean declarations cover score identities and the removal of corrupt sets. The paper gives the protocols and simulation arguments.

- [How Long Must Perfectly Private Sampling Take?](private-sampling-complexity/) — Twelve Lean declarations verify local algebra and counter estimates. The paper gives the tail bounds and the reductions.

## Fourth MPC release

Lean now proves that every monotone access structure rejecting the empty set admits perfect one-bit sharing with at most $(9/7)^n 2^{o(n)}$ total bits. The proof constructs the individual shares and bounds their total length. For random Boolean tables it also derives the bit OT lower bound from local protocol actions, correctness and passive privacy. For growing two-party tables it proves the matrix criterion and release estimates and identifies the hypotheses needed for computational security.

The table links to the theorem names and hypotheses for the six papers with extended verification.

| Paper | What the proofs establish | What the paper supplies |
|---|---|---|
| [Statistical sampling](statistical-private-sampling/Verification.md) | The nine-output separation, a protocol of depth at most $2\lceil\log_2(9/\varepsilon)\rceil+9$ and a logarithmic lower bound on expected messages. | The conversion of local rational draws to fair coins. The formal implementation uses real random tapes. |
| [Bit oblivious transfer](bit-ot/Verification.md) | The random-table lower bound including adaptive transfers in both directions, mask simulation, replay, noisy observation and conditional counting. Also the explicit finite bound under local equations. | The convention of padding a finite tree with silence and dummy calls. For explicit tables, the local model reduction, efficient encoding, field and asymptotic parameter choices. |
| [One-bit secret sharing](one-bit-sharing/Verification.md) | The full asymptotic policy theorem, including the shared syndrome, binary encoding, reconstruction, joint privacy and $\log_2(9/7)<0.362571$. | A different choice of growing block size and finite cost estimates. Lean fixes the block size after choosing the exponent slack. |
| [Two-party fairness](two-party-fairness/Verification.md) | The growing-family score criterion, rational witnesses, stopping tests, actual substitute laws and history-dependent release bounds. Security follows conditionally on admissible reductions. | Efficient LP recovery, the reduction of machine security to the stopping tests, and the implementation and composition of malicious preparation from OT. |
| [Undecidability of private computation](eventual-private-sampling/Verification.md) | For a fixed set of 1,344 matrices, no algorithm recognizes exactly the rational points of its rank-one convex hull, given a hard automaton. | Existence of the hard automaton by Rote's theorem. |
| [Rank-one convex hulls](rank-one-hull/Verification.md) | The same fixed-set proof for unrestricted rational queries, shared with the previous paper. The 24-point example has a separate proof. | The hard automaton is used only for the larger fixed set. |

## Reproduction

Extract the entire archive or clone this release. Run `sh check.sh` inside each of the six directories. Keep both sampling directories together. The statistical proof imports the companion file directly. The fixed-set result is checked by the private computation script.

The eight modules export 380 named declarations, including 61 additions since the third release. Each script checks for disallowed proof shortcuts, examines the axiom reports, replays the module and checks the export with Lean 4.36.0 and Nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The counts describe the exports. They do not measure the fraction of a manuscript verified.
