# Lean verification in the third MPC release

The sampling paper now has a proof of its separation on measurable private tapes. Lean checks the exact output distribution, the simulation error for each party and both communication bounds. The binary repair step uses six bits. Alice sends her input and Bob sends the sampled label.

The table links to the theorem names and hypotheses for each of the six updated papers. Each paper can be read independently of Lean.

| Paper | What the proofs establish | What the paper supplies |
|---|---|---|
| [Statistical sampling](statistical-private-sampling/Verification.md) | The nine-output separation, a protocol of depth at most $2\lceil\log_2(9/\varepsilon)\rceil+9$ and a logarithmic lower bound on expected messages. | The conversion of local rational draws to fair coins. The formal implementation uses real random tapes. |
| [Bit oblivious transfer](bit-ot/Verification.md) | The finite explicit lower bound under local consistency and privacy equations. For random tables, list counts, second moments, posterior estimates and numerical constants. | The translation from adaptive protocols, efficient parameter choices and the full random-table information argument. |
| [One-bit secret sharing](one-bit-sharing/Verification.md) | Reconstruction and joint privacy under the stated source hypotheses, rank and covering estimates, simultaneous real price bounds and $\log_2(9/7)<0.362571$. | Composition for arbitrary access rules, encoding costs and rounding at the improved rate. The complete policy theorem in Lean still has exponent 0.464. |
| [Two-party fairness](two-party-fairness/Verification.md) | Both directions of the quantitative matrix criterion, finite release-error estimates and the growing Boolean examples. | Efficient uniform algorithms and the reduction to the computational security model. |
| [Undecidability of private computation](eventual-private-sampling/Verification.md) | For a fixed set of 1,344 matrices, no algorithm recognizes exactly the rational points of its rank-one convex hull, given a hard automaton. | Existence of the hard automaton by Rote's theorem. |
| [Rank-one convex hulls](rank-one-hull/Verification.md) | The same fixed-set proof for unrestricted rational queries, shared with the previous paper. The 24-point example has a separate proof. | The hard automaton is used only for the larger fixed set. |

## Reproduction

Extract the entire archive or clone this release. Run `sh check.sh` inside each of the six directories. Keep both sampling directories together. The statistical proof imports the companion file directly. The fixed-set result is checked by the private computation script.

The eight modules export 319 named declarations, including 124 additions since the second release. Each script checks for disallowed proof shortcuts, examines the axiom reports, replays the module and checks the export with Lean 4.36.0 and Nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The counts describe the exports. They do not measure the fraction of a manuscript verified.
