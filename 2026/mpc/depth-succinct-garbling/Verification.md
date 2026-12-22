# What the garbling proofs check

The [paper](Depth_Succinct_Distributed_Garbling.pdf) gives the protocol and its security proof. The following Lean files check specific mathematical steps. Appendix A relates the definitions to the paper.

| Source | Statement and hypotheses |
|---|---|
| [Algebra.lean](Lean/Algebra.lean) | In a commutative ring, `product`, `switch` and `linear` give the share differences for exact labels, an old noisy equation and a linear combination, respectively. `read` proves the complete row equation from digit reconstruction, a weighted selector and the parent equations. `reprogram` checks the row substitution. `refresh` proves the integer quotient identity for a positive rounding step when the low digit stays inside its interval. |
| [Dyadic.lean](Lean/Dyadic.lean) | `route` and `sides` locate the unique split of two ordered time indices in the padded tree. `bundleCount` assumes distinct in-range pairs. `allBundles` bounds the padded slots at positive width. `twoLegs` uses separate bounds on the two lists and equal occurrence counts. The joint direction count in the paper is sharper. |
| [Packed.lean](Lean/Packed.lean) | `roundBound`, `decode`, `centerExact`, `bitPlane` and `digits` check signed rounding, decoding inside the error margin, centered recovery, a signed bit convolution and binary reconstruction. `scaledProduct`, `switchRow` and `keySwitch` verify phase identities. `digitError`, `switchError` and `productError` require an abstract coefficient norm satisfying explicit inequalities and bounds on the individual terms. |
| [Protection.lean](Lean/Protection.lean) | Over a finite characteristic-two field, `discrepancy`, `three_roots` and `badSalts_card` bound the accepting salts for a nonzero change. `answer_eq`, `exclusions_card`, `agreement` and `first_accepted_change` compare adaptive queries to a fixed execution rejecting all changes. `adaptive_count` assumes a finite sample space with uniform marginal salts and a fixed strategy. It bounds the fraction of samples accepting any changed record in $t$ checks by $2t/|K|$ for field $K$. |

These names use the namespace of the respective file. The first three modules import Lean's standard library. The fourth uses Mathlib for characteristic two, field laws, finite sums and ring normalization. The pinned revision is in [lakefile.toml](Lean/lakefile.toml).

## Verification procedure

Run `sh check.sh` in this directory. The script compiles fresh copies in a temporary directory with Lean 4.36.0 and warnings treated as errors. It audits the axiom dependencies of 41 named theorems, replays the modules with Lean's checker and sends the same export to the Lean kernel and Nanoda. It permits `propext`, `Classical.choice` and `Quot.sound`.

The [label tests](checks/check_labels.py) check lifting and rounding boundaries, reader reuse, all selections in a small circuit, repeated output occurrences and the agreement of the two correction formulas. The [packed tests](checks/check_trace.py) check bit-plane products, refresh arithmetic, key changes, routing and padding. They use small parameters and fixed seeds for reproducibility.

The paper supplies the full correctness and simulation arguments, the application of the salt bound to protected records, composition of the bounded calls, the ring and transform implementation, the compiler and its asymptotic analysis. The computational assumptions and prior results are stated in the paper. Passing these checks alone cannot establish the cryptographic theorem.
