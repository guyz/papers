# Comparison with prior work

Checked on December 15, 2026. The comparison concerns total communication to generate independent random one-out-of-two OTs in large polynomial batches. Internal key length, hash output length and the logarithm of the query bound all grow linearly in the security parameter. A local batch of O(λ) string transfers is charged to the construction. The stand-alone simulator supplies a programmable classical oracle and handles one static corruption with abort.

## Closest comparisons

| Source | What the comparison supports |
| --- | --- |
| [Ishai, Kilian, Nissim and Petrank](https://doi.org/10.1007/978-3-540-45146-4_9) | The familiar matrix expansion sends order λ bits per transfer. It provides context for the matrix equation. |
| [Roy, SoftSpokenOT](https://opencryptology.org/2022/192) and [the full treatment](https://opencryptology.org/2022/192/versions/20260428T172000Z.pdf#page=22) | The advertised parameter b gives λ/b bits per transfer and work multiplier 2^(b−1)/b. Polynomial work in a polynomial batch limits b to O(log λ) in that tradeoff. The VOLE hybrids, conversion hypotheses and puncturing results have their own security definitions. No reduction of those definitions to this one is presumed. |
| [Keller, Orsini and Scholl](https://opencryptology.org/2015/546) and [Diamond](https://opencryptology.org/2022/1371) | Active OT extension and its concrete security analysis need careful treatment of information available on rejection. The argument here uses simultaneous polynomial decoding, a common selected address on all accepting secrets and an unconditional count of opposite hits. It does not assume a KOS proof step. |
| [Ishai, Krawczyk and Rabin](https://opencryptology.org/2026/1355) | Replication of keys can secretly select correlations, including small-domain VOLE. I found no matching binary reconstruction identity together with the claimed random-OT extension rate and malicious experiment in the material checked. |

A direct control is in Section 6 of the paper. Use one identity label of log₂ λ bits per table, take one choice per block and keep the same check. This gives Θ(Nλ/log λ) in exactly the same experiment. The new leading factor comes from packing 84·8 products into 92 punctured tables of width seven and tensoring the symmetric coefficient matrices. This comparison does not imply a lower bound for all previous protocols.

## Claims with different resources

* [Scholl](https://opencryptology.org/2018/036) obtains very low communication with a key-homomorphic PRF. [Boyle et al.](https://opencryptology.org/2019/448) develop silent extension through pseudorandom correlation generators. These results prevent a claim about all OT extension irrespective of assumptions.
* [QuietOT](https://opencryptology.org/2024/1079), [post-quantum public-key PCFs](https://opencryptology.org/2026/877) and [Li, Orlandi, Roy and Yao](https://opencryptology.org/2026/1541) use public-key resources. The square-root communication bound should not be compared to the logarithmic exponent without specifying setup and assumptions.
* [Barnum and Heath](https://opencryptology.org/2026/113) study a non-black-box route from Minicrypt. [Hoover, Persiano and Yeo](https://opencryptology.org/2026/2727) price online computation relative to a random oracle. A cost for evaluating a circuit with preprocessing does not by itself settle the cost of generating the correlations.

## Search limits

Searches covered OT extension, small-field VOLE, correlation compression and replication, punctured PRFs, polynomial-work tradeoffs, symmetric cryptography, random-oracle communication and active consistency checks. Sources included full texts or theorem passages where available, abstracts and revision notes elsewhere. No result was located that already gives this combination of parameters, resources and security. This is provisional. Search indexing, inaccessible versions and constructions described in different language remain sources of uncertainty.

The paper makes no practical speed claim, general OT optimality claim, quantum security claim or claim for chosen messages, globally fixed oracles or nonleaky correlated OT. Changing to merely negligible security against polynomially many queries would also change the benchmark.
