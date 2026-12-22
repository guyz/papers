# What the VOLE proofs check

The [paper](Simultaneous_VOLE.pdf) gives the protocols, privacy reductions and cost analysis. Appendix A identifies the formally checked parts and their assumptions.

| Source | Statement and hypotheses |
|---|---|
| [Algebra.lean](Lean/Algebra.lean) | In a commutative ring, `Algebra.read` checks the full row identity with finite sums, assuming digit reconstruction, the weighted selector equation and the incoming share equations. `Algebra.reprogram` verifies the substitution for a single row coefficient. |
| [Conversion.lean](Lean/Conversion.lean) | `Conversion.exactCount` counts all shifts causing failure for raw coefficients $b+D$ and $b$. For natural $q>0$, integers $M\ge 2,b,D,k$ and $-q<MD-qk<q$, exactly $\lvert MD-qk\rvert$ of the $q$ shifts fail to give difference $k$ modulo $M$. The proof telescopes integer floor sums with `Conversion.sumResidues` and `Conversion.signedCount`. The paper counts residues in a subgroup. |
| [Packing.lean](Lean/Packing.lean) | `Packing.belowDegree`, `Packing.decode` and `Packing.unique` check index bounds and injectivity. `Packing.productAt` and `Packing.allCoefficients` evaluate the folded double sum for sparse blocks over any commutative ring, given the block and coefficient bounds. `Packing.affine`, `Packing.programmed` and `Packing.honest` check the final table shift, exceptional tag and honest recovery identities for an arbitrary Boolean mask and base table. |

The modules use Lean's standard library, including integer division and remainder lemmas. The packing proof works with an explicit formula for coefficients. It does not build the full polynomial quotient.

## Verification procedure

Run `sh check.sh` here. The script compiles fresh copies in a temporary directory with Lean 4.36.0 and warnings treated as errors. It audits 25 named theorems, replays the modules with Lean's checker and sends the same export to the Lean kernel and Nanoda. It permits `propext`, `Classical.choice` and `Quot.sound`.

The [ring tests](checks/check_ring.py) enumerate three small pad collision problems and 5,964 cases of scalar conversion over every shift. They also check the share identity, inherited error, table shifts and repeated invocations over several tree depths. The [packing tests](checks/check_packing.py) cover 840 layouts and moduli with both padded and full blocks. These deterministic tests use small parameters.

The paper supplies the tree induction and norm bounds, distribution of the random projection, privacy reductions under repeated use, obfuscation argument and complexity estimates. None follows from the formal algebra alone.
