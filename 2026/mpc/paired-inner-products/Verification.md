# Verification of the paired inner-product protocol

[Appendix A](Paired_Inner_Products.pdf#page=17) records the hypotheses and names of the formal results. [The source](Lean/) uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The common namespace is `VariablePacking`.

## What is checked

| File | Formal statement and assumptions |
|---|---|
| [VariablePacking](Lean/VariablePacking.lean) | The base dimensions and tensor identity hold at arbitrary width and tensor exponent. Given a valid frame, completion gives the correlation identity and all fibers of a row have equal size. The product share equation holds for arbitrary binary hashes. Finite counting lemmas require reversible edits and a hit whenever the coupled outcomes differ. |
| [Adaptive](Lean/Adaptive.lean) | For a finite interactive test with increasing exposures and a query budget, the first difference implies a protected hit. A history-preserving involutive translation for each hidden address gives the query inequality. |
| [Simulator](Lean/Simulator.lean) | Equal-observation permutations and compatible completions imply exact conditional sampling in the comparison experiment. With the address edits, `Adaptive.Game.simulator_bound` bounds the real-to-ideal acceptance gap. |
| [Batch](Lean/Batch.lean) | Given a valid frame and the two missing-path conditions, both exposure orders preserve the prescribed views. The three address edits satisfy the requirements of the finite game. |
| [Bundled](Lean/Bundled.lean) | Independent tapes with disjoint tags share one query budget. `Batch.bundled_security` bounds the acceptance gap by the number of queries divided by the address space size. |
| [Oracle](Lean/Oracle.lean) | Causal installation permutes finite oracle tables. The tree realizes the missing-path conditions, permits recovery of the off-path seeds and handles repeated blocks with a common offset. |
| [Masks](Lean/Masks.lean) | A transposed Vandermonde matrix on distinct dealer points mixes residual vectors bijectively. For a finite kernel of a linear observation map, centers with identical observations yield equal test counts, including joint tests of every opening. |

The paper identifies the finite experiment with the message schedule and infinite-output oracle. It proves the asymptotic estimates and communication accounting, derives the conditional distributions of the sharing polynomials, and applies [HPY Lemma 4.4](https://arxiv.org/pdf/2611.04052v1#page=17) to the two deterministic calls. Those steps remain outside the formalization. There is no single Lean theorem for the full protocol.

## Reproduction

Run `sh check.sh` from this directory. Set `MATHLIB_PROJECT` to the absolute path of an existing Lake project to reuse its build cache. The script compares the toolchain and locked revisions before reuse.

1. [Python tests](tests.py) check the dimension formulas, tree recovery, base and block identities, response bits and a small packed private selection over the four-element field. The tests are finite consistency checks.
2. [The script](check.sh) compiles all seven modules in a temporary directory with warnings treated as errors. It audits the dependencies of 38 named declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`.
3. Lean replays every module. The script exports the 38 declarations with their dependencies and checks the export using the Lean kernel and Nanoda.
