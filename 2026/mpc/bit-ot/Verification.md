# Verification of Bit Oblivious Transfer Lower Bounds for Explicit and Random Functions

[Paper](Bit_OT.pdf) · [Lean source](Lean/BitOT.lean) · [Reproduction script](check.sh)

The six results in `BitOT` import Mathlib. The appendix gives the assumptions and conclusions of each. The axiom check permits `propext`, `Classical.choice` and `Quot.sound`. The arithmetic tests use the Python standard library.

* `reversal` and `transmission` verify the local bit identities. `rectangle` checks the implication from the local replay and record-agreement hypotheses to a monochromatic cross-cell.
* `deficient` derives the exceptional block count from the determinant multiplicity estimate. `small_bin` combines the list and second-moment bounds. `information` checks the final implication of the three entropy inequalities.
* [tests.py](tests.py) enumerates local transfer views, checks a finite adaptive example and encloses the constants by rational arithmetic.

The general replay and privacy arguments, folded determinant proof, list counting, posterior concentration and information inequalities are mathematical arguments in the paper.
