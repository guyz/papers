# Verification of Statistical and Perfect Privacy in Two-Party Sampling

[Paper](Statistical_Privacy.pdf) · [Lean source](Lean/SamplingGap.lean) · [Reproduction script](check.sh)

The six results in `SamplingGap` import Mathlib. The appendix gives the assumptions and conclusions of each. The axiom check permits `propext`, `Classical.choice` and `Quot.sound`. The arithmetic tests use the Python standard library.

* `split` and `masses` give the split identity and the four exit masses and survival mass at a stage.
* `charge` proves the scalar inequality for a summand of the potential. `iterate_bound`, `tail_bound` and `no_exact` give the consequences of the expectation recurrence and the terminal bound, including the contradiction at zero error.
* [tests.py](tests.py) verifies the nine column masses, normalization, positivity, minimum entry, rank-one identities, vanishing potential, off-axis mass, and the repair probabilities for depths 1 through 64.

The posterior comparison, realization and simulation of the protocol, infinite sums and derivation of the expectation bounds are proved in the paper.
