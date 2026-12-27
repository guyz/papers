# Verification guide

The [paper](main.pdf) contains the proof of the asymptotic theorem. Five Lean modules prove 31 finite statements used in it. The [recorded run](checks/replay.txt) checked the dependencies of these statements, replayed the modules, and passed the same exported proof data through Lean’s default kernel and Nanoda. These are kernel checks of the formalized statements. The full theorem has a written proof and has not been formalized end to end.

## Reproduce the checks

From this directory, with Python 3.10 or later and elan available, run

```sh
./check.sh
```

The script uses the [pinned toolchain](Lean/lean-toolchain), Lean 4.36.0, including `leanchecker`, `leanexport` and `nanoda_bin`. It obtains the packages in [lake-manifest.json](Lean/lake-manifest.json), including Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The first invocation needs space for the Mathlib cache and network access. To use existing matching builds, set `MATHLIB_PACKAGES` to the absolute path of the corresponding `.lake/packages` directory. The script checks the Git revision of each package in this mode.

The [script](check.sh) builds in a temporary directory, treats warnings as errors, rules out unfinished proofs and native decisions in the project modules, and checks the axioms of every named theorem against `propext`, `Classical.choice` and `Quot.sound`. It replays each module and exports all named results together with their dependencies for both checkers. The declaration count in the replay log includes imported results.

## Relation to the paper

The files import Mathlib’s finite inequalities, sum and product lemmas, tactics, real square roots and logarithms. The listed hypotheses are important in applying the finite statements.

| Source | What Lean checks | Inputs from the written proof |
| --- | --- | --- |
| [Shift](Lean/Shift.lean) | `pair`, `affinity`, `cauchy`, `averagedTest`, `support`, `splitBias`, `lowEnergy`, `restriction` | The pair calculation assumes a positive denominator. The conditional test identities, probabilities of containment, Parseval equalities and the spectrum of the product basis are supplied mathematically. |
| [Boost](Lean/Boost.lean) | `diagonal`, `coarse`, `decay`, `tilt`, `upper`, `lower`, `balance` | The conditional second-moment and diagonal identities, the constant Fourier coefficient and support bounds, and the numerical choices that give the asymptotic contractions come from Sections 2 and 4. |
| [Density](Lean/Density.lean) | `tail`, `gram`, `expansion`, `variation` | The quadratic form has a symmetric matrix with bounded absolute row sums. The variation inequality takes normalization, the projected cross moment, squared residual and second-moment bound as hypotheses. The character representation and the low-weight estimate establish them. |
| [Slices](Lean/Slices.lean) | `expansion`, `factor`, `sumMass`, `productMass`, `massBound`, `discarded`, `telescope`, `mask` | The algebra is a commutative ring with nonnegative, subadditive and submultiplicative mass normalized at zero and one. The slice identity requires $u_i p_i=u_i$. The character calculation takes the active set as input. The paper identifies the factors in the convolution algebra, counts surviving support positions and selects the parameters. |
| [FiniteLaw](Lean/Finite.lean) | `convolution`, `synthesis`, `affinityError`, `mixture` | The first two statements use a finite abelian group and a finite expansion by functions of magnitude at most one, respectively. The last two use probability laws and a positive mixture identity. The logarithms in `mixture` are natural. Dividing by $\ln 2$ gives bits. |

The rank and restriction facts for Reed–Muller codes, entropy bounds, biased and group Fourier identifications, derivative count, asymptotic estimates and full channel arguments remain in the paper. The reliability assertion for the legitimate receiver uses [Abbe and Sandon, Theorem 1](https://arxiv.org/pdf/2304.02509#page=7).

## Exact finite tests

Run `python3 -B checks/exact.py` to execute only the [standard-library tests](checks/exact.py). They use Python integers and rational numbers. Assertions must be enabled.

* For dimensions 3 and 4, the script tests the reproducing identity for every linear hyperplane at three bias pairs and every degree up to the dimension minus two. It compares a conditional expectation computed from the syndrome law with a separate biased Fourier expansion on all smaller assignments. It also tests the two contractions for these parameters.
* The Gram and variation tests use synthetic probability masses proportional to integer squares on groups of size 2 through 128. This makes both moments rational. The tests cover all 35 dimension and cutoff pairs. They test the inequality on examples independent of the Bernoulli weight formula.
* With 16 input bits, the script computes the retained signed terms by direct addition and shifts and compares them with the Walsh multipliers. It tests two partitions, including cases in which the column spans overlap. Six of the 27 cases retain nonconstant characters after the two projections.

The tests check finite identities and estimates. Their small block lengths provide no evidence about the block length required for a given output rate and error.
