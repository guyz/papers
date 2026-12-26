# Proofs and exact computations

[Manuscript](main.pdf) · [Source](main.tex) · [Run the checks](check.sh)

The Lean development checks the 243-bit guarantee for a sequential sampler, the last step of the 244-bit counterexample, and several estimates used for general fields. The general theorem still requires the written proof. Appendix A describes the interfaces between the arguments.

## Reproduce the checks

From this directory, use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) with the Lean 4.36.0 toolchain.

```
sh check.sh
```

The script first runs both Python programs. It then uses [the Lake manifest](Lean/lake-manifest.json) to obtain Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies. The first run needs network access and space for the Mathlib cache. If matching packages are already built, set `MATHLIB_PACKAGES` to the absolute path of their `.lake/packages` directory. The script checks the Git revisions in this mode.

The script builds all eight local modules in a temporary directory with warnings treated as errors. It audits the dependencies of 36 named theorems, replays the modules in `leanchecker`, exports the proofs and checks the export with Lean and Nanoda. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. These checks concern the stated Lean propositions. The correspondence between those propositions and the paper also requires mathematical review.

The [replay log](checks/replay.txt) for [commit db0c65e](https://github.com/guyz/papers/commit/db0c65e156e872357f464f5b3814bb9b8008e2f9) records the results on December 26, 2026. Both kernels accepted the export. Nanoda counted 23,640 declarations including dependencies.

## What the formal statements say

### Binary hashing

* [`Binary.run_bound`](Lean/Binary.lean) bounds the expected norm under `Binary.draw`. The group is finite, abelian and of exponent at most two. The nonnegative initial array is invariant under shifts by the current span $S$. With $r$ steps left it has mean $2^{-r}$, and $2^r |S|$ cannot exceed the group size. Each step samples uniformly outside $S$ and adds the array to its translate. `Binary.log_step` supplies the conditional estimate. [`Potential.norm_to_log`](Lean/Potential.lean) bounds a norm by a log moment.
* [`Threshold.at243`](Lean/Threshold.lean) specializes this process to a group of size $2^{512}$, starting at the zero span with weights $2^{243}P$ and taking 269 steps. It requires $P\ge 0$, $\sum P=1$ and $\sum P^{128}\le 2^{-127\cdot256}$. It proves expected norm excess at most $1/120$. The paper shows why counting ordered bases gives the uniform kernel law and why the terminal array has the output norm.
* [`Lower.at244`](Lean/Lower.lean) uses finite nonnegative weights on input lists and maps. Map weights sum to one, admissible lists have mass at least one half, and the norm $r$ is at least one on admissible lists. For each map one assumes a value $M\ge 24/5$ with $\mathbb E (r^{128}-M)^2\le 2^{29}/2^{244}$ over lists. The theorem produces one admissible list with expected excess over maps greater than $1/100$. It uses `Lower.point` to average a quadratic lower bound. The paper derives the hypotheses by counting occupancies and uses distinct lists to obtain uniform sources.
* [`Potential.finite_threshold` and `Potential.finite_support_constants`](Lean/Potential.lean) check numerical comparisons in the two bounds.

### General fields

* [`Bucket.stepBound`](Lean/Contain.lean) bounds the probability of extending a contained span by one independent vector. The law of the kernel is invariant under linear automorphisms and supported on subspaces of index $N$. [`Bucket.expansion`](Lean/Moment.lean) organizes the moment recursion.
* [`Bucket.sparse_anchor` and `Bucket.sparse_weighted`](Lean/Sparse.lean) take a set $A$ with $q^j|A|\le Nu$ for $0\le j<r$. They bound the moment of the load at a fixed point and the sum of powers of bucket weights. The latter theorem assumes nonnegative weights and labels identifying the cosets. The paper uses $r=p-1$ and $u=q^{-2}$.
* [`Sampling.hit_half` and `Sampling.from_hits`](Lean/Sampling.lean) pass from intersection moments to a hitting probability and from a weighted hitting bound to the norm inequality for nonnegative functions. The latter uses counting measure, so the normalization factor is absorbed into the weights.

The written arguments supply the distribution of random affine subspaces, the application of Lund’s discrepancy theorem, the level-set integral, the second-order estimate for the norm, the occupancy formulas and the asymptotic bounds.

## Run the arithmetic separately

```
python3 checks/flags.py
python3 checks/occupancy.py
```

[flags.py](checks/flags.py) enumerates all surjections and affine lines for output dimension two over fields of sizes 2, 3 and 4 in small input dimensions. It checks the two uniformity assertions for those finite examples.

[occupancy.py](checks/occupancy.py) counts one-bin and two-bin moments using Stirling numbers and falling factorials. It checks the formulas against exhaustive small cases, then uses integer arithmetic at the paper’s parameters. Before conditioning on distinct points, the mean of the 128th power of the norm lies in $[6.992,6.993)$. Bounding its variance and accounting for conditioning shows that a fixed support can fail at 244 bits. The program also checks the rational upper bounds at 243 bits and at a gap of 13 bits.
