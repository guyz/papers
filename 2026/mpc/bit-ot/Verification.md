# Verification of Bit Oblivious Transfer Lower Bounds for Explicit and Random Functions

[Paper](Bit_OT.pdf) · [Lean source](Lean/BitOT.lean) · [Reproduction script](check.sh)

The names below are relative to `BitOT` in [BitOT.lean](Lean/BitOT.lean). The file imports Mathlib.

## Explicit functions

* `Local.prob` assigns compatible records the product of local tape weights, with Bob's output included in his weight. `Local.Private` assumes correctness and equality of record marginals, for Bob only on output one. `Local.views` derives the replay implication and marginal bounds. `Trace.admitted` and `Trace.cross` prove the description and crossing properties, and `Views.count` gives the rectangle count with both powers of two.
* `rectangle` gives recombination for local feasibility, agreement and replay hypotheses. `rectangle_mass` assumes the resulting monochromatic supports, one-event weights dominated by the corresponding view laws, and bounds on the number of possible record descriptions per view. It bounds the total number of ones. `logarithmic` gives the logarithmic consequence for positive density and threshold.
* `Fold.determinant` and `Fold.degree_bound` handle nonzero input polynomials with distinct generator powers at their degrees. They use the top coefficient of a product and Mathlib's Vandermonde determinant. `Fold.of_rank` obtains vanishing columns using elementary operations. `Fold.multiple` extracts the linear factors. `Fold.window` passes from a deficient block to each shifted window. `Fold.few` counts roots with multiplicities and `Fold.no_orthogonal` proves the contradiction given the degree, injectivity and block-count hypotheses.
* `Fold.choose_differences` distinguishes polynomials by their coefficients on the leading degrees of pairwise differences. `Fold.no_rectangle` applies `Fold.no_orthogonal` to these differences. `Fold.density` bounds each row by translating each fiber to the zero fiber. `Local.explicit` gives $q\ge 2m-8kh-2kM-3$ for `Local.Private` with $kn\le m<k(n+1)$, $2^{m-kn}$ copies per polynomial, a field of size $2^k$, distinct powers through $6hM-1$, positive $h,n$ and $4n\le Mh$. Lean uses `w` for input length and `m` for the block count.
* The paper derives the local probability model from adaptive protocols, identifies binary strings with coefficient words and unused bits, chooses the field and parameters, and establishes the running time and asymptotics.

## Random functions

* `list_count` uses an injective restriction to unprescribed cells for each fixed description. `list_fraction` supplies the finite counting inequality with the stated bit budget.
* In `Sampling`, `two` and `second` prove independence for two distinct positions of a sampled list and a bound on the square of a sample mean. `mean_lists` and `moment` give both list moments assuming nonnegative weights with bounded entries, row and column averages, and mass. `list_cauchy` and `bin_bound` use a bound on the number of nonzero cells in every list pair.
* `Sampling.likelihood` proves the finite ratio bound. `Sampling.posterior` gives the numerical posterior implication. `Sampling.inverse_mean`, `Sampling.cell_mean` and `Sampling.information_tail` control the expectation using inverse moments and an exceptional event bound. The last uses the elementary logarithm inequality on positive arguments.
* `Noise.translate` checks the consecutive noise weights. `Noise.entropies` and `Noise.constants` enclose the two entropies, their difference, $\kappa$ and $2/\kappa$. The formal proof uses 22 terms of Mathlib's logarithm bounds. [tests.py](tests.py) gives an independent rational calculation. `Sampling.call_bound` assumes the conditional counting, residual information and disclosure inequalities.

The manuscript derives the conditional weight and sparsity hypotheses, combines the dyadic bins and list lengths, applies concentration, and proves the interactive information inequalities and limiting probability statements.
