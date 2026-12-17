# Guide to the verification

[Manuscript](Coin_Flipping.pdf) · [All theorem queries](Lean/Audit.lean) · [Verifier](Lean/verify.py) · [Recorded run](verification.txt)

All names below are relative to the Coin13 namespace except those in Variation. The proof uses Lean 4.36.0 and Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [manifest](Lean/lake-manifest.json) fixes the transitive dependencies. Imported mathematics includes finite sums, real powers, classical logic, limits and the scalar inequalities of real analysis. No imported result asserts a lower bound on coin flipping.

## Start with the statements

| Entry point | Conclusion and assumptions in addition to the finite experiments below |
| --- | --- |
| [Reduction.exponential](Lean/Coin13/PrefactorPilot.lean) | For every sufficiently large security parameter $\lambda$, take $n=\lfloor\log_2\lambda\rfloor$, $r=2^{\lfloor2(n-5)/7\rfloor}$, $L=(r(1+\lambda))^3$. At bias budget $F(n)/r+\eta(\lambda)+(1+\lambda)^{-3}$ with $\eta,\delta$ negligible, eventually $F(n)\ge128^{-13/5}2^{2n/35}$. |
| [Reduction.explicit](Lean/Coin13/ExplicitPilot.lean) | For sufficiently large $r$, $7\lfloor\log_2 r\rfloor+10\le2n$, $\delta\le1/8$ and $L>0$, the enumeration fits and $128^{-8/5}r^{-4/5}/16\le4e+(r+1)\delta+1/(2L)$. |
| [Reduction.logarithmic](Lean/Coin13/PrefactorPilot.lean) | For $\alpha>2$, $n\ge3$, $r^\alpha\le2^n$ and large $r$, a rational $p\in(1,2)$ and $c>0$ give $cr^{-p/2}\le4e+(r+1)\delta+1/(2L)$. The layout uses the bounded number of labels in [Budget](Lean/Coin13/Budget.lean). |
| [Reduction.finite](Lean/Coin13/SampleConclusion.lean) | Put $J=\lfloor\log_2 r\rfloor+1$. For $r\ge32768$, $k\ge1$, $8\cdot4^k J+3\le n$, $L>0$, get $2^{-19}r^{-(1+1/k)/2}\le e+(r+1)\delta+1/L$. |
| [Reduction.polynomial](Lean/Coin13/SampleConclusion.lean) | For fixed $\alpha>0$ and $n\ge r^\alpha$, take $k=\lfloor\lfloor\log_2 r\rfloor/q\rfloor+1$ for an integer $q$ selected in the proof. Eventually $c_\alpha r^{-1/2}$ is bounded by the same budget. |
| [Reduction.superlogarithmic](Lean/Coin13/SampleConclusion.lean) | For every loss $v>0$ there are fixed $k,M$ such that $n\ge MJ$ and $r\ge32768$ suffice for $2^{-19}r^{-1/2-v}$ to be bounded by the same budget. |

Here $L$ is the positive integer grid parameter called $L_0$ in the manuscript. In the logarithmic case the fit of the layout is an explicit argument where required. The fit and the upper bound on the cost of enumeration are proved in Budget. The definition of [negligible](Lean/Coin13/SecurityParameter.lean) requires eventual nonnegativity and convergence to zero after multiplication by every nonnegative integer power of $\lambda$.

## What the security hypotheses mean

The [protocol](Lean/Coin13/Protocol.lean) takes independent uniform tapes on finite nonempty types. A public history is a list of broadcast rounds, with a possible omission for each sender. A deterministic algorithm with bounded fair-bit tapes is a special case. [FailStop.attack_outR](Lean/Coin13/Adversary.lean) identifies the honest bit produced by the interactive suppression attack. An observable event is constant on equal views. The abstract strategy can choose a consistent execution when extending its rule to views. This is a semantic construction.

[Reduction.Pilot](Lean/Coin13/Pilot.lean) uses an expectation operator satisfying IsMean, payoffs bounded in absolute value by one and positive sample count $N_0$. It takes indices attaining the largest and smallest empirical means, and upper and lower bounds on the respective expected fresh runs at budget $e_0$. Bias and agreement of arbitrary unlisted adversaries are absent from the hypothesis. Given a uniform discrepancy $\xi$ between each implemented payoff mean and its listed ideal value, its required budget is
$$
 e_0+2M/\sqrt{N_0}+\xi\le e.
$$
Here $M$ counts the candidates including signs and honest baselines. The ideal value already incorporates the threshold rounding. [Uniform.transfer](Lean/Coin13/Uniform.lean) derives every listed bias bound. The [variance argument](Lean/Coin13/SampleMean.lean) uses independent repetitions through the operator Iexp. The choice of indices can correlate all the estimates within each repetition.

For agreement one assumes the number of checks times their mean mismatch probability is at most $\delta$. [Selection.agreement](Lean/Coin13/Selection.lean) bounds any one entry by that product. In the sampled family a check for one entry averages over its internal coins, with the cutoff fixed. The number of checks multiplies this average, without charging for the number of subsets. [Reduction.secure and Reduction.sampledSecure](Lean/Coin13/Pilot.lean) combine the statements.

## The two lists

For enumeration the [explicit experiments](Lean/Coin13/EfficientProtocol.lean) use $H=\lfloor\sqrt r\rfloor+1$ and denominator $2v^mHL$ for $\rho=u/v$. Protocol.length_effExps proves the count $2+2^{m+1}(2+m(r+1))$ before signs. Protocol.effExps_queries bounds continuation outputs by $2^{m+1}(t+1)$ in round $t$ numbered from one. Protocol.effExps_sound validates information access. Protocol.thrMean_eq_attack identifies the finite threshold probabilities with averages of the attacks. [Grid.implements](Lean/Coin13/Floor.lean) treats the signed power, including the negative floor. [EfficientRound](Lean/Coin13/EfficientRound.lean) also proves integer criteria for rational exponents. The [scalar estimate](Lean/Coin13/Explicit.lean) uses a [polynomial certificate](Lean/Coin13/Polynomial.lean) for the constant $31/25$. The [families](Lean/Coin13/ThresholdRates.lean) and [security parameter limit](Lean/Coin13/ThresholdExponential.lean) give the rates.

For sampling, [Sampling.Table.count and covers](Lean/Coin13/Enumeration.lean) give $6+4m(r+1)$ entries. [Sampling.Fallback.Family.legit](Lean/Coin13/SampleLegit.lean) proves the necessary view restriction, mean property and mass bound. [Sampling.Bridge.observable](Lean/Coin13/SampleSecurity.lean) uses two signed threshold attacks on a grid of denominator $rL$. It bounds the averaged mixed term by $2e+(r+1)\delta+1/L$. [Sampling.Bridge.weighted](Lean/Coin13/Weighted.lean) verifies the rational test for the rounded positive weight. [Prefix.implementation](Lean/Coin13/Prefix.lean) gives an error at most $2m/L_1$ for bounded payoffs. [Uniform.capped](Lean/Coin13/Uniform.lean) gives $2^{-s}$ for a capped uniform draw with $s$ trials.

The [sampled moment](Lean/Coin13/SampleMoment.lean) and [stopped product](Lean/Coin13/SamplePaths.lean) are applied at $p=1+1/k$, $\rho=4^{-k}$, $m=4\cdot4^k J$ and $N=(4\cdot4^k L)^2$. The [accumulated error](Lean/Coin13/SamplingCost.lean) and [integer cap](Lean/Coin13/SampledEnd.lean) feed directly into Reduction.finite. The additional [ideal-law estimates](Lean/Coin13/SampleMain.lean) allow other choices of $\rho$ and real weights. The [unrestricted results](Lean/Coin13/Operational.lean) give a second path under stronger assumptions.

## Computational interpretation and audit

The paper explains how to evaluate the view-dependent rules by simulating continuations, how to perform the integer comparisons in polynomial time and how to combine the individual error bounds. Lean does not define a machine-cost model, extract a polynomial-time strategy, or infer the Pilot hypotheses from a cryptographic security game. In particular the abstract consistent-view rule is not the algorithm to execute. The bounds on its input queries and the agreement with the listed attacks are mathematical statements about the finite model. The literature comparisons and the attribution of ideas are outside the formalization.

The checker compares its enumeration of local theorem and lemma declarations against [Audit.lean](Lean/Audit.lean). It accepts dependencies only on propext, Classical.choice and Quot.sound. Each project module with declarations is replayed by leanchecker using the pinned imports. The separate [Python checks](Lean/checks/check_two_blocks.py) exercise finite arithmetic and paths. Kernel checking validates the implications in Lean. Their correspondence to the intended security definition also calls for mathematical review.
