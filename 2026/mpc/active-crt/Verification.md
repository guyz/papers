# Verification guide

The paper proves a protocol theorem in a synchronous channel model. The Lean project proves the statistical bound in a finite observation model. The following distinction matters when citing the result.

* [Ideal.Machine.adaptive](Lean/Adaptive/Service.lean) fixes a client for each adversary coin, then quantifies over inputs and tests. For a finite distribution of adversary coins it proves the distance bound under the message, parameter and schedule hypotheses. The client receives disclosed inputs and the granted answer through a typed service. Its forward execution has no access to the proof records.
* The argument that each execution of the protocol in Sections 3–6 has this representation remains a mathematical proof. The typed service enforces the order of its actions. Matching the service and its output projection to the specific ideal interaction in the paper, including when a grant is taken and how the simulator handles failures, is also a mathematical argument. No theorem here establishes the entire channel-level security statement for arbitrary circuits and adversaries from channel semantics alone.

## Reading the theorem

All names begin with `CRTActive`. Start with `Ideal.Machine.adaptive` in [Service.lean](Lean/Adaptive/Service.lean). The finite experiment is described in [Messages.lean](Lean/Adaptive/Messages.lean). Fix the original inputs and the adversary's coins. Let Ω be the uniform space of all role tapes, including unused entries. For every test of the projected record, let a and b count accepting simulator and real tapes. The conclusion is

$$2^\lambda |a-b| \le |\Omega|.$$

[Mixture.lean](Lean/Adaptive/Mixture.lean) converts counts to probabilities and averages over any finite distribution of adversary coins. The per-branch bound assumes the same coin fixing on both sides. In particular, the proof never conditions on the final corruption set or on acceptance of a public challenge.

The theorem takes $2t<n$, $n\ge2$, $D\le N$, $I+g\le N$, the stated group counts and choices of $s$ and $B$, and $p>2^s$. The stricter gap with $\varepsilon$ in the paper gives the CRT and cost estimates. The challenge fields, moduli, bounds, pre-broadcast offsets and exposure sets are explicit data of each call. To use one public parameter choice throughout, those data must be the corresponding protocol parameters.

## What the interface requires

1. **Votes.** [Challenge.Call.Run](Lean/Adaptive/Challenge.lean) requires a matching public polynomial and the relevant raw openings for each passing call when earlier conclusions hold. A source supplies the decomposition of the random tape into one fresh honest dealer's polynomials and the rest. The tested list is fixed by that rest. Aggregate offsets may also use the fixed evaluations at the exposed points. The probability estimate is derived from these data.
2. **A record at a disclosure.** [Cut.LayoutOK](Lean/Adaptive/Evidence.lean) records the old dealer set, divisibility, widths, distinct rows, tested entries and applicable preliminary openings. A certificate of a size estimate can use a known absolute inequality or be built from checked entries and earlier local arithmetic. [Cut.releaseRecord](Lean/Adaptive/Release.lean) identifies committed terminal operations with the list that passed sacrifice. These requirements are on the source. The proof does not assume a successful check on the target.
3. **Messages.** [Reports and Packet](Lean/Adaptive/Messages.lean) require formulas for each queried answer on both assignments, with the same selected slots and postprocessing. The slots cover private distributions to the exposed set, retained coins, private rows and gate openings. A query may record earlier replies. The formulas apply with the fixed coins held constant, assuming gate correctness only after commitment. This is a substantive correspondence obligation. An arbitrary additional leakage channel would not automatically satisfy it.
4. **Online execution.** [Online.lean](Lean/Adaptive/Online.lean) tests only the indicated checks. A marked check must have completed. The experiment supplies the prefix plan, the projection to the joint record and the completion on failure. The larger bad event used in the count may depend on future checks. [Stream.lean](Lean/Adaptive/Stream.lean) proves the same bound for a forward execution, which keeps the rest of the decision tree after each request.

5. **Ideal service.** [Service.lean](Lean/Adaptive/Service.lean) allows at most one submission of replacements for parties then exposed, one grant on those replacements and delivery of the answer or abort. The client chooses a plan using the old and newly disclosed inputs and the log. Its total continuation on exceptional tapes may use the finite encoding's default values. The theorem bounds every projection of this record. To conclude security under the intended functionality, the choices of service, message procedures, output projection and evidence must describe the actual protocol and simulator.

## Proof map

| Part | Checked results |
|---|---|
| [Core](Lean/Core.lean), [Masks](Lean/Adaptive/Masks.lean) | Factorial denominators, moment inversion, paired shifts, centered input lifts, output corrections and padded windows. |
| [Coins](Lean/Adaptive/Coins.lean), [Ranges](Lean/Adaptive/Ranges.lean), [Checks](Lean/Adaptive/Checks.lean) | Vandermonde leakage, uniform candidate bits, CRT binding, pivot counting, field-zero tests, one passing challenge for a wrong product and first erroneous acceptance. |
| [Circuit](Lean/Adaptive/Circuit.lean), [Layout](Lean/Adaptive/Layout.lean) | Topological change, exact opening equalities, recovery by exchanging assignments, distinct batch rows and request bounds. |
| [Distribution](Lean/Adaptive/Distribution.lean), [Branch](Lean/Adaptive/Branch.lean), [Cut](Lean/Adaptive/Cut.lean) | Dealer-level replay, private rows, finite tape encoding and reversal at one disclosure. |
| [Parameters](Lean/Adaptive/Parameters.lean), [Budget](Lean/Adaptive/Budget.lean), [Slots](Lean/Adaptive/Slots.lean) | CRT gaps, growth, fixed offsets, replay before a failed recheck, draw counts and statistical budget. |
| [Tree](Lean/Adaptive/Tree.lean), [Replay](Lean/Adaptive/Replay.lean), [Count](Lean/Adaptive/Count.lean) | Adaptive choices, recovery from prefixes, injection up to the first failure and comparison for all tests. |
| [Ideal](Lean/Adaptive/Ideal.lean) | Disclosure of one owner's inputs, fixed replacements at the input deadline, the real zero correction and correctness of an accepted programmed output. |

The cost and static-corruption arguments are in the paper. Prior-work comparisons and asymptotic bit-operation estimates are outside the Lean development.

## Reproducing the checks

The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [audit](Lean/Audit.lean) lists the public theorem names and [Axioms.txt](Lean/Axioms.txt) records each result. `check.sh` compares the list with the source and permits only `propext`, `Classical.choice` and `Quot.sound`. It then exports the named theorems and dependencies for checks by Lean's default kernel and Nanoda. These checks test the formal statements with their hypotheses. The audit cannot test that the hypotheses capture every behavior of a physical channel.
