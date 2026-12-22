# Verification guide

The main theorem is [`CRTActive.Hybrid.Wire.Source.statisticalUC`](Lean/Adaptive/Theorem.lean). For every test of the outside computation it proves

$$
\left|\Pr[\mathsf{Real}=1]-\Pr[\mathsf{Ideal}=1]\right|\le m\,2^{-\lambda}.
$$

The result concerns the synchronous private-channel protocol with ideal public coins, singleton bounds and batched zero checks. One simulator works for all inputs and all interactive outside drivers. There is no hypothesis providing a transcript, an accepted execution, a probabilistic success bound or an equation isolating a session.

## How to read the statement

Start with [Program.lean](Lean/Adaptive/Program.lean). A public description supplies the party count, threshold, positive gap from one half, prime, input slots and owners, a king and distinct prime bases different from the field prime with a supplied bit cap. The common integer security parameter is positive. For $N=1+I+G+o$ the prime must exceed $2^s$, where $s=\lambda+2n+2\lceil\log_2(N+2)\rceil+40$.

- **Circuits.** Gate arguments use the stack of previously computed values, most recent first, followed by the input slots. Unused initial slots are zero. The source operations are addition, subtraction, multiplication, scalar multiplication and constants. The list of output indices is read on the final stack. The compiler assigns every instruction a distinct row and appends a separate copy for each requested output. Use depth order for the round bound.
- **Environment.** The outside computation combines an adversary and an environment. It may use any finite independent lottery and branch on every answer, choose programs and inputs adaptively, suspend sessions, stop at a prefix and apply any test. A finite menu of source programs and injective local-to-global identity maps fix the available public descriptions. The number of registered identifiers can exceed the allowed number $m$ of actual starts.
- **Corruption.** Global corruptions are permanent and must respect every participating session's bound. Registration is a trusted owner event. A read returns the available original entries for each dormant session. Active sessions are notified together before a single joint answer returns their retained states. Each active session has an independent fresh tape.
- **Timing.** An honest sending step commits a complete vector. The adversary sees the prescribed projections before filling its coordinates. Each parallel service step freezes all submissions before exposing its offers, then collects a common continuation. Missing answers at the deadline force abort. The decision register belongs to the round service and subsequent reads cannot change it. The simulator gets the frozen computation's result privately at the release boundary and may still abort.

## Proof map

Names omit `CRTActive`. In this table `W` abbreviates `Hybrid.Wire`.

| Claim | Where Lean checks it |
|---|---|
| Compiled value and full honest completion | [`W.Source.Program.evaluation` and `allHonest`](Lean/Adaptive/Program.lean) use [`W.Honest.designLive`](Lean/Adaptive/Live.lean). For every input and tape the approving public schedule with no corruptions returns the clear circuit evaluation. |
| Public CRT parameters | [`W.Design.holders`](Lean/Adaptive/Design.lean) and [`W.Honest.full`](Lean/Adaptive/Honest.lean) derive the honest-subset and the larger full-product gaps. [Core.lean](Lean/Core.lean) proves the factorial denominator and the coupled lift. |
| Adaptive change of variables | [`Hybrid.Spec.change` and `single`](Lean/Adaptive/Endpoint.lean) instantiate [`Interaction.Kernel.secure`](Lean/Adaptive/Causal.lean). The inverse recovers each earlier cut, including the cut before a first failure and the final change to real inputs. |
| Verifier soundness | [`Interaction.Freeze.independent`](Lean/Adaptive/Freeze.lean) fixes the gate list before the challenge. [`Hybrid.Spec.sacrifice`](Lean/Adaptive/Progress.lean) uses the actual gate equations and the common exception set. [Padding.lean](Lean/Adaptive/Padding.lean) includes every bit of the parallel coin calls. |
| Interactive ideal access | [Relay.lean](Lean/Adaptive/Relay.lean) separates the private vault and the simulator's memory. The six computations of interest are `reveal`, `service`, `propose`, `learn`, `realStep` and `idealStep` in `Hybrid.Spec`. The two machine equalities hold for every tape. [`W.Authority.noEarlyPreview`](Lean/Adaptive/Authority.lean) rules out early access. [`W.Cache.sameRun`](Lean/Adaptive/Cache.lean) proves that the private buffer implements the fixed release time without changing any outside observation. |
| Retained records and local arithmetic | [`W.everyCut`, `heldColumn` and `heldInput`](Lean/Adaptive/Mail.lean) track the sending roster and actual submitted packets. [`W.Residues.adaptive`](Lean/Adaptive/Residues.lean) connects each reachable ready state to the sends and service offers computed on local residues. [`W.Cache.residualSlots` and `releaseSlots`](Lean/Adaptive/Cache.lean) fix public widths even on a failed internal recheck. |
| Progress and common output | [`W.Alignment.everyPrefix` and `delivery`](Lean/Adaptive/Alignment.lean) prove clock alignment and the terminal mailbox receipt. [`W.commonRelease`](Lean/Adaptive/Veto.lean) checks the padded votes. [`W.irrevocable`](Lean/Adaptive/Latch.lean) latches the public decision. [`W.Source.Program.idealOutput`](Lean/Adaptive/Program.lean) identifies a successful ideal result with the source program on the frozen assignment. |
| Concurrent composition | [`Network.Bank.response`](Lean/Adaptive/Network.lean) proves isolation of a live session. [`Network.choose`](Lean/Adaptive/Starts.lean) handles adaptive selection of its description. [`W.Population`](Lean/Adaptive/Population.lean) proves registration persistence, joint disclosure and allocation in start order. [Theorem.lean](Lean/Adaptive/Theorem.lean) instantiates the comparison with the buffered simulator. |
| Communication and sufficient prime length | [`W.Source.sufficient`, `Program.accounting` and `Program.linear`](Lean/Adaptive/Scale.lean) instantiate the finite traffic formulas of [HybridCost.lean](Lean/Adaptive/HybridCost.lean). For $N+2\le(n+1)^k$ and $\lambda\le n$, $b\ge(24+2k)n\lceil\log_2(n+1)\rceil$ suffices. The linear bound assumes the prime-base cap and the input and output ratio from the paper. |

## What remains a paper argument

The event model assumes authenticated synchronous channels and the three specified services. Its records represent public positions, batched calls, retained sends and local computations. It does not supply a byte parser, an asynchronous transport implementation or a general-purpose UC execution engine. The bit-operation estimates, prime-density argument, translation from protocol operations to the traffic expression, polynomial overhead of simulation and expected-error formula for adaptively varying security parameters are analytical. For the separate broadcast protocol, [`Protocol.Experiment.security`](Lean/Adaptive/Messages.lean) uses hypotheses on messages and challenge records. The source theorem for the three-service protocol does not use those hypotheses. The static reviewer variant remains a paper result.

## Reproducing the checks

The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The [audit](Lean/Audit.lean) lists the named theorems. [Axioms.txt](Lean/Axioms.txt) records their dependencies. The script checks the audit against the source, allows only `propext`, `Classical.choice` and `Quot.sound`, then checks the exported declarations with Lean's default kernel and Nanoda. The command `sh check.sh --audit-only` skips the export and replay.
