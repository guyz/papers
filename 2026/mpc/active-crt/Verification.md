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

## Supplement to the deposited proof

[The proof at deposit](https://github.com/guyz/papers/tree/451e059a9a48ec1c08c2c2f647ca339a73089e26/2026/mpc/active-crt) is the version described by Appendix A of [Hexagon 2612.06055v1](https://hexagonmath.org/2612.06055v1). The manuscript and its PDF are unchanged. The following extensions verify additional claims from Sections 6 and 7.

[**Source.adaptiveLinearUC**](Lean/Adaptive/Corollary.lean) takes a finite menu of ordinary arithmetic circuits and prime fields satisfying Corollary 1.2. Each entry gives $n\ge 2$, $\varepsilon>0$, $t<(1/2-\varepsilon)n$, input owners, gates, common output positions and a king. It has $1\le\lambda\le n$, $N+2\le(n+1)^k$, $o\ge1$, $I+no\le dG$ and $b=\lceil\log_2p\rceil\ge(24+2k)n\lceil\log_2(n+1)\rceil$. The construction chooses the auxiliary primes. It proves the concurrent test bound below and a per-session bound of $48880(1+2d)Gb/\varepsilon$ reserved bits for every real interaction. The constant is a conservative bound on public reservations.

### Separating the environment and the adversary

[**Source.Participants.universal**](Lean/Adaptive/Participants.lean) fixes a real stateful adversary and gives a single simulator before quantifying over the environment, its auxiliary input, random tape and test. The environment enrolls sessions, sends inputs directly to the registry, reads public outcomes and exchanges messages with the adversary. Each adversarial activation can issue a finite adaptive sequence of requests and yield after any request. The two random tapes are independent. The environment may share information through its messages.

The witness uses the real adversary as its controller. The fixed ideal side of `Source.services` supplies the simulation, including the private output buffer. [Source.Participants.noSupply and privateInput](Lean/Adaptive/Participants.lean) separate the input port from adversarial scheduling and corruption. The underlying comparison for joint drivers also permits correlated outside coins that are independent of the sessions.

### Adaptive security parameters

A driver may choose an entry at enrollment using the answers so far and delay the session's start. If $J_i$ is the program at the $i$th accepted start, then [**Source.Varying.statisticalUC**](Lean/Adaptive/ParametersUC.lean) bounds each test's advantage by

$$
\sum_{i=1}^{m}\mathbb{E}_{i}\left[
\mathbf{1}_{\{i\text{ starts}\}}\,2^{-\lambda(J_i)}
\right].
$$

A missing start has charge zero. The expectation for slot $i$ uses the common prefix of two adjacent hybrids. Earlier slots are ideal and later slots are real. These laws can differ with $i$. [Network.Bank.commonStart and variableByStarts](Lean/Adaptive/VariableError.lean) derive this law from the executed schedule by fixing all other tapes. The tape of slot $i$ is still unused when its program is chosen. No independence between successive starts is required.

The level-one index in the registry only fixes the types of owners, rosters and actions. The coin blocks, tapes, ideal preview and comparisons use the selected program's actual level. [Source.Varying.probability_eq and realizedStarts](Lean/Adaptive/Specialize.lean) recover the original experiment at a common level and sharpen its bound by omitting absent starts. [Source.bufferedExecution](Lean/Adaptive/RelayNetwork.lean) proves pointwise equality of observations between the common-level buffered execution and direct execution at the original global identifiers, including joint disclosures.

### Prime choices and traffic

- [PrimeSupply.supply and first](Lean/Adaptive/PrimeSupply.lean) use Mathlib's explicit Chebyshev estimate to obtain the first $n$ eligible odd primes above $n$, excluding $p$, all at most $6n\lceil\log_2(n+1)\rceil$. The bit cap is at most $3\lceil\log_2(n+1)\rceil$. The same module uses Bertrand's postulate to prove that a field prime of each sufficient length exists.
- [Program.realTraffic](Lean/Adaptive/Traffic.lean) counts reserved channel positions on real prefixes, including aborts. It reads mailbox rows and the lengths of service offers, charges padded zero batches and parallel coin blocks, and reserves the public setup and constants. A completed delivery exhausts the reservation. External inspection requests and disclosure of local state to the adversary are outside protocol traffic. The bound holds for each individual session.
- [Coin.accept_iff and reject_iff](Lean/Adaptive/Encoding.lean) use explicit low-bit-first binary words. The optional canonical check rejects precisely those words whose values reach the modulus. The residue reader itself reduces modulo that modulus. [Program.canonicalWord, boundRoundTrip, zeroRoundTrip and serviceCapacity](Lean/Adaptive/Traffic.lean) check the residue slots, service projections and space for control bits.

## What remains a paper argument

The event model assumes authenticated synchronous channels and the three specified ideal services. The mathematical bit-operation estimates, sieve and simulator running times, and the translation from a depth ordering to the round bound remain analytical. The formalization does not implement a network stack or an arbitrary byte-stream parser. The proof for a separate protocol with private channels and broadcast uses [Protocol.Experiment.security](Lean/Adaptive/Messages.lean) under hypotheses on messages and challenge records. The three-service theorems require no such hypotheses. The static variant remains a paper result.

## Reproducing the checks

The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The [audit](Lean/Audit.lean) lists the named theorems. [Axioms.txt](Lean/Axioms.txt) records their dependencies. The script checks the audit against the source, allows only `propext`, `Classical.choice` and `Quot.sound`, then checks the same exported declarations with Nanoda and Lean's default kernel. The last step begins with an empty Lean environment and can take tens of minutes. The command `sh check.sh --nanoda` builds and audits the project, then runs Nanoda on the full export. The command `sh check.sh --audit-only` skips the export and both replays.
