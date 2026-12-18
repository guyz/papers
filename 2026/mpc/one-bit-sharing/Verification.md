# Verification of the one-bit sharing rate

## Revised construction

[Syndrome.lean](Lean/Syndrome.lean) imports [OneBitSharing.lean](Lean/OneBitSharing.lean). The new names below are in `Syndrome`. Run `sh check.sh` for both developments.

* `lift_zero` extends restricted zero sums given commuting retractions. `uniform_image` and `restrict_uniform` give the image of uniform kernel randomness under a surjective restriction, including affine translations. `failed_and` proves privacy for any proper subset of an additive sharing.
* `tilted` uses `BitShare.Tilt.conditional`, assuming diagonal and cross conditions and weighted balance of the bit map. `authorized` proves reconstruction for a designated pair. `common` uses injectivity and existence on the admissible supports. `Source.sufficient` and `Source.joint` prove the factorization and joint law under independent source draws. `forbidden` applies them to all visible rows and accessible columns when no designated pair lies inside the coalition.
* `full_rank` bounds the probability of a nonempty zero sum among uniform binary columns. `covering` finds simultaneous coverage when the sum of the miss bounds is below one.
* `Price.continuous_prices` treats the interiors and endpoints of the three intervals. `Price.support` proves the supporting inequalities for arbitrary slopes. `Price.intersection` uses compact convex separation in three dimensions. `Price.optimal_split` bounds both charges for each real density, using natural logarithms and Mathlib's concavity of binary entropy. `Price.exponent` verifies $\log_2(9/7)<0.362571$.

## Full policy theorem

For every positive slack, `binary_policy` gives the fixed binary length bound in Theorem 1.1 for every sufficiently large player count and every monotone policy rejecting the empty set. The finite proof uses `BitShare.Binary`, including the law of the finite seed, decoding and equality against all tests of the forbidden players' shares.

1. `Local.eval` and `low_header` give bounded-scope representations of both outputs, with repeated block indices permitted. `field_data` instantiates the field, rounded fair bits, interpolation, cross conditions, uniform alphabet width and both low-degree bounds.
2. `Grid.slot_ok` constructs the access rule for an entry. `Layout.shift`, `Layout.read` and `Layout.hide` work with entire distributed shares, including failed gates. `Source.realize` adds uniform kernel masks and charges the gates for each encoded bit.
3. `MatrixCover.enough` uses one extra row per matrix and a family of matrices on each fixed left block. `MatrixCover.inj` proves unique decoding by symmetric difference. `MatrixCover.layer` combines the matrices with `BitShare.Rate.partition_cover`. For a given column, `Tile.on` tests whether a label occurs on a designated row. `Tile.secure` and `Tile.open_row` check the missing label and decoding conditions. `row_cost` uses a field of order $3^{5+l}$ with $l$ twice the padded ground-set size. `finite_scheme` composes the product cover and pays for individual binary padding.
4. `Cost.sandwich`, `Cost.close` and `Cost.prices` prove the entropy rounding bounds uniformly through the endpoints. `Cost.packs` obtains an arbitrarily small loss per player by fixing a large enough block size. `Cost.Slim.budget` and `Cost.pad` absorb table overhead and padding over fourth powers. `Cost.end_to_end` and `binary_policy` give the final rate.

The fixed-block argument proves the same asymptotic theorem. The manuscript separately estimates the cost when the block size grows as the cube root of the player count. [extension.py](extension.py) checks the integer bounds and small instances.

## First version with exponent 0.464

[Lean source](Lean/OneBitSharing.lean) · [Reproduce](README.md)

The earlier development is in one file. Module names below identify sections of the modular development. The command `sh check.sh` checks the arithmetic and replays the Lean file with two kernels.

### Result and scope

The final declarations come from RateMain. The theorem
`BitShare.Rate.binary_policy` proves the following statement.

For every real $\varepsilon>0$, all sufficiently large $n$, every finite
player type $I$ of cardinality $n$, and every monotone predicate
$P:\mathcal P(I)\to\mathrm{Prop}$ with $\neg P(\varnothing)$, there is a
scheme for one bit whose **total** binary share length $M$ satisfies
$$
 M\le 2^{(0.464+\varepsilon)n}.
$$
The threshold on $n$ depends only on $\varepsilon$. The theorem allows
$P(I)$ to be false as well. The usual nontrivial proper access structures
form a subclass.

ShareOutput.lean defines `BitShare.Binary` with a
single finite random seed space and a positive normalized mass function
independent of the bit. Each player $i$ receives a bit string of fixed
length $w_i$, with $\sum_i w_i=M$. Every authorized coalition has a
deterministic decoder correct on every seed. Every forbidden coalition
has the same probability of each entire joint view for both possible
bits. The probability identity includes the empty coalition.

All names below are in the namespace `BitShare.Rate` unless qualified.
`binary_task` proves the same bound for any designated positive and
forbidden families, assuming every positive set is nonempty and no positive
set is contained in a forbidden set. `taskOf` instantiates these families
with all accepting and all rejecting sets. `universal` gives the finite
scheme before binary coding. The final theorems have no hypotheses about
availability of a selector, cover, numerical certificate, or solution to a
cost recurrence. Lean 4.36.0, with Mathlib, reports only `propext`,
`Classical.choice`, and `Quot.sound` for these three theorems.

The checked result concerns existence, fixed share lengths, decoding, and
perfect privacy. It gives no time or public-table bound, and the finite
law in the interface can have real masses. Efficient fair-bit sampling,
priority comparisons, and a matching lower bound are outside this theorem.

## Local costs

All logarithms here are base two. For a scheme $S$ the condition `Fits`
bounds
$$
  1+\sum_i\log |\mathrm{Share}_i|-\log\Pr[\mathrm{seed}=a]\le C
$$
for every seed $a$. This lets a parent select any child without paying
for a sum over the words of the weight layer. In particular, the seed
mass is a lower bound for the conditional probability of the full share
vector it generates. The proof also controls binary rounding and positive
joint atom masses in `Fits.padded_le` and `Fits.padded_joint`.
RateScheme.lean proves the cost identities for independent
delivery and both combining gates. RateThreshold.lean
uses the actual divide-and-conquer thresholds, with multiplier at most
$(8(k+1))^{\lceil\log |s|\rceil+1}$ at threshold $k$ on the nonempty set $s$,
when all input costs are bounded by the same $C\ge 1+|I|$. The code uses
the natural ceiling logarithm, also defined for $|s|=0$.

For the terminal scheme, `terminal_bound` proves correctness and a bound
$(|I|+3)^2(1+R+F)$ for $R$ distinct positive columns and $F$ distinct
forbidden rows. This sum permits balancing the two logs over a whole path.

## Exact weighted block estimate

RateCover.lean proves `partition_cover` by finite
counting of bad lists of permutations. Let the block have length $b$ and
source count $x$. For an arbitrary feasible profile $b=l+t$, $x=y+z$,
the theorem supplies a covering family of $m$ splits with
$$
 m\binom l y\binom t z\le (b+2)\binom b x.
$$
Empty parts are permitted. `realize` and `subdivision` in
InputSplit.lean implement these splits and the smaller
piece coordinates on player-indexed arrays.

In a piece of size $d$, let $a\le L\le d$ be the two counts and
$u=\lfloor 11a/20\rfloor$. `paint` instantiates `BitShare.Color.cover`
and `BitShare.Color.hash` with actual families of $u$-subsets. There are
$m_i$ colors with $m_i\binom a u\le(b+3)\binom L u$. Each observer has
fewer than $4(b+2)$ candidates per color. There are $b+2$ hash functions
per color into $4(4(b+2))^2$ labels, one injective on each observer list.
For $b\ge1$ this color count fits the slightly larger factor $4b+1$
used in the estimates. `ceilingPiece` also checks the alternative
ceiling of $4b\binom L u/\binom a u$ against the same arithmetic budget.
The construction uses the coloring from `paint`.

The numerical proof uses finite binomial inequalities, directly at the
integer counts. For $0<p<1$ write
$T_p(n,j)=-j\log p-(n-j)\log(1-p)$. Taking one summand of the binomial
expansion gives $\log\binom n j\le T_p(n,j)$. At $j=np$, the mode argument
gives $T_p(n,j)\le \log\binom n j+\log(n+1)$. The proofs are `tangent`
and `lower_choose`. For the color denominator put $v=\lfloor a/20\rfloor$.
Then $\binom a u\ge\binom{20v}{11v}$. This controls rounding even for
$a=0$ and $a<20$. The proof of `cut_lower` charges at most $20+\log(a+1)$.

The following rational $p$ values support the upper estimates. Each
column corresponds to a separate use of $T_p$.

| Price $c$ | $\binom L u$ | $\binom{d-u}{a-u}$ | $\binom b x$ |
|---|---:|---:|---:|
| 0.464 | 0.339101165 | 0.173117667 | 0.428988 |
| 0.5 | 0.333185728 | 0.169472194 | 0.386580 |

RateLogs.lean certifies the needed logarithms, including
those of the complementary probabilities and of the three additional
pairs with $p=0.285,0.485,0.55$. It uses Mathlib's
`Real.abs_log_sub_add_sum_range_le`, scaling by 1, 2, or 4, and the
certified bounds `Real.log_two_gt_d9` and `Real.log_two_lt_d9`.
All displayed decimal constants in the Lean proof are exact rationals.

`Piece.weighted_r` and `Piece.weighted_h` prove
$$
 \log m_i+(1-c)\log\binom{d-u}{a-u}
 \le M_c d+s_c(L-0.515d)+24+\log(b+1)+\log(4b+1).
$$

| $c$ | $M_c$ | $s_c$ | Mixed leading bound |
|---|---:|---:|---:|
| 0.464 | 0.454708 | 0.5974991 | 0.463868 |
| 0.5 | 0.435042 | 0.584644 | 0.463807 |

On a high part the deviations sum to a nonpositive number, even when the
piece profiles vary arbitrarily. `Profile.weighted_r` and
`Profile.weighted_h` sum the bounds. This direct inequality replaces
the entropy concavity and Jensen steps.

For $b=200n_0$ and $57n_0<x<97n_0$, `middle_exists` chooses
$j=\lceil(97n_0-x)/40\rceil$ and $i=n_0-j$. The high part has length
$200i$ and count $97i$. The low part has length $200j$ and count
$57j+\eta$, $0\le\eta\le39$, at most half of $200j$. Thus its binomial
coefficient is at least $\binom{200j}{57j}$.
`Middle.weighted_r` and `Middle.weighted_h` include the expense of
forcing the split. `local_weighted`, `priced_plan`, and
`choose_plan` extend the estimate to every price by linearity,
direct enumeration in the low-price or low-density range, and exchange
of roles.

## From one block to the full scheme

For a block with $p$ pieces the weighted charge, including split and
color counts, is at most
$$
 B=0.464b+E,\qquad
 E=40+3\log(b+2)+p\bigl(24+\log(b+1)+\log(4b+1)\bigr).
$$
Both charges before subtracting $B$ are between zero and $H=3b+E$.
The plan chooses its orientation and menu of covers before the adversary
chooses a count or a piece profile. `adaptive` and `balance_step` show
that the sum of squares of positive excesses increases by at most $2H^2$
per block. For $k^2$ blocks, `balanced_tree` bounds every permitted
positive cost by
$$
 \log C\le \log Z+2+k^2(\log Q+B)+(2k+1)H.
$$
`Charge` includes early termination, a leaf charge $Z(1+R+F)$,
and a step that multiplies the continuation cost by $Qm\prod_i m_i$.
The list bounds are multiplied by $\binom l y$ and
$\prod_i\binom{d_i-u_i}{a_i-u_i}$, exchanged when the plan reverses roles.

`execute` realizes this tree bound using actual schemes. The proof
uses a budget that dominates all allowed charges. At each split it divides
the budget by the common factor and each charged multiplicity, so the
child budget suffices for every continuation. The early-stop case also
guarantees a minimum usable child budget. `wins_cover` combines the
resulting schemes by independent OR or additive AND. `counts_fixed`
routes an excess count $a>L$ to `wins_threshold`, and the other cases
to `wins_high` from ShareHigh.lean. The temporary
interface `HandlesHigh` is discharged by `handles`, which applies
`wins_high` directly. `block_gate` accounts for the source weight,
the split choices and both vectors of piece counts. The logarithm of
$Q$ is at most $200000 k^4$ by `lg_aux`, including the high-part
factor from `wins_high`.

RateLedger.lean proves that membership patterns on
processed coordinates have codes within the two current list bounds.
`mark_high` encodes a retained set by its difference from the selected
subset. `Ledger.terminal` recovers the actual terminal cardinalities.
The padded array repeats players using a surjection from all slots onto
$I$. A player can occur on both sides. Taking the recorded left side
as the terminal left set works because its complement is contained in
the recorded right side. The formal proof requires coverage, with no
disjointness assumption on these recorded sets.

Finally put $N=200k^8$, $b=200k^6$, $p=200k^3$, and $Z=(N+3)^2$. The
pieces have length at most $k^3$. `padded_tree` gives
$\log C\le 0.464N+(60000+D)k^7$ for $\log Q\le Dk^4$. The construction
takes $D=200000$. `choose_size` and `spacing` choose
$200(k-1)^8<n\le N$ and prove $N\le n+1600k^7$ and $k^8\le2n$ for
$k\ge2$. `absorb` covers the lower-order terms and the additive $N$
reserved for binary rounding. `rate`, `realize_budget`, and
`universal` combine these estimates. `BitShare.Scheme.Solves.binary`
then gives the binary statements above.

# Perfect sharing of one bit

The first version concludes with `BitShare.Rate.binary_policy`. For every real $ε>0$, for all sufficiently large integers $n$, every monotone policy on any $n$-element player type rejecting the empty coalition has a perfect binary scheme of total length at most $2^{(0.464+ε)n}$. The threshold on $n$ is uniform over the policies. `BitShare.Rate.binary_task` allows designated positive and forbidden families with nonempty positives and no positive contained in a forbidden coalition.

The single-file proof imports Mathlib. It is pinned to Lean 4.36.0 and the Mathlib revision in lake-manifest.json. Names below are in the namespace `BitShare`.

## What a scheme guarantees

ShareBase.lean models a dealer with a finite, secret-independent seed distribution. The weights are strictly positive real numbers summing to one. The dealer's map assigns one finite-alphabet share to each player. `Scheme.Reads` says that equal coalition views from any pair of secret and seed choices force the two secrets to agree. `Scheme.Hides` says that the expectation of every real-valued test on the entire coalition view agrees for the two secrets. These definitions include pooling the shares of every member of the coalition.

ShareOutput.lean, `Scheme.Solves.binary`, encodes the alphabet at player $i$ injectively in exactly $\lceil\log_2 |V_i|\rceil$ bits. Its conclusion `Binary T M` gives binary share maps with total fixed length $M$, deterministic decoders on all positive coalitions, and equality of conditional probabilities for every complete binary view of every forbidden coalition. This is pointwise in the secret bit. The definition permits any finite seed space, arbitrary real atom probabilities and arbitrary public tables. Runtime, description length, sampling by bounded fair coins, entropy computations and priority comparisons are outside the theorem.

## Joint secrecy and ordinary gates

* ShareDelivery.lean, `Law.pi_mass` and `Law.pi_avg`, proves the product identity for equality of all view probabilities under independent child seeds. `Scheme.deliver_hides` first conditions on the dealer assignment. Its hypothesis only has to compare tests unchanged when assigned bits vary on hidden occurrences. The bits assigned to different occurrences may be correlated, and the same participant may receive several deliveries. `Scheme.deliver_reads` uses the values of every occurrence that the given coalition can read.
* ShareGates.lean proves OR by repeated independent sharing and AND by a uniform parity split. In `everyFrom_hides`, translating the uniform random vector at one hidden occurrence changes just that assigned bit. ShareThreshold.lean, `Scheme.threshold_works`, realizes thresholds by splitting the signals in half and taking the OR of feasible pairs of partial thresholds joined by AND. It requires a nonempty coalition for the threshold-zero case. The empty coalition is handled directly by `Scheme.hides_empty`.
* ShareTerminal.lean, `Scheme.Task.terminal_solves`, uses one random pad per distinct forbidden left projection and one conjunction per distinct positive right projection. The proof of `terminal_hides` translates the single pad for the given forbidden set. Every accessible column remains unchanged under the same translation. All remaining occurrences are jointly hidden by `deliver_hides`. Empty columns are delivered to every nonempty coalition.

## Selecting one word

ShareTilt.lean defines an acyclic vertex set by the existence of a sink in each nonempty induced subset. `Tilt.acyclic_bound` proves linear independence of the corresponding coefficient vectors by taking a sink in a putative relation's nonzero support and testing it against the sink's evaluation vector. `Tilt.rho_bound` gives $|ρ-1|≤1/4$ by summing the absolute values of the products of the errors.

ShareConditional.lean, `Tilt.centered`, proves a centered identity at **each fixed observed matrix** $Z$. For a term containing an outgoing neighbor, joint surjectivity provides a translation that varies only that neighbor's argument while preserving the tested coordinate. Summing over all translations kills the term. With no outgoing neighbor the terms omitting and including the selected vertex pair into its exact density correction. ShareMatrix.lean, `Tilt.conditional`, turns the centered identity into equality of expectations for arbitrary tests of the observed matrix and the selected argument. `Tilt.law_bound` lower-bounds every matrix and shift atom by the reciprocal of three times the tape cardinality.

ShareSelector.lean, `Selector.selected_sum`, identifies every off-diagonal binary contribution as a function of $Z$. `Selector.selected_mask` couples the full selected vector to the canonical random split by translating the independent masks. ShareWires.lean and SharePrivacy.lean implement every occurrence, including both alternatives for each row, the owner condition on each share bit, and the two thresholds. `Selector.middle_reads` recovers the secret exactly. `Selector.middle_hides` integrates out the masks, applies the conditional identity and then uses the inner scheme's joint secrecy. `Selector.above` and `Selector.below` handle the strict weight inequalities. ShareRoute.lean, `Selector.routed`, implements a monomial on $U$ at weight $m$ by threshold $|U|$ on $U$ and its negation by threshold $\max(0,m+1-|U|)$ on the remaining signals.

ShareSelect.lean, `select`, discharges all field and sampling requirements through `pad`, `Input.round`, `Input.params`, `Input.weight`, `Input.seed`, `Input.diagonal` and `Input.matching`. The shift has one more coordinate than the number of ternary monomials, over a field of order $3^{5+n+\ell}$ for $n$ signals and a lower child seed mass of $2^{-\ell}$. Polynomial evaluation gives the required simultaneous surjectivity.

## Recursion and rate

ShareCost.lean, `Selector.fits_build`, bounds the number of deliveries and the logarithmic seed cost. `Rate.Fits` charges one plus the sum of log alphabet sizes minus the log of each seed probability. ShareIterate.lean derives both required child bounds from the same cost. ShareFactor.lean, `select_linear`, gives a bound linear in the largest child cost without summing over words. ShareLog.lean, `log_factor`, proves that for at most $2\cdot200k^6$ signals of cost at most $z$, the overhead has log at most $6200k^4+4\log_2 z$.

ShareStop.lean, `Rate.wins_threshold`, covers early termination in either orientation. SharePick.lean, `Rate.wins_bucket`, treats empty, singleton and multiple candidate lists using the signals from `Mark.pick`, including their complements in the forbidden-source orientation. The child sharing schemes themselves are unchanged. ShareColor.lean proves `Rate.High.hit`, `sparse` and `continue_word` for products of the actual piece lists. ShareHigh.lean, `Rate.wins_high`, combines `Rate.signal_exists`, selection and three applications of `Rate.wins_cover`. The cost is at most $2^{100000 k^4}$ times the product of the coarse color counts times the maximum continuation cost. ShareExpense.lean includes the complete labeling and fine-tuple costs.

RateExecution.lean, `Rate.handles`, specializes `wins_high` to discharge the high-part interface. `Rate.execute` instantiates every continuation recursively. RateUniversal.lean uses a schedule covering each player at least once, with repetitions allowed, and applies the accumulated uniform estimate. RateMain.lean concludes by conversion to `Binary`. This earlier theorem has no extra hypotheses on the existence of selectors, signal implementations, combinatorial covers or rate certificates.
