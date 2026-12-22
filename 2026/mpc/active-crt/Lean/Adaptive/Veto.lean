module
public import Adaptive.Channels

/-!
# Private output delivery and common veto

Each recipient receives one flat array in terminal order, with one
residue per sender. The proofs below connect that array to the vote
computed on the incoming packets, and then locate the same vote in
the padded batches submitted to the zero service.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Finset Protocol Signals
open Concrete (roster level)
open HybridCalls (Agree Offer)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

/-! ## Reading a delivered vector -/

private theorem lengthFlat {α β : Type} (l : List α) (f : α → ℕ → β) (n : ℕ) :
    (l.flatMap fun a => (List.range n).map (f a)).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,add_mul,one_mul,add_comm]

theorem readFlat {α β : Type} (l : List α) (f : α → ℕ → β) {n j k : ℕ}
    (hj : j < l.length) (hk : k < n) :
    (l.flatMap fun a => (List.range n).map (f a))[j*n+k]? = some (f l[j] k) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero =>
      rw [List.flatMap_cons,zero_mul,zero_add,
        List.getElem?_append_left (by simpa using hk),List.getElem?_map,List.getElem?_range hk]
      rfl
    | succ j =>
      rw [List.flatMap_cons,List.getElem?_append_right (by
        simp only [List.length_map,List.length_range,Nat.succ_mul]
        omega),List.length_map,List.length_range,Nat.succ_mul,
        show j*n+n+k-n = j*n+k by omega]
      exact ih (by simpa using hj)

def mailbox (d : Sizes Empty) (xs : List ℤ) (j k : ℕ) : ℤ :=
  Adapter.readAt xs (j*d.n+k)

def reconstructed (len : ℕ) (xs : List ℤ) : List ℤ :=
  List.ofFn fun j : Fin len => Checks.decode c.pub.q (range d.n) (mailbox d xs j.val)

theorem receiveLength (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i : Fin d.n) :
    (receive c sent xs p i).length = xs.length * d.n := by
  rw [receive,lengthFlat,List.length_range]

theorem mailboxAt (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i : Fin d.n)
    (j : Fin xs.length) (k : ℕ) (hk : k < d.n) :
    mailbox d (receive c sent xs p i) j.val k =
      terminalPackets sent xs p i.val j.val k % (c.pub.q k : ℤ) := by
  have hj : j.val < (List.range xs.length).length := by simp
  unfold mailbox Adapter.readAt receive
  rw [readFlat _ (fun j k => terminalPackets sent xs p i.val j k % (c.pub.q k : ℤ)) hj hk]
  simp

theorem readPacket (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i : Fin d.n)
    (j : Fin xs.length) :
    Checks.decode c.pub.q (range d.n) (mailbox d (receive c sent xs p i) j.val) =
      Checks.decode c.pub.q (range d.n) (terminalPackets sent xs p i.val j.val) := by
  apply HybridCalls.decodeEq c.pub.valid
  intro k hk
  rw [mailboxAt c sent xs p i j k (mem_range.mp hk)]
  exact Adapter.remCast _ _

theorem flagFromInbox (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i : Fin d.n) :
    flag c sent xs p i.val =
      HybridCalls.recipientVote c.pub.q d.n ((d.R:ℤ)*level d^18)
        (if sent = ∅ then true else p.wellFormed i.val)
        (fun j : Fin xs.length => mailbox d (receive c sent xs p i) j.val) := by
  simp only [flag,HybridCalls.recipientVote,readPacket]
  split_ifs <;> rfl


/-! ## Padded veto rows -/

variable {sent old r : Roster d} {p q : Payload γ} {xs : List ℤ} {bit : ℕ → ℤ}

theorem ballotAt (old : Roster d) (bit : ℕ → ℤ) (p : Payload γ) (i : Fin d.n)
    (j : ℕ) :
    Adapter.packet (d.n-t) (flagPackets old bit p) (Adapter.slot c i.val).1.val
      (Adapter.slot c i.val).2 j =
      if i ∈ old then p.votes i.val j else bit i.val := by
  rw [Adapter.packet,Adapter.slotIndex c i.isLt]
  simp only [flagPackets,Adapter.readAt,List.getElem?_map,List.getElem?_range i.isLt,
    Option.map_some,Option.getD_some,Concrete.mem_roster]

theorem voteAccepted (pass : eligible (voteChecks c r old bit p) = true)
    (k : Fin (Adapter.Count d t)) :
    (HybridCalls.zero (snapshot r) c.pub.q c.pub.p
      (Adapter.packet (d.n-t) (flagPackets old bit p) k.val)).answer false = true := by
  have ok := List.all_eq_true.mp pass
  have hit := ok _ (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩)
  simpa only [Adapter.test,Offer.answer,Bool.not_false,Bool.and_true] using hit

theorem gapForOutput (gap : Adapter.Gap c (snapshot r)) :
    2*((d.R:ℤ)*level d^18) < (Checks.modulus c.pub.q (snapshot r).honest : ℤ) :=
  lt_of_le_of_lt ((c.params.double 18).trans (c.params.increase (by decide))) gap

theorem gapForVote (gap : Adapter.Gap c (snapshot r)) :
    2 < (Checks.modulus c.pub.q (snapshot r).honest : ℤ) := by
  have low : (1:ℤ) ≤ (d.R:ℤ)*level d^0 := by simpa using c.params.r
  have h := Adapter.slack c gap (by decide : 0+1 < 128)
  omega

/-- One honest rejection makes the entire list of offers ineligible.
The malicious voters' rows need not agree across holders. -/
theorem blocksRelease (gap : Adapter.Gap c (snapshot r)) {i : Fin d.n} (hi : i ∉ old)
    (no : bit i.val = 1) (q : Payload γ) :
    eligible (voteChecks c r old bit q) = false := by
  have : Fact c.pub.p.Prime := ⟨c.prime⟩
  have veto := HybridCalls.oneVeto (p := c.pub.p)
    (msgs := Adapter.packet (d.n-t) (flagPackets old bit q) (Adapter.slot c i.val).1.val)
    (j := (Adapter.slot c i.val).2) (c.pub.valid.mono (snapshot r).subset)
    (gapForVote c gap) (by
      intro j _
      rw [ballotAt c old bit q i j,ite_eq_right hi,no]) false
  cases h : eligible (voteChecks c r old bit q) with
  | false => rfl
  | true => exact Bool.noConfusion ((voteAccepted c h (Adapter.slot c i.val).1).symm.trans veto)

theorem acceptedFlag (gap : Adapter.Gap c (snapshot r))
    (pass : eligible (voteChecks c r old (flag c sent xs p) q) = true)
    {i : Fin d.n} (hi : i ∉ old) :
    (sent ≠ ∅ → p.wellFormed i.val = true) ∧
    ∀ j : Fin xs.length,
      |Checks.decode c.pub.q (range d.n) (terminalPackets sent xs p i.val j.val)| ≤
        (d.R:ℤ)*level d^18 := by
  have no : flag c sent xs p i.val ≠ 1 :=
    fun eq => Bool.noConfusion (pass.symm.trans (blocksRelease c gap hi eq q))
  have good : (if sent = ∅ then true else p.wellFormed i.val) = true ∧
      ∀ j : Fin xs.length,
        |Checks.decode c.pub.q (range d.n) (terminalPackets sent xs p i.val j.val)| ≤
          (d.R:ℤ)*level d^18 := by
    by_contra bad
    exact no (by simp only [flag,HybridCalls.recipientVote,ite_eq_right bad])
  exact ⟨fun ne => by simpa only [ite_eq_right ne] using good.1,good.2⟩


theorem opensAtVoter (past : sent ⊆ r) (gap : Adapter.Gap c (snapshot r))
    (size : ∀ z ∈ xs, |z| ≤ (d.R:ℤ)*level d^18)
    (pass : eligible (voteChecks c r old (flag c sent xs p) q) = true)
    {i : Fin d.n} (hi : i ∉ old) (j : Fin xs.length) :
    Checks.decode c.pub.q (range d.n) (terminalPackets sent xs p i.val j.val) = xs.get j := by
  apply Checks.openedUnique c.pub.valid (snapshot r).subset _ (gapForOutput c gap)
    ((acceptedFlag c gap pass hi).2 j) (size _ (List.get_mem _ _))
  intro k hk
  have clear : k ∉ roster sent :=
    fun e => (mem_sdiff.mp hk).2 (Concrete.roster_mono past e)
  simp [terminalPackets,clear,Adapter.readAt]

/-- Each party still honest at enrollment obtains the identical
integer vector by decoding its actual mailbox. This also applies to
any later honest subset, regardless of subsequent disclosures. -/
theorem commonRelease (first : sent ⊆ old) (last : old ⊆ r)
    (gap : Adapter.Gap c (snapshot r)) (size : ∀ z ∈ xs, |z| ≤ (d.R:ℤ)*level d^18)
    (pass : eligible (voteChecks c r old (flag c sent xs p) q) = true) :
    ∀ i : Fin d.n, i ∉ r →
      (sent ≠ ∅ → p.wellFormed i.val = true) ∧
      reconstructed c xs.length (receive c sent xs p i) = xs := by
  intro i hi
  have earlier : i ∉ old := fun e => hi (last e)
  refine ⟨(acceptedFlag c gap pass earlier).1,?_⟩
  unfold reconstructed
  exact (congrArg List.ofFn (funext fun j : Fin xs.length =>
    (readPacket c sent xs p i j).trans
      (opensAtVoter c (first.trans last) gap size pass earlier j))).trans (List.ofFn_get _)


/-- The payload's syntax bit cannot induce a veto when all senders
were honest at the sending tick. -/
theorem honestFlag (size : ∀ z ∈ xs, |z| ≤ (d.R:ℤ)*level d^18)
    (p : Payload γ) (i : ℕ) : flag c ∅ xs p i = 0 := by
  have exactRow (j : Fin xs.length) :
      Checks.decode c.pub.q (range d.n) (terminalPackets (d := d) ∅ xs p i j.val) = xs.get j := by
    apply Checks.decodeUnique c.pub.valid _
      (Parameters.centeredSmall c.params.r0 c.params.l c.params.gap (size _ (List.get_mem _ _))
        (by decide))
    intro k _
    simp [terminalPackets,Concrete.roster,Adapter.readAt]
  have good : ∀ j : Fin xs.length,
      |Checks.decode c.pub.q (range d.n) (terminalPackets (d := d) ∅ xs p i j.val)| ≤
        (d.R:ℤ)*level d^18 :=
    fun j => by rw [exactRow]; exact size _ (List.get_mem _ _)
  simp [flag,HybridCalls.recipientVote]
  exact good

theorem honestComplete (size : ∀ z ∈ xs, |z| ≤ (d.R:ℤ)*level d^18)
    (p q : Payload γ) (r : Roster d) :
    eligible (voteChecks c r ∅ (flag c ∅ xs p) q) = true := by
  apply List.all_eq_true.mpr
  intro offer mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  have sentZero (j : Fin (d.n-t)) :
      Agree c.pub.q (snapshot r).honest
        (Adapter.packet (d.n-t) (flagPackets (d := d) ∅ (flag c ∅ xs p) q) k j) (fun _ => 0) := by
    intro i _
    simp only [Adapter.packet,Adapter.readAt,flagPackets,List.getElem?_map]
    cases (List.range d.n)[k*(d.n-t)+j.val]? <;>
      simp [Concrete.roster,honestFlag c size]
  have pass := HybridCalls.zeroComplete (msgs := Adapter.packet (d.n-t)
      (flagPackets (d := d) ∅ (flag c ∅ xs p) q) k)
    (c.pub.valid.mono (snapshot r).subset) sentZero c.pub.p
  simpa only [Adapter.test,Offer.answer,Bool.not_false,Bool.and_true] using pass


/-! ## Terminal magnitudes on physical tapes -/

variable {T A : Roster d} {b : Batch γ d t}

theorem wireSize (valid : c.Valid A b) (w : Coins γ d s) (k : K γ d t) :
    |Gates.output (b.z k) (c.masks b.mask (deck w) k)| ≤ (d.R:ℤ)*level d^16 :=
  Parameters.wire c.params.r c.params.l
    (HybridCost.replySlack (Adapter.arithmetic c).1 (Adapter.arithmetic c).2
      (valid.replies k)).2
    (Adapter.boundedMasks c valid.mask w k).u

theorem actualSize (valid : c.Valid A b) (w : Coins γ d s) :
    ∀ z ∈ Signals.actual b.z (c.masks b.mask (deck w)) c.code,
      |z| ≤ (d.R:ℤ)*level d^16 := by
  intro z hz
  obtain ⟨o,_,eq⟩ := List.mem_map.mp hz
  rw [← eq]
  split
  · exact wireSize c valid w _
  · rw [abs_zero]
    exact mul_nonneg c.params.r0 (pow_nonneg c.params.l0 _)

theorem returnedSize (valid : c.Valid A b) (w : Coins γ d s) (small : T.card ≤ t)
    (input : Circuit.Wires) (y : List ℤ) :
    ∀ z ∈ returned c.pub.p (c.pub.D (roster T)) y b.z (c.masks b.mask (deck w)) input c.code,
      |z| ≤ (d.R:ℤ)*level d^18 := by
  have scale : Gates.Scale c.pub.p (c.pub.D (roster T)) d.R (level d) :=
    Concrete.oldScale (c.pub.arithmeticFin T T Subset.rfl small (.inl small))
  suffices ∀ os : Code (K γ d t), ∀ z ∈
      returned c.pub.p (c.pub.D (roster T)) y b.z (c.masks b.mask (deck w)) input os,
      |z| ≤ (d.R:ℤ)*level d^18 from this _
  intro os
  induction os generalizing input y with
  | nil => simp [returned]
  | cons o os ih =>
    rw [returned,List.forall_mem_cons]
    refine ⟨?_,ih _ _⟩
    split
    · have lift (a : ℤ) : |Masks.signedLift c.pub.p (c.pub.D (roster T)) a| ≤
          (d.R:ℤ)*level d^1 := by simpa using scale.lift a
      exact Parameters.addScale c.params.r0 c.params.l (wireSize c valid w _)
        (lift _) (by decide) (by decide)
    · rw [abs_zero]
      exact mul_nonneg c.params.r0 (pow_nonneg c.params.l0 _)

theorem releaseSize (valid : c.Valid A b) (w : Coins γ d s) (x : Circuit.Wires)
    (legal : T.card ≤ t ∨ T = univ) :
    ∀ z ∈ c.released x b (deck w) T, |z| ≤ (d.R:ℤ)*level d^18 := by
  unfold Spec.released
  split
  · exact fun z hz => (actualSize c valid w z hz).trans (c.params.increase (by decide))
  · rename_i ne
    exact returnedSize c valid w (legal.resolve_right ne) _ _

theorem publishedSubset {J : Type} (os : Code J) (xs : List ℤ) :
    Adapter.published os xs ⊆ xs := by
  induction os generalizing xs with
  | nil => simp [Adapter.published]
  | cons o os ih =>
    cases xs with
    | nil => simp [Adapter.published]
    | cons z zs =>
      rw [Adapter.published]
      split
      · exact List.cons_subset_cons _ (ih zs)
      · exact List.subset_cons_of_subset _ (ih zs)

theorem publishedMap {J : Type} (os : Code J) (xs : List ℤ) (f : ℤ → ℤ) :
    (Adapter.published os xs).map f = Adapter.published os (xs.map f) := by
  induction os generalizing xs with
  | nil => simp [Adapter.published]
  | cons o os ih =>
    cases xs with
    | nil => rfl
    | cons z zs =>
      by_cases ho : o.publish = true <;> simp [Adapter.published,ho,ih]

theorem publishedSize (valid : c.Valid A b) (w : Coins γ d s) (x : Circuit.Wires)
    (legal : T.card ≤ t ∨ T = univ) :
    ∀ z ∈ Adapter.published c.code (c.released x b (deck w) T),
      |z| ≤ (d.R:ℤ)*level d^18 :=
  fun z h => releaseSize c valid w x legal z (publishedSubset _ _ h)


/-! ## Matching the released integer vector to the field output -/

theorem releaseMod (w : Coins γ d s) (x : Circuit.Wires) {a : ℕ} {de : Diff (K γ d t)}
    (ok : Circuit.correct c.pub.p (c.inputs x T b (deck w))
      (Circuit.load (layout b.z b.c (.release a de (c.ideal x b)) c.code)
        (c.masks b.mask (deck w)))) :
    (c.released x b (deck w) T).map (· % (c.pub.p:ℤ)) = c.ideal x b ∧
      c.output x b (deck w) T = c.ideal x b := by
  by_cases all : T = univ
  · subst T
    have eq := c.effective x univ b (deck w)
    rw [Spec.partialInput,Ideal.revealAll] at eq
    have ans := (Signals.realOutputs 1 ok eq (show c.ideal x b = _ from rfl)).2
    simp only [Spec.output,Spec.released,ite_true]
    exact ⟨ans,ans⟩
  · simp only [Spec.output,Spec.released,all,ite_false]
    exact ⟨Signals.returnedIdealMod (c.pub.cop (roster T) (Concrete.roster_sub _)) ok
      (show c.ideal x b = _ from rfl),trivial⟩

/-- Only the marked terminal entries are sent on the private channels.
The authentic circuit equations are needed for agreement with the ideal
value. Agreement on the transmitted integer vector was proved separately
in `commonRelease`. -/
theorem commonSignal (w : Coins γ d s) (x : Circuit.Wires) (valid : c.Valid A b)
    (legal : T.card ≤ t ∨ T = univ) (first : sent ⊆ old) (last : old ⊆ r)
    (gap : Adapter.Gap c (snapshot r)) {de : Diff (K γ d t)} {choice : Option Bool}
    (good : c.Sound x T w (.released b de choice))
    (pass : eligible (voteChecks c r old (flag c sent
      (Adapter.published c.code (c.released x b (deck w) T)) p) q) = true) :
    let ys := Adapter.published c.code (c.released x b (deck w) T)
    c.output x b (deck w) T = c.ideal x b ∧
    ∀ i : Fin d.n, i ∉ r →
      (reconstructed c ys.length (receive c sent ys p i)).map (· % (c.pub.p:ℤ)) =
        Adapter.published c.code (c.ideal x b) := by
  intro ys
  obtain ⟨modEq,answer⟩ := releaseMod c (T := T) (b := b) w x
    (a := Nat.ofBits w.1) (de := de) (good b de choice rfl)
  refine ⟨answer,?_⟩
  intro i hi
  have equal := (commonRelease c first last gap (publishedSize c valid w x legal) pass i hi).2
  unfold ys
  rw [equal,publishedMap,modEq]

end CRTActive.Hybrid.Wire
