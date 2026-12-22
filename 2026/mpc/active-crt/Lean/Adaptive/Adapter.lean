module
public import Adaptive.Office

/-!
# Online conversion of service calls to the arithmetic interface

A sender that is already corrupt can supply unrelated residues to
different parties. Its packet is an input from the driver. For an
honest sender the adapter uses only the exposed recipients' states.
Frozen rosters are recorded separately from the current roster. The
view of a pending call contains the same offer as its completed view,
even on a path that terminates before a response.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Adapter

open Finset Protocol Signals Concrete Gates HybridCost
open HybridCalls (Frozen Packet Offer BoundLeak Projection Agree bounds zero)

variable {γ : Type} {d : Sizes Empty} {s t n : ℕ}
variable (c : Spec γ d t s)

def Gap (f : Frozen d.n) : Prop :=
  (d.R : ℤ)*level d^128 < (Checks.modulus c.pub.q f.honest : ℤ)

theorem arithmetic : 4 ≤ level d ∧ (c.pub.p : ℤ) ≤ level d := by
  have ar := arithmeticScale c.pub.positive c.pub.seed c.pub.pos 0 0
  simpa only [level,c.pub.length,Int.natCast_pow,Nat.cast_ofNat] using
    And.intro ar.2.1 ar.2.2.1

theorem slack {f : Frozen d.n} {a : ℕ} (gap : Gap c f) (ha : a+1 < 128) :
    2 * (4 * ((d.R : ℤ)*level d^a)) < (Checks.modulus c.pub.q f.honest : ℤ) := by
  have h₁ := c.params.r
  have h₂ := (arithmetic c).1
  have h₃ : |4 * ((d.R : ℤ)*level d^a)| ≤ (d.R : ℤ)*level d^(a+1) :=
    rawSlack h₁ h₂ (by rw [singleton,abs_of_nonneg (by positivity)])
  have h := Parameters.centeredSmall c.params.r0 c.params.l gap h₃ ha
  rw [abs_of_nonneg (by positivity)] at h
  exact h

/-- Observation before a reply, after a veto or after a delivery. -/
def observe {V : Type} (a : Offer V) (answer : Option (V → Bool)) :
    V × Option (Option Bool × Bool) :=
  (a.leak,answer.map fun k => (a.transcript k).2)

theorem pendingCall {V : Type} (a : Offer V) : observe a none = (a.leak,none) := rfl

theorem finished {V : Type} (a : Offer V) (k : V → Bool) :
    observe a (some k) = (a.leak,some ((a.transcript k).2.1,a.answer (k a.leak))) := by
  rw [← HybridCalls.Offer.replyRule]
  rfl

theorem refused {V : Type} {a : Offer V} (reject : a.eligible = false) (k : V → Bool) :
    observe a (some k) = (a.leak,some (none,false)) := by
  simp [observe,HybridCalls.Offer.transcript,reject]

/-- A call can remain pending through any number of activations.
A refusal leaves the arithmetic transcript at the preceding stage. -/
def commit (status : Option Bool) (a : Submission γ d t) : Option (Submission γ d t) :=
  if status = some true then some a else none

theorem unchanged {status : Option Bool} (h : status ≠ some true)
    (r : Roster d) (clock : Clock γ d t) (v : View γ d s) (a : Submission γ d t) :
    c.update r clock v (commit status a) = clock := by rw [commit,ite_eq_right h]; rfl

/-- Read just the recorded coordinates belonging to recipients that
were already corrupt when the service enrolled. -/
def disclosed (f : Frozen d.n) (v : View γ d s) (get : Exposed γ → ℤ) :
    Projection c.pub.q :=
  fun i => if hi : i ∈ f.corrupt then
    ((v.1 ⟨i,mem_range.mp (mem_sdiff.mp hi).1⟩).map fun e => (get e : ZMod (c.pub.q i)))
  else none

variable {x : Circuit.Wires} {T r : Roster d} {w : Coins γ d s} {clock : Clock γ d t}

theorem disclosedRead {f : Frozen d.n} (past : f.corrupt ⊆ roster r)
    (get : Exposed γ → ℤ) (value : ℤ)
    (seen : ∀ j ∈ r, ∀ e, c.disclosedAt x T (deck w) r j = some e →
      (get e : ZMod (c.pub.q j.val)) = (value : ZMod (c.pub.q j.val))) :
    disclosed c f (c.read x T w r clock) get = HybridCalls.coordinates c.pub.q f.corrupt value := by
  funext i
  by_cases hi : i ∈ f.corrupt
  · let j : Fin d.n := ⟨i,mem_range.mp (mem_sdiff.mp hi).1⟩
    have hj : j ∈ r := mem_roster.mp (past hi)
    obtain ⟨e,h⟩ : ∃ e, c.disclosedAt x T (deck w) r j = some e := by
      simp [Spec.disclosedAt,hj]
    simp only [disclosed,Spec.read,HybridCalls.coordinates,HybridCalls.project,
      dite_eq_left hi,ite_eq_left hi]
    change (c.disclosedAt x T (deck w) r j).map _ = _
    rw [h,Option.map_some]
    exact congrArg some (seen j hj e h)
  · simp [disclosed,HybridCalls.coordinates,HybridCalls.project,hi]

theorem remCast (q : ℕ) (z : ℤ) : ((z % (q:ℤ) : ℤ) : ZMod q) = (z : ZMod q) :=
  (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.emod_emod _ _)

/-- Honest calls expose just the corrupted-recipient projection.
For a corrupted owner the driver knows its own packet and can run
the entire service, including mandatory rejection. -/
def offer (f : Frozen d.n) (owner : ℕ) (M : ℤ) (packet : Packet)
    (v : View γ d s) (get : Exposed γ → ℤ) : Offer (BoundLeak c.pub.q) :=
  if owner ∈ f.corrupt then bounds f c.pub.q owner M packet
  else ⟨⟨none,disclosed c f v get⟩,true⟩

def field : Fin 4 → Fin 6
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 4

def power : Fin 4 → ℕ
  | 0 => 5
  | _ => 14

abbrev Pack (γ : Type) (d : Sizes Empty) := Packets γ d.n

def maskOffer (P : Pack γ d) (j : γ) (i : ℕ) (k : Fin 4) (v : View γ d s) :=
  offer c P.prep i ((d.R:ℤ)*level d^(power k))
    (fun a => Slots.point (P.masks j i a) (field k)) v
    (fun e => e.columns j i (field k))

def maskPackets (c : Spec γ d t s) (P : Pack γ d) (w : Coins γ d s)
    (j : γ) (i : ℕ) (k : Fin 4) : Packet :=
  fun a => Slots.point (P.received c.pub.p (deck w) j i a) (field k)

theorem maskLeak (P : Pack γ d) (past : P.prep.corrupt ⊆ roster r)
    (gap : Gap c P.prep) (j : γ) {i : ℕ} (hi : i < d.n) (k : Fin 4) :
    maskOffer c P j i k (c.read x T w r clock) =
      bounds P.prep c.pub.q i ((d.R:ℤ)*level d^(power k)) (maskPackets c P w j i k) := by
  by_cases bad : i ∈ P.prep.corrupt
  · rw [maskOffer,offer,ite_eq_left bad]
    unfold maskPackets
    simp only [Packets.received,ite_eq_left bad]
  have honest : i ∈ P.prep.honest :=
    Classical.byContradiction fun h => bad (mem_sdiff.mpr ⟨mem_range.mpr hi,h⟩)
  let value := Slots.point (distributions c.pub.p ((deck w).gate j) i) (field k)
  have vis : disclosed c P.prep (c.read x T w r clock) (fun e => e.columns j i (field k)) =
      HybridCalls.coordinates c.pub.q P.prep.corrupt value := by
    apply disclosedRead c past
    intro a ha e he
    simp only [Spec.disclosedAt,ha,ite_true,Option.some.injEq] at he
    subst e
    exact remCast _ _
  have pos : power k + 1 < 128 := by fin_cases k <;> decide
  have small : |value| ≤ d.R * level d ^ power k := by
    obtain ⟨hu,ha,hb,hc⟩ := physicalRaw w j i hi
    fin_cases k
    · exact hu
    · exact ha
    · exact hb
    · exact hc
  have sent : Agree c.pub.q P.prep.honest (maskPackets c P w j i k) (fun _ => value) := by
    intro a _
    simp only [maskPackets,Packets.received,ite_eq_right bad,value]
  rw [HybridCalls.boundsOfHonest (c.pub.valid.mono P.prep.subset) honest
      (slack c gap pos) ((singleton _ _).mp (acceptsSmall small)) sent,
    maskOffer,offer,ite_eq_right bad,vis]

def inputOffer (P : Pack γ d) (i : ℕ) (v : View γ d s) :=
  offer c P.inputs (c.owner i).val ((d.R:ℤ)*level d^7) (P.msg i) v (fun e => e.slots i)

def inputPacket (P : Pack γ d) (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s)
    (i : ℕ) : Packet :=
  if (c.owner i).val ∈ P.inputs.corrupt then P.msg i
  else fun _ => c.partialInput x T i + c.pub.p * (deck w).input i

theorem inputLeak (P : Pack γ d) (past : P.inputs.corrupt ⊆ roster r)
    (gap : Gap c P.inputs) (i : ℕ) :
    inputOffer c P i (c.read x T w r clock) =
      bounds P.inputs c.pub.q (c.owner i).val ((d.R:ℤ)*level d^7)
        (inputPacket c P x T w i) := by
  by_cases bad : (c.owner i).val ∈ P.inputs.corrupt
  · simp only [inputOffer,offer,inputPacket,ite_eq_left bad]
  have honest : (c.owner i).val ∈ P.inputs.honest :=
    Classical.byContradiction fun h => bad (mem_sdiff.mpr ⟨mem_range.mpr (c.owner i).isLt,h⟩)
  let value := c.partialInput x T i + c.pub.p * (deck w).input i
  have vis : disclosed c P.inputs (c.read x T w r clock) (fun e => e.slots i) =
      HybridCalls.coordinates c.pub.q P.inputs.corrupt value := by
    apply disclosedRead c past
    intro a ha e he
    simp only [Spec.disclosedAt,ha,ite_true,Option.some.injEq] at he
    subst e
    exact remCast _ _
  have pass := (honestInput c.params.r (arithmetic c).1
    (show (0:ℤ) < c.pub.p by exact_mod_cast c.pub.pos) (arithmetic c).2
    (c.smallInput x T i) (quotientBound w i)).2
  have sent : Agree c.pub.q P.inputs.honest (inputPacket c P x T w i)
      (fun _ => value) := by
    intro a _
    simp only [inputPacket,ite_eq_right bad,value]
  rw [HybridCalls.boundsOfHonest (c.pub.valid.mono P.inputs.subset) honest
      (slack c gap (by decide : 7+1 < 128)) ((singleton _ _).mp pass) sent,
    inputOffer,offer,ite_eq_right bad,vis]


/-- A mask sender is recorded when it is corrupt at enrollment.
Only corrupted senders contribute packet-dependent terms to the
submission. The other columns come from the arithmetic engine. -/
def deal (P : Pack γ d) : Deal γ where
  senders := P.prep.corrupt
  supplied j i := if i ∈ P.prep.corrupt then P.decoded c.pub.q j i else Circuit.blank

def maskAccepted (P : Pack γ d) (v : View γ d s) (veto : γ → ℕ → Fin 4 → Bool) :=
  ∀ j i, i < d.n → ∀ k, (maskOffer c P j i k v).answer (veto j i k) = true

theorem legalDeal (P : Pack γ d) (past : P.prep.corrupt ⊆ roster r)
    {v : View γ d s} {veto : γ → ℕ → Fin 4 → Bool} (pass : maskAccepted c P v veto) :
    Spec.LegalMask r (deal c P) := by
  refine ⟨past,?_⟩
  intro j i bad
  have hi : i < d.n := mem_range.mp (mem_sdiff.mp bad).1
  have small (k : Fin 4) := (singleton _ _).mpr (HybridCalls.boundsPass.mp
    (show (bounds P.prep c.pub.q i ((d.R:ℤ)*level d^(power k))
      (fun a => Slots.point (P.masks j i a) (field k))).answer (veto j i k) = true by
      simpa only [maskOffer,offer,ite_eq_left (show i ∈ P.prep.corrupt from bad)]
        using pass j i hi k)).1
  change i ∈ P.prep.corrupt at bad
  simp only [deal,ite_eq_left bad]
  exact ⟨small 0,small 1,small 2,small 3⟩

def blank : Submission γ d t :=
  ⟨blankDeal _,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => (0,0),false⟩

def setup (P : Pack γ d) : Submission γ d t := {blank with mask := deal c P}

theorem prepare (P : Pack γ d) (past : P.prep.corrupt ⊆ roster r)
    {v : View γ d s} {veto : γ → ℕ → Fin 4 → Bool} (pass : maskAccepted c P v veto) :
    c.update r .setup v (some (setup c P)) = .aux (deal c P) := by
  rw [Spec.update,Spec.tick,ite_eq_left]
  · rfl
  · exact legalDeal c P past pass

/-- On a later corruption the owner discloses its own input and
quotient. If the owner was already corrupt when the service ran,
the extractor uses its original frozen packet. -/
def replacement (P : Pack γ d) (v : View γ d s) (i : ℕ) : ℤ :=
  if i < d.inputs then
    if (c.owner i).val ∈ P.inputs.corrupt then Checks.decode c.pub.q P.inputs.honest (P.msg i)
    else
      let known := ((v.1 (c.owner i)).bind fun e => e.owned i).getD (0,0)
      known.1 + c.pub.p * known.2
  else 0

def inputAccepted (P : Pack γ d) (v : View γ d s) (veto : ℕ → Bool) :=
  ∀ i < d.inputs, (inputOffer c P i v).answer (veto i) = true

theorem replacementAt (P : Pack γ d) {i : ℕ}
    (hi : i < d.inputs) (hc : c.owner i ∈ r) :
    replacement c P (c.read x T w r clock) i =
      if (c.owner i).val ∈ P.inputs.corrupt then Checks.decode c.pub.q P.inputs.honest (P.msg i)
      else c.partialInput x T i + c.pub.p * (deck w).input i := by
  simp [replacement,hi,Spec.read,Spec.disclosedAt,hc]

theorem replaceLegal (P : Pack γ d) {veto : ℕ → Bool}
    (pass : inputAccepted c P (c.read x T w r clock) veto) :
    c.Replace r (replacement c P (c.read x T w r clock)) := by
  intro i hc
  by_cases hi : i < d.inputs
  · rw [replacementAt c P hi hc]
    split
    · rename_i bad
      have h := pass i hi
      rw [inputOffer,offer,ite_eq_left bad] at h
      exact (singleton _ _).mpr (HybridCalls.boundsPass.mp h).1
    · exact (honestInput c.params.r (arithmetic c).1
        (show (0:ℤ) < c.pub.p by exact_mod_cast c.pub.pos) (arithmetic c).2
        (c.smallInput x T i) (quotientBound w i)).2
  · rw [replacement,ite_eq_right hi]
    apply acceptsSmall
    rw [abs_zero]
    unfold level
    positivity

/-- This formula applies to a deadline strictly after input enrollment.
It never asks the service to reconstruct on a later roster. -/
theorem replacementDecodes (P : Pack γ d) (past : P.inputs.corrupt ⊆ roster r)
    (gap : Gap c P.inputs) {later : Frozen d.n} (sub : later.honest ⊆ P.inputs.honest)
    (size : Gap c later) {veto : ℕ → Bool}
    (pass : inputAccepted c P (c.read x T w r clock) veto)
    {i : ℕ} (hi : i < d.inputs) (hc : c.owner i ∈ r) :
    replacement c P (c.read x T w r clock) i =
      Checks.decode c.pub.q later.honest (inputPacket c P x T w i) := by
  have h := pass i hi
  rw [inputLeak c P past gap] at h
  rw [replacementAt c P hi hc]
  split
  · rename_i bad
    rw [(inputAt (c.pub.valid.mono P.inputs.subset) sub c.params.r (arithmetic c).1 size h).1,
      inputPacket,ite_eq_left bad]
  · rename_i honest
    have small := (honestInput c.params.r (arithmetic c).1
      (show (0:ℤ) < c.pub.p by exact_mod_cast c.pub.pos) (arithmetic c).2
      (c.smallInput x T i) (quotientBound w i)).1
    symm
    apply Checks.decodeUnique (c.pub.valid.mono later.subset) _
      (Parameters.centeredSmall c.params.r0 c.params.l size small (by decide))
    intro k _
    rw [inputPacket,ite_eq_right honest]

/-- Individual king replies, with independent call rosters and vetoes. -/
structure Reply (n : ℕ) where
  f : Frozen n
  king : Fin n
  msg : Packet
  veto : Bool

def hear (m : Reply d.n) :=
  bounds m.f c.pub.q m.king.val c.pub.p m.msg

def short (m : Reply d.n) : Prop := (hear c m).answer m.veto = true

def readReply (m : Reply d.n) := Checks.decode c.pub.q m.f.honest m.msg

theorem smallReply {m : Reply d.n} (h : short c m) :
    accepts c.pub.p (readReply c m) :=
  (singleton _ _).mpr (HybridCalls.boundsPass.mp h).1

theorem sameReply {m : Reply d.n} {i : ℕ} (hi : i ∈ m.f.honest) :
    (m.msg i : ZMod (c.pub.q i)) = (readReply c m : ZMod (c.pub.q i)) :=
  (Checks.decodeAt (c.pub.valid.mono m.f.subset) _ hi).symm

abbrev Replies (γ : Type) (d : Sizes Empty) (t : ℕ) := K γ d t → Reply d.n

def approved (M : Replies γ d t) (os : Code (K γ d t)) :=
  ∀ o ∈ os, short c (M o.key)

open scoped Classical in
def row (M : Replies γ d t) (os : Code (K γ d t)) : Row (K γ d t) :=
  fun k => if k ∈ os.map Instruction.key then readReply c (M k) else 0

theorem rowAt {M : Replies γ d t} {os : Code (K γ d t)} {o : Instruction (K γ d t)}
    (mem : o ∈ os) : row c M os o.key = readReply c (M o.key) := by
  classical
  rw [row,ite_eq_left (List.mem_map.mpr ⟨o,mem,rfl⟩)]

theorem rowSmall {M : Replies γ d t} {os : Code (K γ d t)} (pass : approved c M os) :
    c.Small (row c M os) := by
  classical
  intro k
  rw [row]
  split
  · rename_i hk
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hk
    exact smallReply c (pass o ho)
  · exact acceptsSmall (by simp)

def lock (P : Pack γ d) (v : View γ d s) (M : Replies γ d t) : Submission γ d t :=
  {blank with inputs := replacement c P v, auxiliary := row c M c.code}

def initial (P : Pack γ d) (r : Roster d) (v : View γ d s) (M : Replies γ d t) :
    Batch γ d t :=
  ⟨deal c P,r,replacement c P v,fun _ => 0,row c M c.code⟩

theorem deadline (P : Pack γ d) {veto : ℕ → Bool} {M : Replies γ d t}
    (pass : inputAccepted c P (c.read x T w r (.aux (deal c P))) veto)
    (aux : approved c M c.code) :
    let v := c.read x T w r (.aux (deal c P))
    c.update r (.aux (deal c P)) v (some (lock c P v M)) = .gates (initial c P r v M) 0 := by
  intro v
  rw [Spec.update,Spec.tick,ite_eq_left]
  · rfl
  · exact ⟨replaceLegal c P pass,rowSmall c aux⟩

def advance (M : Replies γ d t) (i : ℕ) : Submission γ d t :=
  {blank with ordinary := row c M (c.code.take (i+1))}

def atGate (b : Batch γ d t) (M : Replies γ d t) (i : ℕ) :=
  {b with z := row c M (c.code.take i)}

theorem first (P : Pack γ d) (M N : Replies γ d t) (v : View γ d s) :
    atGate c (initial c P r v M) N 0 = initial c P r v M := by
  simp [atGate,initial]
  funext k
  simp [row]

theorem step (b : Batch γ d t) (M : Replies γ d t) (v : View γ d s)
    {i : ℕ} (hi : i < c.code.length) (pass : approved c M (c.code.take (i+1))) :
    c.update r (.gates (atGate c b M i) i) v (some (advance c M i)) =
      .gates (atGate c b M (i+1)) (i+1) := by
  have prior : c.PrefixOK (atGate c b M i) i (advance c M i).ordinary := by
    intro o ho
    have h : o ∈ c.code.take (i+1) := by
      apply List.mem_of_mem_take (i := i)
      simpa [List.take_take] using ho
    exact (rowAt c (M := M) h).trans (rowAt c (M := M) ho).symm
  rw [Spec.update,Spec.tick,ite_eq_left hi,ite_eq_left]
  · rfl
  · exact ⟨rowSmall c pass,prior⟩

theorem challenge (b : Batch γ d t) (M : Replies γ d t) (v : View γ d s) :
    c.update r (.gates (atGate c b M c.code.length) c.code.length) v (some blank) =
      .coin {b with z := row c M c.code} := by
  simp [Spec.update,Spec.tick,atGate]


def committed (P : Pack γ d) (r : Roster d) (v : View γ d s) (C Z : Replies γ d t) :=
  {initial c P r v C with z := row c Z c.code}

/-- The masked rows of the engine agree with the arithmetic performed
locally on the private packets. In particular, this covers the two
wide columns, which were never range checked. -/
theorem maskAt (P : Pack γ d) {i : ℕ} (hi : i ∈ P.prep.honest)
    (w : Coins γ d s) (k : K γ d t) (j : Fin 6) :
    (Slots.point (c.masks (deal c P) (deck w) k) j : ZMod (c.pub.q i)) =
      (Masks.moment (range d.n)
        (fun a => Slots.point (P.received c.pub.p (deck w) k.1 a i) j) k.2.val :
        ZMod (c.pub.q i)) := by
  have same : c.masks (deal c P) (deck w) =
      table (P.frame c.pub.q d.inputs (deck w)) d.n t c.pub.p (deck w) := by
    funext u
    have h : sent (c.frame (beginning (deal c P)) (deck w)) c.pub.p (deck w) u.1 =
        sent (P.frame c.pub.q d.inputs (deck w)) c.pub.p (deck w) u.1 := by
      funext a
      by_cases bad : a ∈ P.prep.corrupt <;>
        simp [sent,Spec.frame,beginning,deal,Packets.frame,bad]
    exact congrArg (fun z => moments (range d.n) z u.2.val) h
  rw [same]
  exact Packets.deliveredRow c.pub.valid hi _ _ _ _ _

theorem inputAtHolder (P : Pack γ d) (past : P.inputs.corrupt ⊆ roster r)
    (C Z : Replies γ d t) (a : ℕ) {i : ℕ} (hi : i ∈ P.inputs.honest) :
    let b := committed c P r (c.read x T w r clock) C Z
    (c.inputs x T b (deck w) a : ZMod (c.pub.q i)) =
      (inputPacket c P x T w a i : ZMod (c.pub.q i)) ∨ d.inputs ≤ a := by
  intro b
  by_cases ha : a < d.inputs
  · left
    change ((if (c.owner a).val ∈ roster r then replacement c P (c.read x T w r clock) a
      else c.partialInput x T a + c.pub.p * (deck w).input a : ℤ) : ZMod (c.pub.q i)) = _
    by_cases bad : (c.owner a).val ∈ P.inputs.corrupt
    · rw [ite_eq_left (past bad),replacementAt c P ha (mem_roster.mp (past bad)),
        ite_eq_left bad,inputPacket,ite_eq_left bad]
      exact Checks.decodeAt (c.pub.valid.mono P.inputs.subset) _ hi
    · rw [inputPacket,ite_eq_right bad]
      split
      · rename_i now
        rw [replacementAt c P ha (mem_roster.mp now),ite_eq_right bad]
      · rfl
  · exact Or.inr (not_lt.mp ha)

/-- Masks satisfy the numerical bounds needed for evaluation whenever
the four actual dealer checks have all succeeded. -/
theorem boundedMasks {m : Deal γ} (good : Spec.LegalMask r m)
    (w : Coins γ d s) (k : K γ d t) :
    BoundedRow d.R (level d) (c.masks m (deck w) k) := by
  have vals : Short d.R (level d) (c.frame (beginning m) (deck w)) := by
    refine ⟨?_,fun j i h => (good.2 j i h).1,fun j i h => (good.2 j i h).2.1,
      fun j i h => (good.2 j i h).2.2.1,fun j i h => (good.2 j i h).2.2.2⟩
    intro i hi
    simp [Spec.frame,beginning] at hi
  have hk := k.2.isLt.trans_le (Nat.sub_le d.n t)
  have each (i : ℕ) (hi : i < d.n) := rawBounds w vals k.1 i hi c.pub.p
  have ar := arithmetic c
  exact ⟨(ordinaryRow c.params.r ar.1 c.params.growth hk (fun i hi => (each i hi).1)).2,
    (auxiliaryRow c.params.r ar.1 c.params.growth hk (fun i hi => (each i hi).2.1)).2,
    (auxiliaryRow c.params.r ar.1 c.params.growth hk (fun i hi => (each i hi).2.2.1)).2,
    (auxiliaryRow c.params.r ar.1 c.params.growth hk (fun i hi => (each i hi).2.2.2)).2⟩

theorem boundedInputs (b : Batch γ d t) (good : c.Replace b.frozen b.replacements)
    (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) (i : ℕ) :
    |c.inputs x T b (deck w) i| ≤ (d.R:ℤ)*level d^16 := by
  simp only [Spec.inputs,wires,Spec.frame,mem_roster]
  split
  · rename_i h
    exact (inputSlack c.params.r (arithmetic c).1 (good i h)).2.2
  · exact (inputSlack c.params.r (arithmetic c).1
      (honestInput c.params.r (arithmetic c).1
        (show (0:ℤ) < c.pub.p by exact_mod_cast c.pub.pos) (arithmetic c).2
        (c.smallInput x T i) (quotientBound w i)).2).2.2

structure Valid (b : Batch γ d t) : Prop where
  mask : Spec.LegalMask b.frozen b.mask
  inputs : c.Replace b.frozen b.replacements
  z : c.Small b.z
  aux : c.Small b.c

theorem validated (P : Pack γ d) (past : P.prep.corrupt ⊆ roster r)
    {C Z : Replies γ d t} {maskVeto : γ → ℕ → Fin 4 → Bool} {inputVeto : ℕ → Bool}
    {v : View γ d s} (prep : maskAccepted c P v maskVeto)
    (pass : inputAccepted c P (c.read x T w r clock) inputVeto)
    (aux : approved c C c.code) (main : approved c Z c.code) :
    Valid c (committed c P r (c.read x T w r clock) C Z) :=
  ⟨legalDeal c P past prep,replaceLegal c P pass,rowSmall c main,rowSmall c aux⟩

def pair (A B : Replies γ d t) : Diff (K γ d t) :=
  fun k => (row c A c.code k,row c B c.code k)

theorem pairLegal {A B : Replies γ d t} (left : approved c A c.code)
    (right : approved c B c.code) : c.Pair (pair c A B) :=
  fun k => ⟨rowSmall c left k,rowSmall c right k⟩


/-- Both preliminary differences from each gate are sent to the first
round of zero services. The gate order fixes the serialization. -/
def differences {J : Type} (de : Diff J) : Code J → List (ℤ × ℤ) → List ℤ
| o::os,(u,v)::vs => (u-(de o.key).1) :: (v-(de o.key).2) :: differences de os vs
| _,_ => []

def splitPairs {J : Type} : List J → List J × List J
| [] => ([],[])
| [x] => ([x],[])
| x::y::zs =>
    let rest := splitPairs zs
    (x::rest.1,y::rest.2)

/-- Send all first differences, then all second differences. -/
def concatenate {J : Type} (zs : List J) := (splitPairs zs).1 ++ (splitPairs zs).2

theorem memConcat {J : Type} (a : J) (zs : List J) : a ∈ concatenate zs ↔ a ∈ zs := by
  induction zs using splitPairs.induct with
  | case1 => simp [concatenate,splitPairs]
  | case2 x => simp [concatenate,splitPairs]
  | case3 x y zs ih =>
    simp only [concatenate,splitPairs,List.mem_append,List.mem_cons] at ih ⊢
    tauto

theorem authenticate {J : Type} {p a : ℕ} {de : Diff J} {z : Row J} {v : J → Tape}
    {os : Code J} {y : Circuit.Wires}
    (passed : Signals.passed p (differences de os (pending a z v y os))) :
    prelim p de os (pending a z v y os) := by
  induction os generalizing y with
  | nil => trivial
  | cons o os ih =>
    simp only [Signals.passed,pending,differences,List.forall_mem_cons,
      Int.cast_sub,sub_eq_zero] at passed
    rw [pending,prelim]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ _ p).mp passed.1.symm,
      (ZMod.intCast_eq_intCast_iff _ _ p).mp passed.2.1.symm,ih passed.2.2⟩

def fits (d : Sizes Empty) (zs : List ℤ) :=
  ∀ y ∈ zs, |y| ≤ (d.R:ℤ)*level d^31

theorem testSizes {z aux : Row (K γ d t)} {de : Diff (K γ d t)} {a : ℕ}
    {v : K γ d t → Tape} {y : Circuit.Wires} {os : Code (K γ d t)}
    (lit : ∀ o ∈ os, literal (level d) o.left ∧ literal (level d) o.right)
    (wire : ∀ i, |y i| ≤ (d.R:ℤ)*level d^16)
    (small : ∀ k, BoundedRow d.R (level d) (v k))
    (ordinary : c.Small z) (auxiliary : c.Small aux) (pairOK : c.Pair de)
    (coin : a < 2^s) :
    fits d (differences de os (pending a z v y os)) ∧
    fits d (residuals de a z aux v os) := by
  induction os generalizing y with
  | nil => simp [fits,differences,residuals]
  | cons o os ih =>
    have ar := arithmetic c
    have sc := small o.key
    have h := lit o List.mem_cons_self
    have hcoin : |(a:ℤ)| ≤ level d := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast coin.le) c.params.bits
    have growth : Parameters.Growth d.R (level d) (factors o y) (v o.key)
        a (de o.key).1 (de o.key).2 (z o.key) (aux o.key) :=
      Parameters.growthTable c.params.r c.params.l
        (argBound c.params.r ar.1 y wire o.left h.1)
        (argBound c.params.r ar.1 y wire o.right h.2)
        sc.u sc.a sc.b sc.aux hcoin (replySlack ar.1 ar.2 (pairOK o.key).1).2
        (replySlack ar.1 ar.2 (pairOK o.key).2).2
        (replySlack ar.1 ar.2 (ordinary o.key)).2 (replySlack ar.1 ar.2 (auxiliary o.key)).2
    have wnext : ∀ i, |Signals.next z v o y i| ≤ (d.R:ℤ)*level d^16 := by
      rintro (_|i)
      · exact growth.main
      · exact wire i
    have tail := ih (fun k hk => lit k (List.mem_cons_of_mem _ hk)) wnext
    rw [pending,differences]
    change fits d _ ∧ fits d (verification a (de o.key).1 (de o.key).2 (z o.key)
      (aux o.key) (v o.key) :: residuals de a z aux v os)
    simp only [fits,List.forall_mem_cons]
    exact ⟨⟨growth.leftCheck,growth.rightCheck,tail.1⟩,growth.last,tail.2⟩

abbrev Columns := ℕ → List ℤ

def image (q : ℕ) (zs : List ℤ) := zs.map fun y : ℤ => (y : ZMod q)

def readAt (zs : List ℤ) (j : ℕ) := zs[j]?.getD 0

theorem mapConcat (q : ℕ) (zs : List ℤ) :
    image q (concatenate zs) = concatenate (image q zs) := by
  have eq : (image q (splitPairs zs).1,image q (splitPairs zs).2) = splitPairs (image q zs) := by
    induction zs using splitPairs.induct with
    | case1 => rfl
    | case2 => rfl
    | case3 x y zs ih =>
      change _ = splitPairs ((x : ZMod q) :: (y : ZMod q) :: image q zs)
      rw [splitPairs,splitPairs,← ih]
      rfl
  unfold concatenate
  rw [← eq]
  exact List.map_append

theorem readImage {zs ys : List ℤ} {q : ℕ} (h : image q zs = image q ys) (i : ℕ) :
    (readAt zs i : ZMod q) = (readAt ys i : ZMod q) := by
  have eq := congrArg (fun l => (l[i]?).getD (0 : ZMod q)) h
  change (image q zs)[i]?.getD 0 = (image q ys)[i]?.getD 0 at eq
  rw [image,image,List.getElem?_map,List.getElem?_map] at eq
  unfold readAt
  cases l : zs[i]? <;> cases m : ys[i]? <;>
    simp only [l,m,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      Int.cast_zero] at eq ⊢ <;> exact eq

/-- Independent frozen rosters and vetoes, one per padded batch. -/
structure Tests (d : Sizes Empty) where
  f : ℕ → Frozen d.n
  veto : ℕ → Bool

def blocks (t len : ℕ) (d : Sizes Empty) := len ⌈/⌉ (d.n-t)

def packet (h : ℕ) (cols : Columns) (k : ℕ) : HybridCalls.Batch h :=
  fun j i => readAt (cols i) (k*h+j.val)

def test (U : Tests d) (cols : Columns) (k : ℕ) :=
  zero (U.f k) c.pub.q c.pub.p (packet (d.n-t) cols k)

def accepted (U : Tests d) (len : ℕ) (cols : Columns) :=
  ∀ k < blocks t len d, (test c U cols k).answer (U.veto k) = true

def projects (U : Tests d) (cols : Columns) (zs : List ℤ) :=
  ∀ k < blocks t zs.length d, ∀ i ∈ (U.f k).honest,
    image (c.pub.q i) (cols i) = image (c.pub.q i) zs

/-- The adapter is allowed to see the integer statistics in the
current trace. These determine every batch offer even if the check
fails or the roster has changed by the time the answer is requested. -/
theorem testLeak {U : Tests d} {cols : Columns} {zs : List ℤ}
    (visible : projects c U cols zs) {k : ℕ} (hk : k < blocks t zs.length d) :
    test c U cols k = test c U (fun _ => zs) k := by
  apply HybridCalls.zeroFixed (c.pub.valid.mono (U.f k).subset)
  intro j i hi
  exact readImage (visible k hk i hi) _

theorem testPassed {U : Tests d} {cols : Columns} {zs : List ℤ}
    (visible : projects c U cols zs) (size : fits d zs)
    (gap : ∀ k < blocks t zs.length d, Gap c (U.f k))
    (pass : accepted c U zs.length cols) : Signals.passed c.pub.p zs := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  have hh : 0 < d.n-t := by have := c.majority; omega
  let h := d.n-t
  let k := i/h
  let j : Fin h := ⟨i%h,Nat.mod_lt _ hh⟩
  have hk : k < blocks t zs.length d := by
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    rw [mul_comm]
    exact hi.trans_le (paddedBounds hh zs.length).1
  have hp := pass k hk
  rw [testLeak c visible hk] at hp
  have index : k*h+j.val = i := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  apply HybridCalls.zeroCoordinate (c.pub.valid.mono (U.f k).subset) (j := j)
    (Parameters.centeredSmall c.params.r0 c.params.l (gap k hk)
      (size _ (List.getElem_mem hi)) (by decide)) _ hp
  intro a _
  change (readAt zs (k*h+j.val) : ZMod (c.pub.q a)) = _
  simp [index,readAt,hi]


/-- Each holder performs arithmetic on its own packet components. -/
def localMask (P : Pack γ d) (w : Coins γ d s) (i : ℕ) (k : K γ d t) :=
  moments (range d.n) (fun j => P.received c.pub.p (deck w) k.1 j i) k.2.val

def localInput (P : Pack γ d) (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s)
    (i : ℕ) : Circuit.Wires :=
  fun j => if j < d.inputs then inputPacket c P x T w j i else 0

def localRow (M : Replies γ d t) (i : ℕ) : Row (K γ d t) :=
  fun k => (M k).msg i

def localPair (A B : Replies γ d t) (i : ℕ) : Diff (K γ d t) :=
  fun k => ((A k).msg i,(B k).msg i)

def localPre (P : Pack γ d) (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s)
    (Z A B : Replies γ d t) : Columns :=
  fun i => concatenate (differences (localPair A B i) c.code
    (pending (Nat.ofBits w.1) (localRow Z i) (localMask c P w i) (localInput c P x T w i) c.code))

def localLast (P : Pack γ d) (w : Coins γ d s) (Z C A B : Replies γ d t) : Columns :=
  fun i => residuals (localPair A B i) (Nat.ofBits w.1) (localRow Z i) (localRow C i)
    (localMask c P w i) c.code

def SameTape (q : ℕ) (u v : Tape) : Prop :=
  ∀ j, (Slots.point u j : ZMod q) = (Slots.point v j : ZMod q)

theorem maskSame (P : Pack γ d) {i : ℕ} (hi : i ∈ P.prep.honest)
    (w : Coins γ d s) (k : K γ d t) :
    SameTape (c.pub.q i) (localMask c P w i k) (c.masks (deal c P) (deck w) k) := by
  intro j
  rw [maskAt c P hi]
  fin_cases j <;> rfl

theorem inputSame (P : Pack γ d) (past : P.inputs.corrupt ⊆ roster r)
    (C Z : Replies γ d t) {i : ℕ} (hi : i ∈ P.inputs.honest) :
    let b := committed c P r (c.read x T w r clock) C Z
    Circuit.agrees (c.pub.q i) (localInput c P x T w i) (c.inputs x T b (deck w)) := by
  intro b j
  apply (ZMod.intCast_eq_intCast_iff _ _ (c.pub.q i)).mp
  rw [localInput]
  split
  · rename_i hj
    exact ((inputAtHolder c (x := x) (T := T) (w := w) (clock := clock)
      P past C Z j hi).resolve_right (not_le.mpr hj)).symm
  · rename_i hj
    have pad : (deck w).input j = 0 := (Slots.padded (Boxed.widen w).2).inputs j (not_lt.mp hj)
    simp [Spec.inputs,Spec.frame,wires,b,committed,initial,replacement,hj,pad,
      Spec.partialInput,Ideal.known,Spec.normalize]

section LocalEquations
variable {J : Type} {q : ℕ} {z z' u u' : Row J} {a : ℕ} {de de' : Diff J}
  {v v' : J → Tape} {y y' : Circuit.Wires} {os : Code J}

structure Equations (q : ℕ) (o : Instruction J) (z u : Row J) (de : Diff J)
    (v : J → Tape) (z' u' : Row J) (de' : Diff J) (v' : J → Tape) : Prop where
  mask : SameTape q (v o.key) (v' o.key)
  ordinary : (z o.key : ZMod q) = (z' o.key : ZMod q)
  auxiliary : (u o.key : ZMod q) = (u' o.key : ZMod q)
  left : ((de o.key).1 : ZMod q) = ((de' o.key).1 : ZMod q)
  right : ((de o.key).2 : ZMod q) = ((de' o.key).2 : ZMod q)

theorem propagate {o : Instruction J}
    (wire : Circuit.agrees q y y') (mask : SameTape q (v o.key) (v' o.key))
    (reply : (z o.key : ZMod q) = (z' o.key : ZMod q)) :
    Circuit.agrees q (Signals.next z v o y) (Signals.next z' v' o y') := by
  apply Circuit.pushEq wire
  apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
  rw [output,output,Int.cast_sub,Int.cast_sub,reply]
  exact congrArg (_ - ·) (mask 0)

theorem checksEqual (wire : Circuit.agrees q y y')
    (terms : ∀ o ∈ os, Equations q o z u de v z' u' de' v') (a : ℕ) :
    image q (differences de os (pending a z v y os)) =
      image q (differences de' os (pending a z' v' y' os)) ∧
    image q (residuals de a z u v os) = image q (residuals de' a z' u' v' os) := by
  induction os generalizing y y' with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    have h := terms o List.mem_cons_self
    have tail := ih (propagate wire h.mask h.ordinary)
      (fun i m => terms i (List.mem_cons_of_mem _ m))
    have f₁ := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Circuit.readEq wire o.left)
    have f₂ := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Circuit.readEq wire o.right)
    have hu : ((v o.key).u : ZMod q) = ((v' o.key).u : ZMod q) := h.mask 0
    have ha : ((v o.key).a : ZMod q) = ((v' o.key).a : ZMod q) := h.mask 2
    have hb : ((v o.key).b : ZMod q) = ((v' o.key).b : ZMod q) := h.mask 3
    have hv : ((v o.key).uAux : ZMod q) = ((v' o.key).uAux : ZMod q) := h.mask 4
    constructor
    · rw [pending,pending,differences,differences]
      simp only [image,List.map_cons,List.cons.injEq]
      refine ⟨?_,?_,tail.1⟩
      · simp only [sx,factors,Int.cast_sub,Int.cast_mul,f₁,ha,h.left]
      · simp only [sy,factors,Int.cast_sub,f₂,hb,h.right]
    · simp only [image,residuals,List.map_cons,List.cons.injEq]
      refine ⟨?_,tail.2⟩
      simp only [verification,check,auxOutput,output,Int.cast_add,Int.cast_sub,Int.cast_mul,
        h.ordinary,h.auxiliary,h.left,h.right,hu,ha,hb,hv]

theorem auxEqual (mask : ∀ o ∈ os, SameTape q (v o.key) (v' o.key)) :
    image q (Signals.aux v os) = image q (Signals.aux v' os) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have ha : ((v o.key).a : ZMod q) = ((v' o.key).a : ZMod q) := mask o List.mem_cons_self 2
    have hb : ((v o.key).b : ZMod q) = ((v' o.key).b : ZMod q) := mask o List.mem_cons_self 3
    have hv : ((v o.key).vAux : ZMod q) = ((v' o.key).vAux : ZMod q) := mask o List.mem_cons_self 5
    simp only [image,Signals.aux,List.map_cons,List.cons.injEq]
    exact ⟨by simp only [auxMessage,Int.cast_add,Int.cast_mul,ha,hb,hv],
      ih (fun j h => mask j (List.mem_cons_of_mem _ h))⟩

/-- Only previous replies are required for the current product.
This permits pending, malformed or missing replies at the live gate. -/
theorem throughOne (wire : Circuit.agrees q y y')
    (mask : ∀ o ∈ os, SameTape q (v o.key) (v' o.key)) (i : ℕ)
    (prior : ∀ o ∈ os.take i, (z o.key : ZMod q) = (z' o.key : ZMod q)) :
    image q ((main z v y os).take (i+1)) = image q ((main z' v' y' os).take (i+1)) := by
  induction os generalizing y y' i with
  | nil => rfl
  | cons o os ih =>
    have h := mask o List.mem_cons_self
    have hv : ((v o.key).v : ZMod q) = ((v' o.key).v : ZMod q) := h 1
    have f₁ := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Circuit.readEq wire o.left)
    have f₂ := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Circuit.readEq wire o.right)
    simp only [main,List.take_succ_cons,image,List.map_cons,List.cons.injEq]
    refine ⟨?_,?_⟩
    · simp only [mainMessage,product,factors,Int.cast_add,Int.cast_mul,f₁,f₂,hv]
    · cases i with
      | zero => rfl
      | succ i =>
        rw [List.take_succ_cons,List.forall_mem_cons] at prior
        exact ih (propagate wire h prior.1) (fun j m => mask j (List.mem_cons_of_mem _ m)) i prior.2

/-- A whole parallel layer may be observed before its first reply.
Fill future local replies with their canonical values solely for this
calculation. The available-product lemma eliminates every such value. -/
theorem mainEqual (wire : Circuit.agrees q y y')
    (mask : ∀ o ∈ os, SameTape q (v o.key) (v' o.key)) (i : ℕ)
    (prior : ∀ o ∈ os.take i, (z o.key : ZMod q) = (z' o.key : ZMod q)) :
    image q ((main z v y os).take (available os i)) =
      image q ((main z' v' y' os).take (available os i)) := by
  classical
  let temp : Row J := fun k => if k ∈ (os.take i).map Instruction.key then z k else z' k
  have old : ∀ o ∈ os.take i, z o.key = temp o.key := by
    intro o ho
    simp only [temp,ite_eq_left (List.mem_map.mpr ⟨o,ho,rfl⟩)]
  have all : ∀ o ∈ os.take os.length, (temp o.key : ZMod q) = (z' o.key : ZMod q) := by
    intro o _
    unfold temp
    split
    · rename_i hk
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hk
      rw [← e]
      exact prior a ha
    · rfl
  have eq := throughOne wire mask os.length all
  have le := (available_le os i).trans (Nat.le_succ _)
  rw [availableProducts _ _ _ _ old]
  simp only [image,List.map_take] at eq ⊢
  have taken := congrArg (List.take (available os i)) eq
  simpa only [List.take_take,min_eq_left le] using taken

end LocalEquations


/-- Fixed private packets and actual response bits for a complete path.
The gate packets can be supplied online. An earlier phase uses only
those entries it has reached. -/
structure Path (γ : Type) (d : Sizes Empty) (t : ℕ) where
  P : Pack γ d
  frozen : Roster d
  maskVeto : γ → ℕ → Fin 4 → Bool
  inputVeto : ℕ → Bool
  C : Replies γ d t
  Z : Replies γ d t
  A : Replies γ d t
  B : Replies γ d t
  pre : Tests d
  last : Tests d

variable (p : Path γ d t)

def anchor (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  committed c p.P p.frozen (c.read x T w p.frozen (.aux (deal c p.P))) p.C p.Z

def early (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  concatenate (differences (pair c p.A p.B) c.code
    (c.trace x T (deck w) w.1 (.coin (anchor c p x T w))).pre)

def late (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  (c.trace x T (deck w) w.1 (.test (anchor c p x T w) (pair c p.A p.B))).last

structure Active (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) : Prop where
  before : p.P.prep.corrupt ⊆ roster p.frozen
  recorded : p.P.inputs.corrupt ⊆ roster p.frozen
  prep : maskAccepted c p.P (c.read x T w p.frozen .setup) p.maskVeto
  input : inputAccepted c p.P (c.read x T w p.frozen (.aux (deal c p.P))) p.inputVeto
  aux : approved c p.C c.code
  main : approved c p.Z c.code
  left : approved c p.A c.code
  right : approved c p.B c.code

/-- Subset conditions for a recipient that is still honest during a
zero check. The recipient was present at each preceding frozen call. -/
structure Present (i : ℕ) : Prop where
  prep : i ∈ p.P.prep.honest
  input : i ∈ p.P.inputs.honest
  aux : ∀ o ∈ c.code, i ∈ (p.C o.key).f.honest
  ordinary : ∀ o ∈ c.code, i ∈ (p.Z o.key).f.honest
  left : ∀ o ∈ c.code, i ∈ (p.A o.key).f.honest
  right : ∀ o ∈ c.code, i ∈ (p.B o.key).f.honest

structure Enrolled (U : Tests d) (len : ℕ) : Prop where
  gap : ∀ k < blocks t len d, Gap c (U.f k)
  prior : ∀ k < blocks t len d, ∀ i ∈ (U.f k).honest, Present c p i

theorem actualSizes (h : Active c p x T w) :
    fits d (early c p x T w) ∧ fits d (late c p x T w) := by
  have ok : Valid c (anchor c p x T w) :=
    validated c p.P h.before h.prep h.input h.aux h.main
  have hsize := testSizes c c.literals (boundedInputs c _ ok.inputs x T w)
    (boundedMasks c ok.mask w) ok.z ok.aux (pairLegal c h.left h.right)
    (Nat.ofBits_lt_two_pow w.1)
  exact ⟨fun j m => hsize.1 j ((memConcat _ _).mp m),hsize.2⟩

theorem projections (past : p.P.inputs.corrupt ⊆ roster p.frozen)
    {i : ℕ} (atCall : Present c p i) :
    image (c.pub.q i) (localPre c p.P x T w p.Z p.A p.B i) =
      image (c.pub.q i) (early c p x T w) ∧
    image (c.pub.q i) (localLast c p.P w p.Z p.C p.A p.B i) =
      image (c.pub.q i) (late c p x T w) := by
  let b := anchor c p x T w
  have wire := inputSame c (x := x) (T := T) (w := w) (clock := .aux (deal c p.P))
    p.P past p.C p.Z atCall.input
  have eqs : ∀ o ∈ c.code, Equations (c.pub.q i) o
      (localRow p.Z i) (localRow p.C i) (localPair p.A p.B i) (localMask c p.P w i)
      b.z b.c (pair c p.A p.B) (c.masks b.mask (deck w)) := by
    intro o ho
    have same (U : Replies γ d t) (seen : i ∈ (U o.key).f.honest) :
        (localRow U i o.key : ZMod (c.pub.q i)) = (row c U c.code o.key : ZMod (c.pub.q i)) := by
      rw [rowAt c ho]
      exact sameReply c seen
    exact ⟨maskSame c p.P atCall.prep w o.key,same p.Z (atCall.ordinary o ho),
      same p.C (atCall.aux o ho),same p.A (atCall.left o ho),same p.B (atCall.right o ho)⟩
  have eq := checksEqual wire eqs (Nat.ofBits w.1)
  refine ⟨?_,eq.2⟩
  rw [localPre,early,mapConcat,mapConcat]
  exact congrArg concatenate eq.1

/-- At either call the trace alone and the checked small replies
determine the service's leaked vectors and eligibility. -/
theorem earlyOffer (past : p.P.inputs.corrupt ⊆ roster p.frozen)
    (rosters : Enrolled c p p.pre (early c p x T w).length) {k : ℕ}
    (hk : k < blocks t (early c p x T w).length d) :
    test c p.pre (localPre c p.P x T w p.Z p.A p.B) k =
      test c p.pre (fun _ => early c p x T w) k :=
  testLeak c (fun j h i hi => (projections c p past (rosters.prior j h i hi)).1) hk

theorem lateOffer (past : p.P.inputs.corrupt ⊆ roster p.frozen)
    (rosters : Enrolled c p p.last (late c p x T w).length) {k : ℕ}
    (hk : k < blocks t (late c p x T w).length d) :
    test c p.last (localLast c p.P w p.Z p.C p.A p.B) k =
      test c p.last (fun _ => late c p x T w) k :=
  testLeak c (fun j h i hi => (projections c p past (rosters.prior j h i hi)).2) hk

def preliminary (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  accepted c p.pre (early c p x T w).length (localPre c p.P x T w p.Z p.A p.B)

def residual (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  accepted c p.last (late c p x T w).length (localLast c p.P w p.Z p.C p.A p.B)

def differenceSubmission : Submission γ d t :=
  {blank with de := pair c p.A p.B}

theorem checked (h : Active c p x T w)
    (rosters : Enrolled c p p.pre (early c p x T w).length)
    (pass : preliminary c p x T w) (r : Roster d) :
    let b := anchor c p x T w
    c.update r (.coin b) (c.read x T w r (.coin b)) (some (differenceSubmission c p)) =
      .test b (pair c p.A p.B) := by
  intro b
  have projected : projects c p.pre (localPre c p.P x T w p.Z p.A p.B) (early c p x T w) :=
    fun k hk i hi => (projections c p h.recorded (rosters.prior k hk i hi)).1
  have eq := testPassed c projected (actualSizes c p h).1 rosters.gap pass
  rw [Spec.update,Spec.tick,ite_eq_left]
  · rfl
  · exact ⟨pairLegal c h.left h.right,
      authenticate (a := Nat.ofBits w.1) (v := c.masks b.mask (deck w))
        (z := b.z) (y := c.inputs x T b (deck w))
        (fun y hy => eq y ((memConcat _ _).mpr hy))⟩

theorem verified (h : Active c p x T w)
    (rosters : Enrolled c p p.last (late c p x T w).length)
    (pass : residual c p x T w) (r : Roster d) :
    let b := anchor c p x T w
    let de := pair c p.A p.B
    c.update r (.test b de) (c.read x T w r (.test b de)) (some blank) =
      .released b de none := by
  intro b de
  have projected : projects c p.last (localLast c p.P w p.Z p.C p.A p.B) (late c p x T w) :=
    fun k hk i hi => (projections c p h.recorded (rosters.prior k hk i hi)).2
  rw [Spec.update,Spec.tick,ite_eq_left]
  exact testPassed c projected (actualSizes c p h).2 rosters.gap pass


/-- An honest king receives all residue coordinates, including any
false ones chosen by corrupted senders. Reconstruct on the full set,
then reduce the result to a centered field representative. -/
def gathered (sent : Frozen n) (arbitrary : Packet) (cols : Columns) (j : ℕ) : Packet :=
  fun i => if i ∈ sent.honest then readAt (cols i) j else arbitrary i

def reduce (msg : Packet) :=
  Masks.centered c.pub.p (Checks.decode c.pub.q (range d.n) msg)

theorem KingView {sent : Frozen d.n} {cols : Columns} {zs : List ℤ}
    (matchRow : ∀ i ∈ sent.honest, image (c.pub.q i) (cols i) = image (c.pub.q i) zs)
    (arbitrary : Packet) (j : ℕ) :
    let actual := gathered sent arbitrary cols j
    let known := gathered sent arbitrary (fun _ => zs) j
    HybridCalls.project c.pub.q (range d.n) actual =
        HybridCalls.project c.pub.q (range d.n) known ∧
      reduce c actual = reduce c known := by
  intro actual known
  have same : Agree c.pub.q (range d.n) actual known := by
    intro i _
    by_cases hi : i ∈ sent.honest
    · simp only [actual,known,gathered,ite_eq_left hi]
      exact readImage (matchRow i hi) j
    · simp only [actual,known,gathered,ite_eq_right hi]
  exact ⟨HybridCalls.projectEq same,
    congrArg (Masks.centered c.pub.p) (HybridCalls.decodeEq c.pub.valid same)⟩

/-- The king's public check uses a later enrollment roster. Equality of
the reply coordinates suffices even when the call is still pending or
the king has become corrupt since it sent the reply. -/
theorem kingLeak (m : Reply d.n) {msg : Packet} (same : Agree c.pub.q m.f.honest m.msg msg) :
    hear c m = bounds m.f c.pub.q m.king.val c.pub.p msg :=
  HybridCalls.boundsFixed (c.pub.valid.mono m.f.subset) same _ _

theorem auxiliaryProjection (w : Coins γ d s) {i : ℕ} (present : i ∈ p.P.prep.honest) :
    image (c.pub.q i) (Signals.aux (localMask c p.P w i) c.code) =
    image (c.pub.q i)
      (c.trace x T (deck w) w.1 (.aux (deal c p.P))).aux :=
  auxEqual (os := c.code) (fun o _ => maskSame c p.P present w o.key)

theorem productProjection (past : p.P.inputs.corrupt ⊆ roster p.frozen)
    {i : ℕ} (prep : i ∈ p.P.prep.honest) (input : i ∈ p.P.inputs.honest)
    (j : ℕ) (prior : ∀ o ∈ c.code.take j, i ∈ (p.Z o.key).f.honest) :
    let v := c.read x T w p.frozen (.aux (deal c p.P))
    let b := atGate c (initial c p.P p.frozen v p.C) p.Z j
    image (c.pub.q i) ((main (localRow p.Z i) (localMask c p.P w i)
      (localInput c p.P x T w i) c.code).take (available c.code j)) =
      image (c.pub.q i) (c.trace x T (deck w) w.1 (.gates b j)).products := by
  intro v b
  have wire := inputSame c (x := x) (T := T) (w := w) (clock := .aux (deal c p.P))
    p.P past p.C p.Z input
  have same : ∀ o ∈ c.code.take j,
      (localRow p.Z i o.key : ZMod (c.pub.q i)) =
      (row c p.Z (c.code.take j) o.key : ZMod (c.pub.q i)) := by
    intro o ho
    rw [rowAt c ho]
    exact sameReply c (prior o ho)
  exact mainEqual wire (fun o _ => maskSame c p.P prep w o.key) j same

/-- The two raw lists sent to the king are visible before any bound
or zero decision on its verification replies. -/
def openings {J : Type} (os : Code J) (ys : List (ℤ × ℤ)) :=
  concatenate (differences (fun _ => (0,0)) os ys)

theorem openingProjection (past : p.P.inputs.corrupt ⊆ roster p.frozen)
    {i : ℕ} (prep : i ∈ p.P.prep.honest) (input : i ∈ p.P.inputs.honest)
    (prior : ∀ o ∈ c.code, i ∈ (p.Z o.key).f.honest) :
    image (c.pub.q i) (openings c.code (pending (Nat.ofBits w.1)
      (localRow p.Z i) (localMask c p.P w i) (localInput c p.P x T w i) c.code)) =
    image (c.pub.q i) (openings c.code
      (c.trace x T (deck w) w.1 (.coin (anchor c p x T w))).pre) := by
  have wire := inputSame c (x := x) (T := T) (w := w) (clock := .aux (deal c p.P))
    p.P past p.C p.Z input
  have terms : ∀ o ∈ c.code, Equations (c.pub.q i) o
      (localRow p.Z i) (fun _ => 0) (fun _ => (0,0)) (localMask c p.P w i)
      (row c p.Z c.code) (fun _ => 0) (fun _ => (0,0)) (c.masks (deal c p.P) (deck w)) := by
    intro o ho
    refine ⟨maskSame c p.P prep w o.key,?_,rfl,rfl,rfl⟩
    rw [rowAt c ho]
    exact sameReply c (prior o ho)
  rw [openings,openings,mapConcat,mapConcat]
  exact congrArg concatenate (checksEqual wire terms (Nat.ofBits w.1)).1


/-- Terminal positions alone are privately transmitted. -/
def published {J : Type} : Code J → List ℤ → List ℤ
| o::os,z::zs => if o.publish then z :: published os zs else published os zs
| _,_ => []

def releasedColumns (w : Coins γ d s) : Columns :=
  fun i => published c.code (Signals.actual (localRow p.Z i) (localMask c p.P w i) c.code)

def payload (w : Coins γ d s) :=
  published c.code (Signals.actual (row c p.Z c.code) (c.masks (deal c p.P) (deck w)) c.code)

theorem atRelease (w : Coins γ d s) (x : Circuit.Wires) (b : Option Bool) :
    published c.code (c.trace x univ (deck w) w.1 (.released
      (anchor c p x univ w) (pair c p.A p.B) b)).released = payload c p w := by
  simp only [Spec.trace,Spec.released,ite_true]
  rfl

theorem terminalProjection (w : Coins γ d s) {i : ℕ} (prep : i ∈ p.P.prep.honest)
    (prior : ∀ o ∈ c.code, i ∈ (p.Z o.key).f.honest) :
    image (c.pub.q i) (releasedColumns c p w i) = image (c.pub.q i) (payload c p w) := by
  suffices ∀ os : Code (K γ d t), (∀ o ∈ os, o ∈ c.code) →
      image (c.pub.q i) (published os (Signals.actual (localRow p.Z i)
        (localMask c p.P w i) os)) =
      image (c.pub.q i) (published os (Signals.actual (row c p.Z c.code)
        (c.masks (deal c p.P) (deck w)) os)) from this _ (fun _ h => h)
  intro os
  induction os with
  | nil => exact fun _ => rfl
  | cons o os ih =>
    intro sub
    have ho := sub o List.mem_cons_self
    have tail := ih (fun j m => sub j (List.mem_cons_of_mem _ m))
    have eq : (output (localRow p.Z i o.key) (localMask c p.P w i o.key) : ZMod (c.pub.q i)) =
        (output (row c p.Z c.code o.key) (c.masks (deal c p.P) (deck w) o.key) :
          ZMod (c.pub.q i)) := by
      rw [rowAt c ho,localRow,output,output,Int.cast_sub,Int.cast_sub,sameReply c (prior o ho)]
      exact congrArg (_ - ·) (maskSame c p.P prep w o.key 0)
    simp only [Signals.actual,List.map_cons,published]
    split
    · exact congrArg₂ List.cons eq tail
    · exact tail

theorem terminalSize (h : Active c p x T w) :
    ∀ z ∈ payload c p w, |z| ≤ (d.R:ℤ)*level d^18 := by
  have valid : Valid c (anchor c p x T w) :=
    validated c p.P h.before h.prep h.input h.aux h.main
  have outputSize (k : K γ d t) :
      |output (row c p.Z c.code k) (c.masks (deal c p.P) (deck w) k)| ≤
        (d.R:ℤ)*level d^18 :=
    (Parameters.wire c.params.r c.params.l
      (replySlack (arithmetic c).1 (arithmetic c).2 (valid.z k)).2
      (boundedMasks c valid.mask w k).u).trans (c.params.increase (by decide))
  suffices ∀ os : Code (K γ d t), ∀ z ∈ published os
      (Signals.actual (row c p.Z c.code) (c.masks (deal c p.P) (deck w)) os),
      |z| ≤ (d.R:ℤ)*level d^18 from this _
  intro os
  induction os with
  | nil => simp [published]
  | cons o os ih =>
    simp only [Signals.actual,List.map_cons,published]
    split
    · rw [List.forall_mem_cons]
      exact ⟨outputSize o.key,ih⟩
    · exact ih

abbrev Count (d : Sizes Empty) (t : ℕ) := d.n ⌈/⌉ (d.n-t)

/-- The sender sets at private release and at vote distribution can
differ. The remaining fields are private choices of corrupted senders,
including malformed or missing messages. -/
structure Delivery (d : Sizes Empty) (t : ℕ) where
  sent : Frozen d.n
  voting : Frozen d.n
  enrolled : Fin (Count d t) → Frozen d.n
  localVeto : Fin (Count d t) → Bool
  formed : ℕ → Bool
  incoming : ℕ → ℕ → Packet
  malicious : ℕ → Packet
  prior : voting.honest ⊆ sent.honest
  nested : ∀ k, (enrolled k).honest ⊆ voting.honest

variable (D : Delivery d t)

def atRecipient (cols : Columns) (len r : ℕ) (j : Fin len) : Packet :=
  gathered D.sent (D.incoming r j.val) cols j.val

def bit (cols : Columns) (len r : ℕ) : ℤ :=
  HybridCalls.recipientVote c.pub.q d.n ((d.R:ℤ)*level d^18) (D.formed r)
    (atRecipient D cols len r)

def voteRow (cols : Columns) (len i : ℕ) : Packet :=
  if i < d.n then
    if i ∈ D.voting.honest then fun _ => bit c D cols len i else D.malicious i
  else fun _ => 0

def votes (cols : Columns) (len : ℕ) (k : Fin (Count d t)) : HybridCalls.Batch (d.n-t) :=
  fun j => voteRow c D cols len (k.val*(d.n-t)+j.val)

def decision (cols : Columns) (len : ℕ) :=
  HybridCalls.release D.enrolled c.pub.q c.pub.p (votes c D cols len) D.localVeto

theorem voteProjection {cols : Columns} {zs : List ℤ}
    (matchRow : ∀ i ∈ D.sent.honest, image (c.pub.q i) (cols i) = image (c.pub.q i) zs)
    (len : ℕ) :
    votes c D cols len = votes c D (fun _ => zs) len := by
  have same (a : ℕ) (j : Fin len) :
      Checks.decode c.pub.q (range d.n) (atRecipient D cols len a j) =
        Checks.decode c.pub.q (range d.n) (atRecipient D (fun _ => zs) len a j) := by
    apply HybridCalls.decodeEq c.pub.valid
    intro i _
    by_cases hi : i ∈ D.sent.honest
    · simp only [atRecipient,gathered,ite_eq_left hi]
      exact readImage (matchRow i hi) j.val
    · simp only [atRecipient,gathered,ite_eq_right hi]
  have eq : bit c D cols len = bit c D (fun _ => zs) len := by
    funext a
    simp only [bit,HybridCalls.recipientVote,same a]
    split_ifs <;> rfl
  funext k j
  simp only [votes,voteRow,eq]

theorem votesLeaked {i : Fin (Count d t)} (w : Coins γ d s)
    (sender : ∀ a ∈ D.sent.honest, Present c p a) :
    zero (D.enrolled i) c.pub.q c.pub.p
        (votes c D (releasedColumns c p w) (payload c p w).length i) =
      zero (D.enrolled i) c.pub.q c.pub.p
        (votes c D (fun _ => payload c p w) (payload c p w).length i) := by
  rw [voteProjection c D (zs := payload c p w) (fun a ha =>
    terminalProjection c p w (sender a ha).prep (sender a ha).ordinary)]

def slot (r : ℕ) : Fin (Count d t) × Fin (d.n-t) :=
  let j := r % d.n
  have hh : 0 < d.n-t := by have := c.majority; omega
  have hj : j < d.n := Nat.mod_lt _ c.params.positive
  have small : j / (d.n-t) < Count d t := by
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    rw [mul_comm]
    exact hj.trans_le (paddedBounds hh d.n).1
  (⟨_,small⟩,⟨_,Nat.mod_lt j hh⟩)

theorem slotIndex {i : ℕ} (hi : i < d.n) :
    (slot c i).1.val * (d.n-t) + (slot c i).2.val = i := by
  simp only [slot,Nat.mod_eq_of_lt hi]
  rw [mul_comm]
  exact Nat.div_add_mod _ _

theorem sentVote (cols : Columns) (len i : ℕ) (hi : i ∈ (D.enrolled (slot c i).1).honest) :
    Agree c.pub.q (D.enrolled (slot c i).1).honest
      (votes c D cols len (slot c i).1 (slot c i).2) (fun _ => bit c D cols len i) := by
  have sub := D.nested _ hi
  have lt := mem_range.mp (D.voting.subset sub)
  intro j _
  rw [votes,slotIndex c lt,voteRow,ite_eq_left lt,ite_eq_left sub]

theorem unanimous {cols : Columns} {zs : List ℤ} {later : Frozen d.n}
    (matchRow : ∀ i ∈ D.sent.honest, image (c.pub.q i) (cols i) = image (c.pub.q i) zs)
    (size : ∀ z ∈ zs, |z| ≤ (d.R:ℤ)*level d^18)
    (last : ∀ k, later.honest ⊆ (D.enrolled k).honest)
    (gap : Gap c later) (enough : ∀ k, Gap c (D.enrolled k))
    (ok : decision c D cols zs.length = true) :
    ∀ i ∈ later.honest, D.formed i = true ∧ ∀ j : Fin zs.length,
      Checks.decode c.pub.q (range d.n) (atRecipient D cols zs.length i j) = zs.get j := by
  have : Fact c.pub.p.Prime := ⟨c.prime⟩
  have upper : 2*((d.R:ℤ)*level d^18) < (Checks.modulus c.pub.q later.honest : ℤ) :=
    lt_of_le_of_lt ((c.params.double 18).trans (c.params.increase (by decide))) gap
  have large (k) : 2 < (Checks.modulus c.pub.q (D.enrolled k).honest : ℤ) := by
    have h₁ := c.params.r
    have h₂ := (arithmetic c).1
    have m : (1:ℤ) ≤ (d.R:ℤ)*level d^0 := by simpa using h₁
    have h := slack c (enough k) (by decide : 0+1 < 128)
    omega
  apply HybridCalls.commonOutput c.pub.valid last upper large (atRecipient D cols zs.length)
    D.formed zs.get (fun j => size _ (List.get_mem _ _)) _ (slot c)
    (sentVote c D cols zs.length) ok
  intro a _ j i hi
  have held := D.prior (D.nested _ (last (slot c i).1 hi))
  rw [atRecipient,gathered,ite_eq_left held,readImage (matchRow i held)]
  simp [readAt,j.isLt]


def publish (values : List ℤ) : Submission γ d t :=
  {blank with deliver := decision c D (fun _ => values) values.length}

/-- The driver can compute the final choice from the same released
statistics used to send each still-honest private packet. -/
theorem deliveryStep (sender : ∀ i ∈ D.sent.honest, Present c p i)
    (x : Circuit.Wires) (w : Coins γ d s) (r : Roster d) :
    let b := anchor c p x univ w
    let de := pair c p.A p.B
    let stage := Clock.released b de none
    let v := c.read x univ w r stage
    c.update r stage v (some (publish c D (published c.code v.2.released))) =
      .released b de (some (decision c D (releasedColumns c p w) (payload c p w).length)) := by
  intro b de stage v
  have value : published c.code v.2.released = payload c p w := atRelease c p w x none
  rw [value]
  have proj : ∀ i ∈ D.sent.honest, image (c.pub.q i) (releasedColumns c p w i) =
      image (c.pub.q i) (payload c p w) := fun i hi =>
    terminalProjection c p w (sender i hi).prep (sender i hi).ordinary
  unfold decision
  rw [voteProjection c D proj]
  rfl

theorem commonDelivery {later : Frozen d.n}
    (sender : ∀ i ∈ D.sent.honest, Present c p i)
    (last : ∀ k, later.honest ⊆ (D.enrolled k).honest)
    (gap : Gap c later) (enough : ∀ k, Gap c (D.enrolled k))
    (h : Active c p x T w)
    (ok : decision c D (releasedColumns c p w) (payload c p w).length = true) :
    ∀ i ∈ later.honest, D.formed i = true ∧ ∀ j : Fin (payload c p w).length,
      Checks.decode c.pub.q (range d.n)
        (atRecipient D (releasedColumns c p w) (payload c p w).length i j) =
        (payload c p w).get j :=
  unanimous c D (fun i hi => terminalProjection c p w (sender i hi).prep
    (sender i hi).ordinary) (terminalSize c p h) last gap enough ok

section Interactive
variable [DecidableEq γ]

/-- Read the current view before computing the submission. The first
activation is a pure query, as required for any decision made from that
view. No tape or private state is an argument of the request function. -/
theorem submit {r : Roster d} {a b : Clock γ d t}
    (extract : View γ d s → Submission γ d t)
    (next : c.update r a (c.read x T w r a) (some (extract (c.read x T w r a))) = b) :
    (c.kernel x).Path T w r a r b := by
  subst b
  exact .send _ _ none (.send _ _ (some (extract (c.read x T w r a))) (.same _ _))

theorem more {a b : Roster d} (sub : a ⊆ b) (small : b.card ≤ t)
    (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) (h : Clock γ d t) :
    (c.kernel x).Path T w a h b h := by
  have grow (z : Roster d) (cap : (a ∪ z).card ≤ t) :
      (c.kernel x).Path T w a h (a ∪ z) h := by
    induction z using Finset.induction_on with
    | empty => rw [union_empty]; exact .same _ _
    | @insert j z _ ih =>
      rw [union_insert] at cap ⊢
      by_cases used : j ∈ a ∪ z
      · rw [insert_eq_of_mem used] at cap ⊢
        exact ih cap
      rw [card_insert_of_notMem used] at cap
      exact (ih (by omega)).join (.expose _ _ j used (by omega) (.same _ _))
  simpa only [union_eq_right.mpr sub] using grow b (by rwa [union_eq_right.mpr sub])

def base (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) :=
  initial c p.P p.frozen (c.read x T w p.frozen (.aux (deal c p.P))) p.C

def evaluation (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) (j : ℕ) :=
  Clock.gates (atGate c (base c p x T w) p.Z j) j

/-- A monotone schedule of disclosures can be interleaved with the
entire sequence of gate commitments, including before the first gate
and immediately after the last. -/
theorem evaluationPath (h : Active c p x T w) (time : ℕ → Roster d) (mono : Monotone time)
    (cap : ∀ i, (time i).card ≤ t) (start : p.frozen ⊆ time 0) (i : ℕ) (hi : i ≤ c.code.length) :
    (c.kernel x).Path T w p.frozen (.gates (base c p x T w) 0)
      (time i) (evaluation c p x T w i) := by
  induction i with
  | zero =>
    rw [evaluation,base,first]
    exact more c start (cap 0) _ _ _ _
  | succ i ih =>
    have reach := ih (by omega)
    refine reach.join ((submit c (fun _ => advance c p.Z i) ?_).join
      (more c (mono (Nat.le_succ i)) (cap _) x T w (evaluation c p x T w (i+1))))
    exact step c (base c p x T w) p.Z _ hi (fun o ho => h.main o (List.mem_of_mem_take ho))

theorem acceptedPath (h : Active c p x T w) (time : ℕ → Roster d) (mono : Monotone time)
    (cap : ∀ i, (time i).card ≤ t) (start : p.frozen ⊆ time 0)
    (startRoster : Roster d) (firstCall : p.P.prep.corrupt ⊆ roster startRoster)
    (lockLater : startRoster ⊆ p.frozen)
    (preRoster : Enrolled c p p.pre (early c p x T w).length)
    (lastRoster : Enrolled c p p.last (late c p x T w).length)
    (prePass : preliminary c p x T w) (lastPass : residual c p x T w) :
    let g := c.code.length
    (c.kernel x).Path T w ∅ .setup (time (g+2))
      (.released (anchor c p x T w) (pair c p.A p.B) none) := by
  intro g
  have small := (card_le_card start).trans (cap 0)
  have prep : Spec.LegalMask startRoster (deal c p.P) := legalDeal c p.P firstCall h.prep
  have begins : (c.kernel x).Path T w startRoster .setup startRoster (.aux (deal c p.P)) := by
    apply submit c (fun _ => setup c p.P)
    rw [Spec.update,Spec.tick,ite_eq_left]
    · rfl
    · exact prep
  have fixed : (c.kernel x).Path T w p.frozen (.aux (deal c p.P)) p.frozen
      (.gates (base c p x T w) 0) :=
    submit c (fun v => lock c p.P v p.C) (deadline c p.P h.input h.aux)
  have gates := evaluationPath c p h time mono cap start g le_rfl
  have coin : (c.kernel x).Path T w (time g) (evaluation c p x T w g)
      (time g) (.coin (anchor c p x T w)) :=
    submit c (fun _ => blank) (challenge c (base c p x T w) p.Z _)
  have test : (c.kernel x).Path T w (time (g+1)) (.coin (anchor c p x T w)) (time (g+1))
      (.test (anchor c p x T w) (pair c p.A p.B)) :=
    submit c (fun _ => differenceSubmission c p) (checked c p h preRoster prePass _)
  refine (more c (empty_subset _) ((card_le_card lockLater).trans small) x T w _).join ?_
  refine begins.join ((more c lockLater small x T w _).join (fixed.join (gates.join (coin.join ?_))))
  refine (more c (mono (Nat.le_succ g)) (cap _) x T w _).join (test.join ?_)
  refine (more c (mono (Nat.le_succ (g+1))) (cap _) x T w _).join ?_
  exact submit c (fun _ => blank) (verified c p h lastRoster lastPass _)

end Interactive


open scoped Classical in
/-- A layer records one key per gate. Every key outside the layer
keeps its prior value. -/
def merge (old : Row (K γ d t)) (os : Code (K γ d t)) (M : Replies γ d t) :=
  fun k => if k ∈ os.map Instruction.key then readReply c (M k) else old k

theorem mergeSmall {old : Row (K γ d t)} {os : Code (K γ d t)} {M : Replies γ d t}
    (prior : c.Small old) (passed : approved c M os) : c.Small (merge c old os M) := by
  classical
  intro k
  rw [merge]
  split
  · rename_i e
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp e
    exact smallReply c (passed o ho)
  · exact prior k

theorem mergePrior (b : Batch γ d t) (M : Replies γ d t) {i j : ℕ} (le : i ≤ j) :
    c.PrefixOK b i (merge c b.z ((c.code.take j).drop i) M) := by
  classical
  have unique : ((c.code.take i).map Instruction.key ++
      ((c.code.take j).drop i).map Instruction.key).Nodup := by
    rw [← List.map_append]
    have seq : c.code.take i ++ (c.code.take j).drop i = c.code.take j := by
      simpa only [List.take_take,min_eq_left le] using List.take_append_drop i (c.code.take j)
    rw [seq,List.map_take]
    exact c.unique.sublist (List.take_sublist _ _)
  intro o ho
  rw [merge,ite_eq_right]
  exact unique.disjoint (List.mem_map.mpr ⟨o,ho,rfl⟩)

/-- Apply consecutive orders without a disclosure in between. Each
internal action reads the current clock before advancing it. -/
def install (x : Circuit.Wires) (T : Roster d) (w : Coins γ d s) (r : Roster d)
    (h : Clock γ d t) (orders : List (Submission γ d t)) :=
  orders.foldl (fun u q => c.update r u (c.read x T w r u) (some q)) h

theorem installSame (b : Batch γ d t) (z : Row (K γ d t)) {i m : ℕ}
    (small : c.Small z) (agree : c.PrefixOK b i z)
    (count : i+m ≤ c.code.length) :
    install c x T w r (.gates b i) (List.replicate m {blank with ordinary := z}) =
      .gates {b with z := z} (i+m) ∨ m = 0 := by
  induction m generalizing i b with
  | zero => exact Or.inr rfl
  | succ m ih =>
    left
    rw [install,List.replicate_succ,List.foldl_cons,Spec.update,Spec.tick,
      ite_eq_left (show i < c.code.length by omega),ite_eq_left]
    · rw [show i+(m+1) = i+1+m by omega]
      cases m with
      | zero => rfl
      | succ n =>
        exact (ih {b with z := z} (i := i+1) (fun _ _ => rfl) (by omega)).resolve_right
          (Nat.succ_ne_zero _)
    · exact ⟨small,agree⟩

theorem installLayer (b : Batch γ d t) (M : Replies γ d t) {i : ℕ}
    (hi : i < c.code.length) (small : c.Small b.z)
    (passed : approved c M ((c.code.take (available c.code i)).drop i)) :
    let j := available c.code i
    let z := merge c b.z ((c.code.take j).drop i) M
    install c x T w r (.gates b i) (List.replicate (j-i) {blank with ordinary := z}) =
      .gates {b with z := z} j := by
  intro j z
  have positive : i < j := lt_available c.code hi
  have total : i + (j-i) = j := by omega
  have room : i+(j-i) ≤ c.code.length := total.trans_le (available_le c.code i)
  have result := (installSame c (x := x) (T := T) (w := w) (r := r) b z
    (mergeSmall c small passed) (mergePrior c b M positive.le) room).resolve_right (by omega)
  rw [total] at result
  exact result

end CRTActive.Hybrid.Adapter
