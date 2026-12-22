module

public import Adaptive.Ranges

/-!
# Frozen invocations in the three-functionality hybrid

The roster is fixed once at the start of a call. Only the prescribed
projections are sent to the adversary. The check and any subsequent
veto use that same snapshot, including if a corruption occurs between
leakage and the reply. Messages are integer representatives of residues.
-/

@[expose] public section
noncomputable section
namespace CRTActive.HybridCalls

open Finset Checks

variable {n h p : ℕ} {q : ℕ → ℕ} {M x y : ℤ}

/-- The roster at enrollment of one call. -/
structure Frozen (n : ℕ) where
  honest : Finset ℕ
  subset : honest ⊆ range n

def Frozen.corrupt (f : Frozen n) : Finset ℕ := range n \ f.honest

theorem Frozen.grows {f later : Frozen n} (sub : later.honest ⊆ f.honest) :
    f.corrupt ⊆ later.corrupt := by
  intro i hi
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hin,fun hmem => hout (sub hmem)⟩

/-- Leakage is sent even if the check fails. An eligible call then
asks whether the adversary vetoes continuation. -/
structure Offer (V : Type) where
  leak : V
  eligible : Bool

namespace Offer
variable {V : Type}

def answer (a : Offer V) (veto : Bool) : Bool := a.eligible && !veto

/-- A missing reply slot denotes mandatory abort before the veto phase.
The response function may use the entire leaked value and outside data. -/
def transcript (a : Offer V) (reply : V → Bool) : V × Option Bool × Bool :=
  if a.eligible then (a.leak, some (reply a.leak), !(reply a.leak))
  else (a.leak, none, false)

theorem leakAlways (a : Offer V) (reply : V → Bool) : (a.transcript reply).1 = a.leak := by
  cases e : a.eligible <;> simp [transcript,e]

theorem replyRule (a : Offer V) (reply : V → Bool) :
    (a.transcript reply).2.2 = a.answer (reply a.leak) := by
  cases e : a.eligible <;> simp [transcript, answer, e]

theorem veto (a : Offer V) : a.answer true = false := by simp [answer]

end Offer

abbrev Packet := ℕ → ℤ
abbrev Batch (h : ℕ) := Fin h → Packet
abbrev Projection (q : ℕ → ℕ) := (i : ℕ) → Option (ZMod (q i))

def project (q : ℕ → ℕ) (A : Finset ℕ) (msg : Packet) : Projection q :=
  fun i => if i ∈ A then some (msg i : ZMod (q i)) else none

def coordinates (q : ℕ → ℕ) (A : Finset ℕ) (x : ℤ) : Projection q :=
  project q A (fun _ => x)

def Agree (q : ℕ → ℕ) (A : Finset ℕ) (a b : Packet) : Prop :=
  ∀ i ∈ A, (a i : ZMod (q i)) = (b i : ZMod (q i))

theorem projectEq {A : Finset ℕ} {a b : Packet} (same : Agree q A a b) :
    project q A a = project q A b := by
  funext i
  by_cases hi : i ∈ A
  · simp [project, hi, same i hi]
  · simp [project, hi]

/-- The decoder is a total function of the submitted residues.
This also covers inconsistent and arbitrarily large sharings. -/
theorem decodeEq {A : Finset ℕ} {a b : Packet} (valid : Valid q A) (same : Agree q A a b) :
    decode q A a = decode q A b := by
  have agree (i : ℕ) (hi : i ∈ A) :
      (decode q A a : ZMod (q i)) = (decode q A b : ZMod (q i)) :=
    (decodeAt valid a hi).trans ((same i hi).trans (decodeAt valid b hi).symm)
  have eq : (decode q A a : ZMod (modulus q A)) = (decode q A b : ZMod (modulus q A)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr (liftDvd valid agree))
  simp only [decode, ZMod.coe_valMinAbs] at eq
  exact congrArg ZMod.valMinAbs eq

structure BoundLeak (q : ℕ → ℕ) where
  submitted : Option (Projection q)
  rebuilt : Projection q

/-- A singleton bounds call with both bounds equal to M. The corrupt
owner first learns the actual submitted shares. Every call discloses
the corrupted coordinates rebuilt from the honest lift. -/
def bounds (f : Frozen n) (q : ℕ → ℕ) (owner : ℕ) (M : ℤ) (msg : Packet) :
    Offer (BoundLeak q) :=
  let z := decode q f.honest msg
  let sent := if owner ∈ f.corrupt then some (project q f.honest msg) else none
  ⟨⟨sent,coordinates q f.corrupt z⟩,decide (|z| ≤ 4*M)⟩

variable {f later : Frozen n} {owner : ℕ} {a b : Packet}

theorem ownerLeak (corrupt : owner ∈ f.corrupt) (q : ℕ → ℕ) (M : ℤ) (a : Packet) :
    (bounds f q owner M a).leak.submitted = some (project q f.honest a) := by
  simp [bounds, corrupt]

theorem ownerHidden (honest : owner ∈ f.honest) (q : ℕ → ℕ) (M : ℤ) (a : Packet) :
    (bounds f q owner M a).leak.submitted = none := by
  simp [bounds, Frozen.corrupt, honest]

theorem rebuiltLeak (f : Frozen n) (q : ℕ → ℕ) (owner : ℕ) (M : ℤ) (a : Packet)
    {i : ℕ} (hi : i ∈ f.corrupt) :
    (bounds f q owner M a).leak.rebuilt i = some (decode q f.honest a : ZMod (q i)) := by
  simp [bounds,coordinates,project,hi]

theorem boundsPass {veto : Bool} :
    (bounds f q owner M a).answer veto = true ↔ |decode q f.honest a| ≤ 4*M ∧ veto = false := by
  simp [Offer.answer,bounds]

theorem boundsAbort (oversize : 4*M < |decode q f.honest a|) (veto : Bool) :
    (bounds f q owner M a).answer veto = false := by
  simp [Offer.answer,bounds,not_le.mpr oversize]

/-- A corrupted dealer's deliveries, or any fixed king reply, suffice
even in a call which rejects before the adversary can veto. -/
theorem boundsFixed (valid : Valid q f.honest) (same : Agree q f.honest a b)
    (owner : ℕ) (M : ℤ) : bounds f q owner M a = bounds f q owner M b := by
  simp only [bounds,projectEq same,decodeEq valid same]

theorem boundsCorrupt (valid : Valid q f.honest) (corrupt : owner ∈ f.corrupt)
    (same : Agree q f.honest a b) (M : ℤ) (veto : BoundLeak q → Bool) :
    (bounds f q owner M a).leak.submitted = some (project q f.honest a) ∧
    (bounds f q owner M a).transcript veto = (bounds f q owner M b).transcript veto :=
  ⟨ownerLeak corrupt _ _ _,congrArg (fun x => x.transcript veto) (boundsFixed valid same _ _)⟩


/-- A bounded honest dealer's input to the bounds service is private.
Its projection at the frozen corrupted recipients is sufficient to
determine the entire offer. -/
theorem boundsOfHonest (valid : Valid q f.honest) (honest : owner ∈ f.honest)
    (gap : 2 * (4*M) < (modulus q f.honest : ℤ)) (small : |x| ≤ 4*M)
    (sent : Agree q f.honest a (fun _ => x)) :
    bounds f q owner M a = ⟨⟨none,coordinates q f.corrupt x⟩,true⟩ := by
  have hidden : owner ∉ f.corrupt := fun h => (mem_sdiff.mp h).2 honest
  have lift := decodeUnique valid a (by omega : 2 * |x| < (modulus q f.honest : ℤ)) sent
  simp [bounds,hidden,lift,small]

theorem boundsHonest (valid : Valid q f.honest) (honest : owner ∈ f.honest)
    (gap : 2 * (4*M) < (modulus q f.honest : ℤ)) (sx : |x| ≤ 4*M) (sy : |y| ≤ 4*M)
    (sent : Agree q f.honest a (fun _ => x)) (shifted : Agree q f.honest b (fun _ => y))
    (visible : ∀ i ∈ f.corrupt, (x : ZMod (q i)) = (y : ZMod (q i))) :
    bounds f q owner M a = bounds f q owner M b := by
  have eq : coordinates q f.corrupt x = coordinates q f.corrupt y := projectEq visible
  rw [boundsOfHonest valid honest gap sx sent, boundsOfHonest valid honest gap sy shifted, eq]

/-- The owner may already have been exposed by the later cut. A change
divisible by the product at that cut preserves the earlier call, including
a reply chosen adaptively as a function of its leakage. -/
theorem boundsAfterDisclosure (valid : Valid q f.honest) (honest : owner ∈ f.honest)
    (sub : later.honest ⊆ f.honest)
    (gap : 2 * (4*M) < (modulus q f.honest : ℤ)) (sx : |x| ≤ 4*M) (sy : |y| ≤ 4*M)
    (sent : Agree q f.honest a (fun _ => x)) (shifted : Agree q f.honest b (fun _ => y))
    (change : (modulus q later.corrupt : ℤ) ∣ y-x) (veto : BoundLeak q → Bool) :
    (bounds f q owner M a).transcript veto = (bounds f q owner M b).transcript veto := by
  apply congrArg (fun z : Offer (BoundLeak q) => z.transcript veto)
  apply boundsHonest valid honest gap sx sy sent shifted
  intro i hi
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  have hq := dvd_prod_of_mem q (Frozen.grows sub hi)
  have dvd : (q i : ℤ) ∣ (modulus q later.corrupt : ℤ) := by exact_mod_cast hq
  exact dvd.trans change

/-- At a later extraction the surviving coordinates still determine the
same bounded integer. No new verdict is requested from the service. -/
theorem boundsShrink (valid : Valid q f.honest) (sub : later.honest ⊆ f.honest)
    (gap : 2 * (4*M) < (modulus q later.honest : ℤ))
    {veto : Bool} (passed : (bounds f q owner M a).answer veto = true)
    (unchanged : Agree q later.honest a b) :
    decode q later.honest b = decode q f.honest a := by
  have small := (boundsPass.mp passed).1
  exact (decodeEq (valid.mono sub) unchanged).symm.trans (shrink valid sub a (by omega))

open scoped Classical in
/-- A zero call reconstructs each of its h coordinates independently.
Every reconstructed share is sent before the verdict. In particular
a dishonest veto dealer may provide an arbitrary vector of residues. -/
def zero (f : Frozen n) (q : ℕ → ℕ) (p : ℕ) (msgs : Batch h) :
    Offer (Fin h → Projection q) :=
  let row := fun j => decode q f.honest (msgs j)
  ⟨fun j => coordinates q (range n) (row j),decide (∀ j, (row j : ZMod p) = 0)⟩

variable {msgs other : Batch h}

theorem zeroLeak (f : Frozen n) (q : ℕ → ℕ) (p : ℕ) (msgs : Batch h)
    (reply : (Fin h → Projection q) → Bool) (j : Fin h) (i : ℕ) (hi : i < n) :
    ((zero f q p msgs).transcript reply).1 j i =
      some (decode q f.honest (msgs j) : ZMod (q i)) := by
  rw [Offer.leakAlways]
  simp [zero,coordinates,project,hi]

theorem zeroPass {veto : Bool} :
    (zero f q p msgs).answer veto = true ↔
      (∀ j, (decode q f.honest (msgs j) : ZMod p) = 0) ∧ veto = false := by
  classical
  simp [Offer.answer,zero]

theorem zeroFixed (valid : Valid q f.honest)
    (same : ∀ j, Agree q f.honest (msgs j) (other j)) (p : ℕ) :
    zero f q p msgs = zero f q p other := by
  have eq : (fun j => decode q f.honest (msgs j)) =
      (fun j => decode q f.honest (other j)) := funext fun j => decodeEq valid (same j)
  unfold zero
  rw [eq]

theorem zeroTranscript (valid : Valid q f.honest)
    (same : ∀ j, Agree q f.honest (msgs j) (other j)) (p : ℕ)
    (reply : (Fin h → Projection q) → Bool) :
    (zero f q p msgs).transcript reply = (zero f q p other).transcript reply := by
  rw [zeroFixed valid same p]

theorem zeroAbort {j : Fin h} (wrong : (decode q f.honest (msgs j) : ZMod p) ≠ 0)
    (veto : Bool) : (zero f q p msgs).answer veto = false := by
  cases e : (zero f q p msgs).answer veto
  · rfl
  · exact False.elim (wrong ((zeroPass.mp e).1 j))


/-- A bounded row with honest coordinates is the integer checked even
when the remaining rows contain arbitrary values. -/
theorem zeroCoordinate (valid : Valid q f.honest) {j : Fin h}
    (small : 2 * |x| < (modulus q f.honest : ℤ))
    (sent : Agree q f.honest (msgs j) (fun _ => x)) {veto : Bool}
    (pass : (zero f q p msgs).answer veto = true) : (x : ZMod p) = 0 := by
  have hz := (zeroPass.mp pass).1 j
  rwa [decodeUnique valid (msgs j) small sent] at hz

/-- All honestly submitted zero rows force eligibility. -/
theorem zeroComplete (valid : Valid q f.honest)
    (sent : ∀ j, Agree q f.honest (msgs j) (fun _ => 0)) (p : ℕ) :
    (zero f q p msgs).answer false = true := by
  refine zeroPass.mpr ⟨?_,rfl⟩
  intro j
  have pos : 0 < modulus q f.honest := Nat.pos_of_ne_zero valid.nezero.out
  have small : 2 * |(0 : ℤ)| < (modulus q f.honest : ℤ) := by simpa using pos
  rw [decodeUnique valid (msgs j) small (sent j),Int.cast_zero]

/-- A literal sharing of one in a single row suffices for common abort.
No constraint is needed on the other rows or the adversary's reply. -/
theorem oneVeto [Fact p.Prime] (valid : Valid q f.honest)
    (gap : 2 < (modulus q f.honest : ℤ)) {j : Fin h}
    (sent : Agree q f.honest (msgs j) (fun _ => 1)) (veto : Bool) :
    (zero f q p msgs).answer veto = false := by
  have small : 2 * |(1 : ℤ)| < (modulus q f.honest : ℤ) := by simpa using gap
  apply zeroAbort (j := j)
  rw [decodeUnique valid (msgs j) small sent,Int.cast_one]
  exact one_ne_zero

section Release
variable {m : ℕ} {enrolled : Fin m → Frozen n} {votes : Fin m → Batch h}
  {veto : Fin m → Bool}

/-- All veto rows are checked separately, in padded batches of h. -/
def release (enrolled : Fin m → Frozen n) (q : ℕ → ℕ) (p : ℕ)
    (votes : Fin m → Batch h) (veto : Fin m → Bool) : Bool :=
  decide (∀ k, (zero (enrolled k) q p (votes k)).answer (veto k) = true)

theorem vetoBatch [Fact p.Prime] {k : Fin m} {j : Fin h}
    (valid : Valid q (enrolled k).honest) (gap : 2 < (modulus q (enrolled k).honest : ℤ))
    (sent : Agree q (enrolled k).honest (votes k j) (fun _ => 1))
    (veto : Fin m → Bool) : release enrolled q p votes veto = false := by
  rw [release,decide_eq_false_iff_not]
  intro pass
  have stop := oneVeto (msgs := votes k) (p := p) valid gap sent (veto k)
  exact Bool.noConfusion ((pass k).symm.trans stop)

theorem releaseComplete (valid : ∀ k, Valid q (enrolled k).honest)
    (sent : ∀ k j, Agree q (enrolled k).honest (votes k j) (fun _ => 0)) (p : ℕ) :
    release enrolled q p votes (fun _ => false) = true :=
  decide_eq_true (fun k => zeroComplete (valid k) (sent k) p)

variable {α : Type} {U : ℤ}

open scoped Classical in
/-- Each honest recipient checks its entire private vector. The flag
also records syntax errors and any missing message. -/
def recipientVote (q : ℕ → ℕ) (n : ℕ) (U : ℤ) (wellFormed : Bool) (msg : α → Packet) : ℤ :=
  if wellFormed = true ∧ ∀ j, |decode q (range n) (msg j)| ≤ U then 0 else 1

/-- Every recipient still honest at completion submitted its veto row
beforehand. Corrupt recipients may have sent unrelated values to each
holder, and distinct honest recipients may have received different
private messages from the same corrupt sender. -/
theorem commonOutput [Fact p.Prime] (valid : Valid q (range n))
    (sub : ∀ k, later.honest ⊆ (enrolled k).honest)
    (gap : 2 * U < (modulus q later.honest : ℤ))
    (large : ∀ k, 2 < (modulus q (enrolled k).honest : ℤ))
    (msg : ℕ → α → Packet) (wellFormed : ℕ → Bool) (value : α → ℤ)
    (small : ∀ j, |value j| ≤ U)
    (honest : ∀ r ∈ later.honest, ∀ j,
      Agree q later.honest (msg r j) (fun _ => value j))
    (slot : ℕ → Fin m × Fin h)
    (castVote : ∀ r, r ∈ (enrolled (slot r).1).honest →
      Agree q (enrolled (slot r).1).honest (votes (slot r).1 (slot r).2)
        (fun _ => recipientVote q n U (wellFormed r) (msg r)))
    (success : release enrolled q p votes veto = true) :
    ∀ r ∈ later.honest, wellFormed r = true ∧ ∀ j, decode q (range n) (msg r j) = value j := by
  classical
  intro r hr
  have sent := castVote r (sub _ hr)
  have ok : wellFormed r = true ∧ ∀ j, |decode q (range n) (msg r j)| ≤ U := by
    by_contra bad
    have eq : recipientVote q n U (wellFormed r) (msg r) = 1 := by simp [recipientVote,bad]
    rw [eq] at sent
    have stop := vetoBatch (p := p) (valid.mono (enrolled (slot r).1).subset)
      (large _) sent veto
    exact Bool.noConfusion (success.symm.trans stop)
  exact ⟨ok.1,fun j => openedUnique valid later.subset _ gap (ok.2 j) (small j) (honest r hr j)⟩

end Release
end CRTActive.HybridCalls
