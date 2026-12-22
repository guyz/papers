module
public import Adaptive.Messages

/-!
# The fixed-input ideal functionality

Party numbers index the owners of input slots. A frozen deadline has
one immutable value per slot that belonged to a corrupted owner.
On a disclosure the simulator learns that owner's original entries.
No later disclosure changes the deadline or the granted clear result.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Ideal
open Finset Circuit Checks Masks

variable {n p : ℕ} {R L D : ℤ} {q : ℕ → ℕ} {K H : Finset ℕ}

structure Deadline (n : ℕ) where
  owner : ℕ → Fin n
  corrupt : Finset (Fin n)
  replaced : Wires

def known (owner : ℕ → Fin n) (T : Finset (Fin n)) (x : Wires) : Wires :=
  fun i => if owner i ∈ T then x i else 0

/-- Only the entries of the newly requested party are supplied. -/
def disclose (owner : ℕ → Fin n) (current : Wires) (j : Fin n)
    (answer : (i : ℕ) → owner i = j → ℤ) : Wires :=
  fun i => if h : owner i = j then answer i h else current i

theorem learn (owner : ℕ → Fin n) (T : Finset (Fin n)) (x : Wires) (j : Fin n) :
    disclose owner (known owner T x) j (fun i _ => x i) = known owner (insert j T) x := by
  funext i
  by_cases h : owner i = j <;> simp [known, disclose, h]

theorem revealAll (owner : ℕ → Fin n) (x : Wires) : known owner univ x = x := by
  funext i
  simp [known]

def effective (u : Deadline n) (x : Wires) : Wires := fun i =>
  if u.owner i ∈ u.corrupt then u.replaced i else x i

def grant (u : Deadline n) (x : Wires) (ops : List Op) : Wires := compute (effective u x) ops

theorem immutable (u : Deadline n) (x y : Wires) (i : ℕ) (hc : u.owner i ∈ u.corrupt) :
    effective u x i = effective u y i := by simp [effective,hc]

/-- Messages used for corrupted inputs were fixed at the deadline.
An uncorrupted input is distributed according to its own quotient.
Extra input slots can be padded by honest zero sharings. -/
def recorded (owner : ℕ → Fin n) (A : Finset (Fin n)) (q : ℕ → ℕ)
    (H : Finset ℕ) (msg : ℕ → ℕ → ℤ) : Deadline n :=
  ⟨owner,A,fun i => decode q H (msg i)⟩

theorem initial {A : Finset (Fin n)} {owner : ℕ → Fin n} {msg : ℕ → ℕ → ℤ}
    {x ξ : Wires} (valid : Valid q H) (sub : K ⊆ H) (v : Scale R L)
    (gap : R*L^128 < (modulus q K : ℤ)) (pl : (p : ℤ) ≤ L)
    (bound : ∀ i, owner i ∈ A → |decode q H (msg i)| ≤ R*L^15)
    (hx : ∀ i, |x i| ≤ p) (box : ∀ i, |ξ i| ≤ R*L^5)
    (sent : ∀ i, owner i ∉ A → ∀ k ∈ K,
      (msg i k : ZMod (q k)) = ((x i + p*ξ i : ℤ) : ZMod (q k))) :
    agrees p (fun i => decode q K (msg i)) (effective (recorded owner A q H msg) x) := by
  intro i
  by_cases h : owner i ∈ A
  · have e := deadlineBinding valid sub v gap (msg i) (bound i h)
    simp [effective,recorded,h,e]
  · have vk : Valid q K := by
      exact valid.mono sub
    have e := (honestInput vk v gap pl (hx i) (box i) (msg i) (sent i h)).2
    simpa [effective,recorded,h] using (ZMod.intCast_eq_intCast_iff _ _ p).mp e

/-- Program a terminal residue using the public result and the circuit
evaluation on the current partial assignment. -/
def patch (p : ℕ) (D : ℤ) (u : Deadline n) (original partialInput : Wires)
    (ops : List Op) (j : ℕ) :=
  signedLift p D (grant u original ops j - grant u partialInput ops j)

theorem finalPatch (hp : 0 < (p : ℤ)) (odd : (p : ℤ) % 2 = 1) (u : Deadline n)
    (x : Wires) (ops : List Op) (j : ℕ) :
    patch p D u x (known u.owner univ x) ops j = 0 := by
  rw [revealAll]
  exact terminalFinal hp odd (Int.ModEq.refl _)

theorem patchInvisible {q' : ℤ} (hd : q' ∣ D) (u : Deadline n)
    (x y : Wires) (ops : List Op) (j : ℕ) :
    q' ∣ patch p D u x y ops j := hd.trans (liftDvd _ _ _)

/-- A release after a valid sacrifice can deliver only the granted
output, even when some broadcasting parties send arbitrary values. -/
theorem delivery {x y z : Wires} {cs : List Cell} (u : Deadline n)
    (cop : IsCoprime (p : ℤ) D) (geom : Gates.Scale p D R L)
    (valid : Valid q (range n)) (sub : K ⊆ range n)
    (gap : R*L^128 < (modulus q K : ℤ)) (j : ℕ)
    (inputs : agrees p z (effective u y)) (good : correct p z cs)
    (small : |actual z cs j| ≤ R*L^16)
    (msg : ℕ → ℤ) (accept : |decode q (range n) msg| ≤ R*L^18)
    (honest : ∀ i ∈ K, (msg i : ZMod (q i)) = (actual z cs j : ZMod (q i)) +
      (patch p D u x y (cs.map Cell.op) j : ZMod (q i))) :
    (decode q (range n) msg : ZMod p) = (grant u x (cs.map Cell.op) j : ZMod p) := by
  have v := Circuit.evaluate cs inputs good j
  refine CRTActive.Parameters.releaseCorrect valid sub geom.hr geom.hl gap small
    (geom.lift _) msg accept honest _ ?_
  have eq : (actual z cs j : ZMod p) = (grant u y (cs.map Cell.op) j : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr v
  rw [eq,← Int.cast_sub]
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (liftMod cop _)

end CRTActive.Ideal
