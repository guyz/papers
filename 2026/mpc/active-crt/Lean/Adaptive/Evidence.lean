module
public import Adaptive.Online

/-!
# Honest holders' check data at a disclosure

A derivation of a magnitude bound uses only literals, field challenge
lengths, entries of completed range calls, and inequalities for local
arithmetic. No conclusion of an uncompleted check is available.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Protocol
open Checks Circuit Gates Branch Distribution Replay

variable {Ω γ δ Rest Q A : Type} {d : Sizes δ} {s D t : ℕ}

/-- An occurrence points to the actual entry tested in the fixed-set
call. Reusing the same entry in several later gates is allowed. -/
inductive Estimate (raw : Fin (D+10) → RawCall Ω s)
    (passed : Fin (D+10) → Ω → Prop) (w : Ω) : ℤ → ℤ → Prop
| literal {v M : ℤ} (h : |v| ≤ M) : Estimate raw passed w v M
| entry {i : Fin (D+10)} (c : RangeCall Ω s) (kind : raw i = .range c)
    (done : passed i w) (b : Block × Block) (included : b ∈ c.blocks (c.split w).1)
    (j : ℕ) (hj : j < s) :
    Estimate raw passed w (lifts c.q c.H b.1 j) c.B
| add {x y a b : ℤ} : Estimate raw passed w x a → Estimate raw passed w y b →
    Estimate raw passed w (x+y) (a+b)
| sub {x y a b : ℤ} : Estimate raw passed w x a → Estimate raw passed w y b →
    Estimate raw passed w (x-y) (a+b)
| relax {x a b : ℤ} : Estimate raw passed w x a → a ≤ b → Estimate raw passed w x b

variable {raw : Fin (D+10) → RawCall Ω s}
    {passed : Fin (D+10) → Ω → Prop} {w : Ω} {R L : ℤ}

theorem Estimate.sound {x a : ℤ} (h : Estimate raw passed w x a)
    (ok : ∀ i, passed i w → (raw i).correct w) : |x| ≤ a := by
  induction h with
  | literal h => exact h
  | @entry i c kind done b hin j hj =>
    have e := ok i done
    rw [kind] at e
    exact e b hin j hj
  | add _ _ ix iy => exact (abs_add_le _ _).trans (add_le_add ix iy)
  | sub _ _ ix iy => exact (abs_sub _ _).trans (add_le_add ix iy)
  | relax _ h ih => exact ih.trans h

theorem Estimate.wire {x u : ℤ} (hr : 1 ≤ R) (hl : 2 ≤ L)
    (hx : Estimate raw passed w x (L^4)) (hu : Estimate raw passed w u (R*L^15)) :
    Estimate raw passed w (x-u) (R*L^16) := by
  apply (hx.sub hu).relax
  have e : L^4 ≤ R * L^4 := le_mul_of_one_le_left (by positivity) hr
  exact (add_le_add_left e _).trans
    (CRTActive.Parameters.sumScale (by omega) hl (by decide) (by decide))

theorem Estimate.linear {x y : ℤ} (hr : 1 ≤ R) (hl : 2 ≤ L)
    (hx : Estimate raw passed w x (R*L^16)) (hy : Estimate raw passed w y (R*L^16)) :
    Estimate raw passed w (x+y) (R*L^18) ∧ Estimate raw passed w (x-y) (R*L^18) := by
  have h := CRTActive.Parameters.sumScale (R := R) (by omega) hl
    (show 16 < 18 by decide) (show 16 < 18 by decide)
  exact ⟨(hx.add hy).relax h, (hx.sub hy).relax h⟩

def Uses (raw : Fin (D+10) → RawCall Ω s) (passed : Fin (D+10) → Ω → Prop)
    (w : Ω) (R L : ℤ) (x : Wires) : List Cell → Prop
| [] => True
| c::cs =>
  let atMost := Estimate raw passed w
  let f := args c.op x
  let factors := atMost f.x (R*L^18) ∧ atMost f.y (R*L^18)
  let aux := atMost c.tape.a (R*L^24) ∧ atMost c.tape.b (R*L^24)
  (match c.op.stage with
  | .unused => True
  | .reduced => factors
  | .challenged α => factors ∧ aux ∧ |α| ≤ L
  | .checked α d e => factors ∧ aux ∧ |α| ≤ L ∧ atMost d (L^4) ∧ atMost e (L^4)) ∧
    Uses raw passed w R L (extend c x) cs

theorem Uses.sound {x : Wires} {cs : List Cell} (h : Uses raw passed w R L x cs)
    (ok : ∀ i, passed i w → (raw i).correct w) : Circuit.bounded R L x cs := by
  induction cs generalizing x with
  | nil => trivial
  | cons c cs ih =>
    simp only [Uses] at h
    rw [Circuit.bounded]
    refine ⟨?_,ih h.2⟩
    have v := h.1
    cases he : c.op.stage <;> simp only [he, Stage.controlled] at v ⊢
    · exact ⟨v.1.sound ok,v.2.sound ok⟩
    · exact ⟨⟨v.1.1.sound ok,v.1.2.sound ok⟩,⟨v.2.1.1.sound ok,v.2.1.2.sound ok⟩,v.2.2⟩
    · exact ⟨⟨v.1.1.sound ok,v.1.2.sound ok⟩,⟨v.2.1.1.sound ok,v.2.1.2.sound ok⟩,
        v.2.2.1,v.2.2.2.1.sound ok,v.2.2.2.2.sound ok⟩

namespace Cut
variable (f : Cut γ d) (w : Space γ Rest d)

abbrev inputs := wires f.sched f.before (deck w)
abbrev cells := load f.sched.layout (table f.cfg (deck w))

/-- Stable geometry, raw preliminary openings and the indices of
completed range checks used by this prefix. -/
structure LayoutOK (raw : Fin (D+10) → RawCall (Space γ Rest d) s)
    (passed : Fin (D+10) → Space γ Rest d → Prop) : Prop where
  geom : Geometry f.cfg
  cop : IsCoprime f.cfg.p f.nextD
  nested : f.cfg.D ∣ f.nextD
  fixed : ∀ i, f.cfg.fixed i → f.after i = f.before i
  old : Gates.Scale f.cfg.p f.cfg.D d.R (↑(2^d.B : ℕ))
  new : Gates.Scale f.cfg.p f.nextD d.R (↑(2^d.B : ℕ))
  norm : Masks.rowNorm f.cfg.m f.cfg.S ≤ (↑(2^d.B : ℕ) : ℤ)^2
  aBound : ∀ i, 2*|f.before i| < f.cfg.p
  bBound : ∀ i, 2*|f.after i| < f.cfg.p
  rows : ∀ j k, k < f.cfg.S.card → ∀ u, f.cfg.rows j k = some u →
    (u.len : ℤ) ≤ (↑(2^d.B : ℕ)) ∧ ∀ i < u.len, (f.sched.tests j k i).level ≤ d.level j
  uses : Uses raw passed w d.R (↑(2^d.B : ℕ)) (f.inputs w) (f.cells w)
  zero : ∃ (q : ℕ → ℕ) (H : Finset ℕ) (h p : ℕ), p.Prime ∧ f.cfg.p = p ∧
    Checks.Parameters q H d.n h p s d.R (↑(2^d.B : ℕ)) ∧
    Checks.Preliminary q H d.n h p s d.R (↑(2^d.B : ℕ)) (f.inputs w) (f.cells w)

theorem ready {raw : Fin (D+10) → RawCall (Space γ Rest d) s}
    {passed : Fin (D+10) → Space γ Rest d → Prop}
    (h : f.LayoutOK w raw passed) (ok : ∀ i, passed i w → (raw i).correct w) :
    f.OK w := by
  refine ⟨⟨h.geom,h.cop,h.nested,h.fixed,?_⟩,
    ⟨h.old,h.new,h.norm,h.aBound,h.bBound,h.rows,h.uses.sound ok⟩⟩
  obtain ⟨q,H,k,p,prime,e,v,pre⟩ := h.zero
  let _ : Fact p.Prime := ⟨prime⟩
  rw [e]
  exact circuitAuthenticated v _ _ pre

end Cut
end CRTActive.Protocol
