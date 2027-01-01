import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Point.Reader
variable {F : Type} [Field F]

/-- The sampler chooses its pair uniformly from all pairs of slope
    and intercept with nonzero slope. -/
def out (p : F × F) (x : F) : F := p.1*x + p.2

def equalFibres (x z : F) :
    {p : F × F // p.1 ≠ 0 ∧ out p x = z} ≃ {a : F // a ≠ 0} where
  toFun p := ⟨p.val.1,p.property.1⟩
  invFun a := ⟨(a.val,z-a.val*x),a.property,by simp [out]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change z-p.val.1*x = p.val.2
      exact (congrArg (fun t => t-p.val.1*x) p.property.2.symm).trans (by unfold out; ring)
  right_inv a := by rfl

theorem diffFibre {x y u v : F} (hne : x ≠ y) (other : u ≠ v) :
    ∃! p : F × F, p.1 ≠ 0 ∧ out p x = u ∧ out p y = v := by
  let a := (u-v)/(x-y)
  have ha := div_ne_zero (sub_ne_zero.mpr other) (sub_ne_zero.mpr hne)
  have ax : a * (x-y) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  refine ⟨(a,u-a*x),⟨ha,by simp [out],?_⟩,?_⟩
  · change a*y + (u-a*x) = v
    calc
      _ = u-a*(x-y) := by ring
      _ = _ := by rw [ax]; ring
  · intro p h
    obtain ⟨_,h0,h1⟩ := h
    have aeq : p.1 = a := by
      apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
      rw [← h0, ← h1]
      unfold out
      ring
    apply Prod.ext aeq
    change p.2 = u-a*x
    rw [← aeq, ← h0]
    unfold out
    ring

theorem preserves {p : F × F} (p0 : p.1 ≠ 0) (x y : F) :
    out p x = out p y ↔ x = y := by
  simp [out,p0]
end Point.Reader
