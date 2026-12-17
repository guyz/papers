module
public import Strong23.Graph
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The two-dimensional finite Fourier transform, its isometry identity and
the energy cost of the four permutations of the torus. -/
@[expose] public section
noncomputable section
namespace Strong23
namespace Expand
open Fintype ZMod
open scoped ComplexConjugate Real

abbrev Vec (L : ℕ) := ZMod L × ZMod L
variable {L : ℕ} [NeZero L]

theorem vecCard (L : ℕ) [NeZero L] : Fintype.card (Vec L) = L^2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

def wave (x k : Vec L) : ℂ := stdAddChar (x.1 * k.1 + x.2 * k.2)
def fourier (f : Vec L → ℂ) (k : Vec L) : ℂ := ∑ x, f x * wave x k

theorem charSum (a : ZMod L) :
    (∑ b, stdAddChar (a * b)) = if a = 0 then (L : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar L h)

theorem orthogonal (x y : Vec L) :
    (∑ k, wave x k * conj (wave y k)) = if x = y then (L : ℂ)^2 else 0 := by
  have e (k : Vec L) : wave x k * conj (wave y k) =
      stdAddChar ((x.1 - y.1) * k.1) * stdAddChar ((x.2 - y.2) * k.2) := by
    rw [wave, wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, charSum]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [sub_eq_zero, Prod.ext_iff, h₁, h₂, sq]

theorem parseval (f : Vec L → ℂ) :
    (∑ k, ‖fourier f k‖^2) = (L : ℝ)^2 * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [fourier, map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [Finset.sum_comm]
  have pair (y : Vec L) : (∑ k, f x * wave x k * (conj (f y) * conj (wave y k))) =
      f x * conj (f y) * (if x = y then (L : ℂ)^2 else 0) := by
    rw [← orthogonal, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun k => by ring
  simp only [pair, mul_ite, mul_zero, Fintype.sum_ite_eq]
  ring

def mark (s : Finset (Vec L)) (x : Vec L) : ℂ := if x ∈ s then 1 else 0
def flux (s : Finset (Vec L)) (p : Equiv.Perm (Vec L)) : ℕ :=
  ∑ x, Graph.passes s x (p x)

theorem mass (s : Finset (Vec L)) :
    (∑ k, ‖fourier (mark s) k‖^2) = (L : ℝ)^2 * s.card := by
  rw [parseval]
  simp [mark, apply_ite (fun x : ℂ => ‖x‖), ite_pow]

theorem mass_zero (s : Finset (Vec L)) : ‖fourier (mark s) 0‖^2 = (s.card : ℝ)^2 := by
  simp [fourier, mark, wave]

theorem move (s : Finset (Vec L)) (p : Equiv.Perm (Vec L)) (τ : Vec L → Vec L)
    (c : Vec L → ℂ) (h : ∀ x k, wave (p x) k = c k * wave x (τ k)) :
    (∑ k, ‖c k * fourier (mark s) (τ k) - fourier (mark s) k‖^2) =
      (L : ℝ)^2 * flux s p := by
  let d := fun x => mark s (p.symm x) - mark s x
  have e (k : Vec L) : fourier d k =
      c k * fourier (mark s) (τ k) - fourier (mark s) k := by
    simp only [fourier, d, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    symm
    refine Fintype.sum_equiv p _ _ fun x => ?_
    rw [p.symm_apply_apply, h]
    ring
  simp only [← e, parseval, flux, Nat.cast_sum]
  congr 1
  symm
  refine Fintype.sum_equiv p _ _ fun x => ?_
  unfold d
  rw [p.symm_apply_apply]
  by_cases h₁ : x ∈ s <;> by_cases h₂ : p x ∈ s <;>
    simp [mark, Graph.passes, h₁, h₂]

def shiftX : Equiv.Perm (Vec L) := Equiv.addRight (1, 0)

def shiftY : Equiv.Perm (Vec L) := Equiv.addRight (0, 1)

def shearX : Equiv.Perm (Vec L) where
  toFun x := (x.1 + 3 * x.2, x.2)
  invFun x := (x.1 - 3 * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

def shearY : Equiv.Perm (Vec L) where
  toFun x := (x.1, x.2 + 3 * x.1)
  invFun x := (x.1, x.2 - 3 * x.1)
  left_inv x := by simp
  right_inv x := by simp

def change (F : Vec L → ℂ) (p : Equiv.Perm (Vec L)) : ℝ := ∑ k, ‖F (p k) - F k‖^2
def phaseChange (F : Vec L → ℂ) (coord : Vec L → ZMod L) : ℝ :=
  ∑ k, ‖stdAddChar (coord k) * F k - F k‖^2

theorem change_inv (F : Vec L → ℂ) (p : Equiv.Perm (Vec L)) :
    change F p.symm = change F p := by
  refine Fintype.sum_equiv p.symm _ _ fun k => ?_
  rw [p.apply_symm_apply, norm_sub_rev]

theorem costShiftX (s : Finset (Vec L)) :
    phaseChange (fourier (mark s)) Prod.fst = (L : ℝ)^2 * flux s shiftX := by
  apply move s shiftX id (fun k => stdAddChar k.1)
  intro x k
  simp only [wave, shiftX, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, id_eq,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem costShiftY (s : Finset (Vec L)) :
    phaseChange (fourier (mark s)) Prod.snd = (L : ℝ)^2 * flux s shiftY := by
  apply move s shiftY id (fun k => stdAddChar k.2)
  intro x k
  simp only [wave, shiftY, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, id_eq,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem costShearX (s : Finset (Vec L)) :
    change (fourier (mark s)) shearY = (L : ℝ)^2 * flux s shearX := by
  have h (x k : Vec L) : wave (shearX x) k = 1 * wave x (shearY k) := by
    simp only [wave, one_mul, shearX, shearY, Equiv.coe_fn_mk]
    congr 1
    ring
  simpa only [one_mul, change] using move s shearX shearY (fun _ => 1) h

theorem costShearY (s : Finset (Vec L)) :
    change (fourier (mark s)) shearX = (L : ℝ)^2 * flux s shearY := by
  have h (x k : Vec L) : wave (shearY x) k = 1 * wave x (shearX k) := by
    simp only [wave, one_mul, shearX, shearY, Equiv.coe_fn_mk]
    congr 1
    ring
  simpa only [one_mul, change] using move s shearY shearX (fun _ => 1) h

/-- Every frequency outside the central interval has substantial phase change
under translation by one. -/
theorem phase_lower (a : ZMod L) (ha : (L : ℤ) < 10 * |a.valMinAbs|) :
    (2 : ℝ) / 5 ≤ ‖stdAddChar a - 1‖ := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hp := Real.pi_pos
  have bound : 2 * |(a.valMinAbs : ℝ)| ≤ L := by
    have hl := a.valMinAbs_mem_Ioc.1
    have hu := a.valMinAbs_mem_Ioc.2
    have b : 2 * |a.valMinAbs| ≤ (L : ℤ) := by rw [abs_eq_max_neg]; omega
    exact_mod_cast b
  have large : (L : ℝ) < 10 * |(a.valMinAbs : ℝ)| := by exact_mod_cast ha
  let x : ℝ := π * a.valMinAbs / L
  have xabs : |x| = π * |(a.valMinAbs : ℝ)| / L := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hL]
  have hx : |x| ≤ π / 2 := by
    rw [xabs]
    exact (div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 2)).2 (by nlinarith)
  have low : (2 : ℝ)/5 ≤ 2 * (2/π * |x|) := by
    rw [xabs]
    field_simp
    linarith
  have ex : stdAddChar a = Complex.exp (Complex.I * ((2*x : ℝ) : ℂ)) := by
    refine (congrArg stdAddChar a.coe_valMinAbs.symm).trans ?_
    rw [stdAddChar_coe]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [ex, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ x (two_ne_zero' ℝ),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact low.trans (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx) (by norm_num))

end Expand
end Strong23
