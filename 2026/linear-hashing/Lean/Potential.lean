import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp

/-! Two finite inequalities for the binary argument. -/
namespace Potential
noncomputable section
open Finset Real
open scoped Classical
set_option maxHeartbeats 800000

/-- The average product over nonzero shifts is at most the square of
    the mean. This is the conditional squaring step on the quotient
    group, written without division. -/
theorem shifts {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℝ) :
    (Fintype.card G : ℝ) * (∑ v ∈ univ.erase (0 : G), ∑ x, f x * f (x+v)) ≤
    ((Fintype.card G : ℝ)-1) * (∑ x, f x)^2 := by
  have all : (∑ v, ∑ x, f x * f (x+v)) = (∑ x, f x)^2 := by
    rw [sum_comm,sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    exact congrArg (f x * ·) (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun v => rfl))
  have diag : (∑ x, f x)^2 ≤ (Fintype.card G : ℝ) * ∑ x, (f x)^2 := by
    have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
    have h := Real.pow_arith_mean_le_arith_mean_pow_of_even (univ : Finset G)
      (fun _ => (Fintype.card G : ℝ)⁻¹) f
      (fun _ _ => by positivity)
      (by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]) even_two
    rw [← mul_sum, ← mul_sum, mul_pow, inv_pow,
        inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card G : ℝ)^2)] at h
    rw [sq (Fintype.card G : ℝ), mul_assoc, mul_inv_cancel_left₀ (by positivity)] at h
    exact h
  rw [sum_erase_eq_sub (mem_univ _), all]
  simp only [add_zero,← sq]
  linarith

/-- For t at least one, a pointwise lower bound on the exponential
    allows Jensen at power t to compare a moment and a log potential. -/
theorem tilt (x t : ℝ) (hx : 0 ≤ x) (ht : 1 ≤ t) (p : ℕ) :
    ((x/t)^p)^t ≤ exp ((p:ℝ)*(x-t)) := by
  have h : 0 < t := by linarith
  have u : x/t ≤ exp (x/t-1) := by linarith [add_one_le_exp (x/t-1)]
  have v := pow_le_pow_left₀ (div_nonneg hx h.le) u p
  apply (rpow_le_rpow (by positivity) v h.le).trans
  rw [← exp_nat_mul, ← exp_mul]
  apply le_of_eq
  congr 1
  field_simp

/-- The p-th root is taken before the potential is averaged over maps. -/
theorem norm_to_log {I : Type} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) (t : ℝ) (ht : 1 ≤ t) (p : ℕ)
    (hm : ∑ i, w i * (f i)^p = t^p) :
    (p:ℝ)*t ≤ log (∑ i, w i * exp ((p:ℝ)*f i)) := by
  have h : 0 < t := by linarith
  have z : ∑ i, w i * (f i / t)^p = 1 := by
    simp_rw [div_pow, ← mul_div_assoc,div_eq_mul_inv]
    rw [← sum_mul, hm,mul_inv_cancel₀ (by positivity)]
  have a := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun i => (f i/t)^p)
    (fun i _ => hw i) hs (fun i _ => pow_nonneg (div_nonneg (hf i) h.le) _) ht
  rw [z,one_rpow] at a
  have k : exp ((p:ℝ)*t) ≤ ∑ i, w i * exp ((p:ℝ)*f i) := by
    calc
      _ = exp ((p:ℝ)*t) * 1 := by ring
      _ ≤ exp ((p:ℝ)*t) * ∑ i, w i * ((f i/t)^p)^t :=
        mul_le_mul_of_nonneg_left a (exp_pos _).le
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply (mul_le_mul_of_nonneg_left (tilt _ _ (hf i) ht p) (exp_pos _).le).trans
        rw [← exp_add]
        apply le_of_eq
        congr 1
        ring
  exact (le_log_iff_exp_le ((exp_pos _).trans_le k)).mpr k

/-- The rational comparisons for the binary example at order 128. -/
theorem finite_threshold :
    (8192:ℝ) ≤ (9/8:ℝ)^128 ∧
    (1/128:ℝ)*(512/503+1/64)^2 < 835/100000 ∧
    (101/100:ℝ)^128 <
      1 + (Nat.choose 128 2 : ℝ)/4096 + 3 * Nat.choose 128 4 / (4096:ℝ)^2 := by
  have e : Nat.choose 128 2 = 8128 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have e' : Nat.choose 128 4 = 10668000 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  rw [e,e']
  norm_num

/-- Constants in the finite random-support construction at n=512, m=244. -/
theorem finite_support_constants :
    ((128:ℝ)/2) * (1/8192) * (1/(1-128/2048)) = 1/120 ∧
    (24/5:ℝ) < (1-8128/(2:ℝ)^256)*(2564797/524288) ∧
    (4096:ℝ)*(1/(1-1/16) - 1 - 1/16) < 18 ∧
    (3:ℝ)^18 < (2:ℝ)^29 ∧
    (2:ℝ)*(2^29/2^244)/(4/5)^2 < 1/100 ∧
    (2021/2000:ℝ)^128 < 4 ∧
    (1/100:ℝ) < 99/100 * (2021/2000-1) := by
  norm_num

end
end Potential
