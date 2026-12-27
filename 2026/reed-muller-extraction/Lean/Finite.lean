import Shift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Estimates used to interpret the spectrum and the two applications. -/
namespace FiniteLaw

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {Y I : Type} [Fintype Y] [Fintype I]

theorem convolution [AddCommGroup Y] (p q : Y → ℝ) :
    ∑ x, |∑ y, p y * q (x-y)| ≤ (∑ y, |p y|) * ∑ z, |q z| := by
  refine le_trans (sum_le_sum fun x _ => abs_sum_le_sum_abs (fun y => p y * q (x-y)) univ) ?_
  rw [sum_comm, Finset.sum_mul]
  apply sum_le_sum
  intro y _
  simp only [abs_mul, ← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.subRight y) (fun z => |q z|)
  exact le_of_eq (congrArg (fun r => |p y| * r) h)

theorem synthesis (w : Y → ℝ) (b : I → ℝ) (X : I → Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (h : ∀ i y, |X i y| ≤ 1) :
    ∑ y, w y * |∑ i, b i * X i y| ≤ ∑ i, |b i| := by
  calc
    _ ≤ ∑ y, w y * ∑ i, |b i| := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hw y)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h i y)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem affinityError (p q : Y → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) :
    1 - (∑ i, Real.sqrt (p i) * Real.sqrt (q i))^2 ≤ ∑ i, |p i - q i| := by
  have h : ∀ i, (Real.sqrt (p i) - Real.sqrt (q i))^2 ≤ |p i - q i| := by
    intro i
    rcases le_total (p i) (q i) with h1 | h1
    · have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg (p i))
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      nlinarith [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
    · have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg (q i))
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      nlinarith [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
  have H := sum_le_sum (s := univ) fun i _ => h i
  simp only [sub_sq, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _),
     mul_assoc, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sp, sq'] at H
  nlinarith [sq_nonneg (1 - ∑ i, Real.sqrt (p i) * Real.sqrt (q i))]

/-- Relative entropy to a reference law splits into information and
relative entropy of the mixture. Logs here are natural. -/
theorem mixture (w : I → ℝ) (p : I → Y → ℝ) (q r : Y → ℝ)
    (hp : ∀ i y, 0 < p i y) (hq : ∀ y, 0 < q y) (hr : ∀ y, 0 < r y)
    (hm : ∀ y, ∑ i, w i * p i y = q y) :
    ∑ i, w i * ∑ y, p i y * Real.log (p i y / r y) =
    (∑ i, w i * ∑ y, p i y * Real.log (p i y / q y)) +
      ∑ y, q y * Real.log (q y / r y) := by
  simp only [Finset.mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  conv_rhs => rhs; lhs; rw [← hm y]
  rw [Finset.sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hp i y).ne' (hr y).ne', Real.log_div (hp i y).ne' (hq y).ne',
    Real.log_div (hq y).ne' (hr y).ne']
  ring
