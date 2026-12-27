import Shift

/-! The square-root density argument for controlling the entire law. -/
namespace Density

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {C Y : Type} [Fintype C] [Fintype Y]

theorem tail (w e : C → ℝ) (T : Finset C) (W B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) (h : 0 < W)
    (hT : ∀ i ∈ T, W ≤ w i) (hB : ∑ i, w i * e i ≤ B) :
    ∑ i ∈ T, e i ≤ B / W :=
  Shift.lowEnergy e w T W B he hw hT h hB

/-- Row sums give the upper bound for the restricted Gram form. -/
theorem gram (q : C → C → ℝ) (b : C → ℝ) (M : ℝ)
    (hs : ∀ i j, q i j = q j i)
    (h : ∀ i, ∑ j, |q i j| ≤ M) :
    ∑ i, ∑ j, q i j * b i * b j ≤ M * ∑ i, (b i)^2 := by
  have pair (i j : C) :
      2 * (q i j * b i * b j) ≤ |q i j| * b i^2 + |q j i| * b j^2 := by
    rw [hs j i]
    rcases le_total 0 (q i j) with hp|hn
    · rw [abs_of_nonneg hp]
      nlinarith [mul_nonneg hp (sq_nonneg (b i - b j))]
    · rw [abs_of_nonpos hn]
      nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (b i + b j))]
  have row : ∑ i, ∑ j, |q i j| * b i^2 ≤ M * ∑ i, (b i)^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have col : ∑ i, ∑ j, |q j i| * b j^2 ≤ M * ∑ i, (b i)^2 := by
    rw [sum_comm]
    exact row
  have H := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← Finset.mul_sum] at H
  linarith

/-- Expansion of the quadratic form under the actual output law. -/
theorem expansion (p : Y → ℝ) (X : C → Y → ℝ) (b : C → ℝ) :
    ∑ y, p y * (∑ i, b i * X i y)^2 =
      ∑ i, ∑ j, (∑ y, p y * X i y * X j y) * b i * b j := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The Gram estimate for the low part implies a total variation estimate.
The hypotheses are the three Parseval identities and one second moment. -/
theorem variation (w g u : Y → ℝ) (t z : ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hn : ∑ y, w y * (g y)^2 = 1)
    (hr : ∑ y, w y * (g y - u y)^2 = t)
    (ha : ∑ y, w y * (g y * u y) = 1 - t)
    (hG : ∑ y, w y * (g y * u y)^2 ≤ (1+z)*(1-t)) :
    ∑ y, w y * |(g y)^2 - 1| ≤ Real.sqrt t + Real.sqrt (t+z) := by
  have part : ∑ y, w y * |g y * (g y - u y)| ≤ Real.sqrt t := by
    apply (Real.le_sqrt (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)) ht).mpr
    have H := Shift.cauchy w (fun y => |g y|) (fun y => |g y - u y|) hw
    simpa only [abs_mul, sq_abs, hn, hr, one_mul] using H
  have var : ∑ y, w y * (g y * u y - 1)^2 ≤ t+z := by
    simp only [show ∀ a b : ℝ, a * (b - 1)^2 = a * b^2 - 2 * (a*b) + a from
      fun _ _ => by ring, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
    nlinarith [mul_nonneg ht hz]
  have rest : ∑ y, w y * |g y * u y - 1| ≤ Real.sqrt (t+z) := by
    apply (Real.le_sqrt (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _))
      (add_nonneg ht hz)).mpr
    have H := Shift.cauchy w (fun _ => 1) (fun y => |g y * u y - 1|) hw
    simp only [one_pow, one_mul, mul_one, sq_abs, hs] at H
    exact H.trans var
  refine le_trans ?_ (add_le_add part rest)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rw [show g i^2 - 1 = g i * (g i - u i) + (g i * u i - 1) by ring]
  exact abs_add_le _ _
