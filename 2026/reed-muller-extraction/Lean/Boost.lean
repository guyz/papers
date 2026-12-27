import Shift

/-! The two contractions and norm estimates for signed slice sums. -/
namespace Boost

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J]

/-- Conditional Cauchy bound for adding independent flips.
The function d is the squared singular value in each product basis direction. -/
theorem diagonal (w : J → ℝ) (mu q : J → ℝ) (e d : I → ℝ)
    (L : Finset I) (A r : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ j, (mu j)^2 ≤ A * q j)
    (h1 : ∑ i, d i * e i = ∑ j, w j * (mu j)^2)
    (h2 : ∑ i, e i = ∑ j, w j * q j)
    (he : ∀ i, 0 ≤ e i) (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i ∈ L, r ≤ d i) (hr : 0 < r) :
    ∑ i ∈ L, e i ≤ A/r * ∑ i, e i := by
  rw [div_mul_eq_mul_div]
  apply Shift.lowEnergy e d L r _ he hd hl hr
  rw [h1,h2,Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp j) (hw j)

/-- The coarse estimate isolates the constant coefficient. -/
theorem coarse (w : J → ℝ) (g : J → I → ℝ) (o : I) (a : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hc : ∀ j, g j o = a) (ht : ∀ j, ∑ i, (g j i)^2 = a)
    (hh : ∀ i, i ≠ o → ∑ j, w j * (if g j i = 0 then 0 else 1) ≤ 1/2) :
    ∑ i, (∑ j, w j * g j i)^2 ≤ (a+a^2)/2 := by
  have hv : ∑ i, ∑ j, w j * (g j i)^2 = a := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, ht, ← Finset.sum_mul, hs, one_mul]
  have H : ∑ i, (∑ j, w j * g j i)^2 ≤
      ∑ i, ((if i = o then a^2/2 else 0) + (1/2) * ∑ j, w j * (g j i)^2) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : i = o
    · subst i
      simp only [hc, ← Finset.sum_mul, hs, one_mul, ite_true]
      linarith
    · rw [ite_eq_right h,zero_add]
      exact Shift.support w (fun j => g j i) hw _ (hh i h)
  rw [sum_add_distrib, sum_ite_eq', ← Finset.mul_sum, hv, ite_eq_left (mem_univ _)] at H
  linarith

omit [Fintype I]

theorem decay (f : ℕ → ℝ) (b : ℝ) (h : 0 ≤ b)
    (h0 : f 0 ≤ 1) (n : ℕ) (hstep : ∀ i < n, f (i+1) ≤ f i * b) :
    f n ≤ b^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ]
    exact (hstep n (by omega)).trans (mul_le_mul_of_nonneg_right
      (ih (fun i hi => hstep i (by omega))) h)

/-- One tilted binomial sum controls both bounds in the slice expansion. -/
theorem tilt (s : Finset I) (v : ℝ) :
    ∑ J ∈ s.powerset, v^J.card = (v+1)^s.card := by
  simpa using (prod_add_one (f := fun _ => v) s).symm

theorem upper (s : Finset I) (a : ℕ) (v b : ℝ)
    (hv : 0 ≤ v) (hb : 1 ≤ b) :
    ∑ J ∈ s.powerset with J.card ≤ a, (v*b)^J.card ≤ (v+1)^s.card * b^a := by
  rw [← tilt,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J : Finset I => J.card ≤ a) s.powerset)
    (fun J _ _ => mul_nonneg (pow_nonneg hv _) (pow_nonneg (by linarith) _)))
  refine sum_le_sum fun J hj => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (mem_filter.mp hj).2) (pow_nonneg hv _)

theorem lower (s : Finset I) (a : ℕ) (v b : ℝ)
    (hv : 0 ≤ v) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∑ J ∈ s.powerset with ¬ J.card ≤ a, (v*b)^J.card ≤ (v+1)^s.card * b^(a+1) := by
  rw [← tilt,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J : Finset I => ¬ J.card ≤ a) s.powerset)
    (fun J _ _ => mul_nonneg (pow_nonneg hv _) (pow_nonneg hb _)))
  refine sum_le_sum fun J hj => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hb hb' (Nat.lt_of_not_ge (mem_filter.mp hj).2)) (pow_nonneg hv _)

/-- Composition with the large operator norms still leaves a small error. -/
theorem balance (j a : ℕ) (M d E : ℝ) (hm : 0 ≤ M)
    (hd : 0 ≤ d) (ht : d ≤ 1)
    (h : M^j * d^a ≤ E^a) :
    (j : ℝ) * M^j * (3*d^(a+1)) ≤ 3*j*E^a := by
  have h1 := mul_le_of_le_one_right (mul_nonneg (pow_nonneg hm j) (pow_nonneg hd a)) ht
  have h2 := mul_le_mul_of_nonneg_left (h1.trans h) (show 0 ≤ 3*(j : ℝ) by positivity)
  rw [pow_succ]
  linarith
