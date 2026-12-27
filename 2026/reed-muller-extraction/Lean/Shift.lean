import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite inequalities for the single-column estimate. -/
namespace Shift

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J]

theorem pair (u v x : ℝ) (h : 0 < u+v) :
    u*x*((u-v)/(u+v)) + v*(-x)*(-((u-v)/(u+v))) = u*x + v*(-x) := by
  field_simp
  ring

theorem affinity (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u+v) :
    (Real.sqrt u - Real.sqrt v)^2 ≤ (u-v)^2/(u+v) := by
  apply (le_div_iff₀ h).mpr
  calc
    _ ≤ (Real.sqrt u - Real.sqrt v)^2 * (Real.sqrt u + Real.sqrt v)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv,
        mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
    _ = _ := by
      rw [← mul_pow, mul_comm (Real.sqrt u - _), ← sq_sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Cauchy-Schwarz for a finite weighted inner product. -/
theorem cauchy (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (f i * g i))^2 ≤ (∑ i, w i * (f i)^2) * ∑ i, w i * (g i)^2 := by
  have H := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have aux (i : I) : Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i) =
      w i * (f i * g i) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
  simpa only [aux, mul_pow, Real.sq_sqrt (hw _)] using H

/-- If all local tests reproduce the global projection on pairing, the
average test has at least the energy of the global projection. -/
theorem averagedTest (w f : I → ℝ) (p : J → ℝ) (g : J → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∑ j, p j = 1)
    (h : ∀ j, ∑ i, w i * (f i * g j i) = ∑ i, w i * (f i)^2) :
    ∑ i, w i * (f i)^2 ≤ ∑ i, w i * (∑ j, p j * g j i)^2 := by
  have cross : ∑ i, w i * (f i * ∑ j, p j * g j i) = ∑ i, w i * (f i)^2 := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, p j * (∑ i, w i * (f i * g j i)) := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [h, ← Finset.sum_mul, hp, one_mul]
  have H : 0 ≤ ∑ i, w i * (f i - ∑ j, p j * g j i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at H
  simp only [show ∀ a b c : ℝ, a * (2 * b * c) = 2 * (a * (b*c)) from
    fun _ _ _ => by ring, ← Finset.mul_sum] at H
  linarith

theorem support (p g : J → ℝ) (hp : ∀ j, 0 ≤ p j) (b : ℝ)
    (h : ∑ j, p j * (if g j = 0 then 0 else 1) ≤ b) :
    (∑ j, p j * g j)^2 ≤ b * ∑ j, p j * (g j)^2 := by
  have H := cauchy p (fun j => if g j = 0 then 0 else 1) g hp
  have hz (j : J) : (if g j = 0 then 0 else 1 : ℝ) * g j = g j := by
    split <;> simp_all only [zero_mul, one_mul]
  have he (j : J) : (if g j = 0 then 0 else 1 : ℝ)^2 =
      (if g j = 0 then 0 else 1 : ℝ) := by split <;> norm_num
  simp only [hz,he] at H
  exact H.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun j _ =>
    mul_nonneg (hp j) (sq_nonneg _)))

/-- Normalization for the centered XOR of two independent Bernoulli bits. -/
theorem splitBias (u t v : ℝ) (hv : v = u+t-2*u*t) :
    (1-2*u)^2*t*(1-t) = (v-u)*(1-u-v) ∧
      v*(1-v) = u*(1-u) + (1-2*u)^2*t*(1-t) := by
  subst v
  constructor <;> ring

/-- Low-degree mass is controlled by a diagonal conditional expectation. -/
theorem lowEnergy (e d : I → ℝ) (L : Finset I) (r A : ℝ)
    (he : ∀ i, 0 ≤ e i) (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i ∈ L, r ≤ d i) (hr : 0 < r) (h : ∑ i, d i * e i ≤ A) :
    ∑ i ∈ L, e i ≤ A/r := by
  rw [le_div_iff₀ hr, mul_comm, Finset.mul_sum]
  exact le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hl i hi) (he i))
    (le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ L)
      fun i _ _ => mul_nonneg (hd i) (he i)) h)

/-- Combining support bounds with the spectrum of the local tests. -/
theorem restriction (p : J → ℝ) (g : J → I → ℝ) (L : Finset I)
    (A b c : ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hb : 0 ≤ b)
    (ht : ∀ j, ∑ i, (g j i)^2 = A)
    (hl : ∀ j, ∑ i ∈ L, (g j i)^2 ≤ c * A)
    (hh : ∀ i ∉ L, ∑ j, p j * (if g j i = 0 then 0 else 1) ≤ b) :
    ∑ i, (∑ j, p j * g j i)^2 ≤ A * (c + b) := by
  have point (i : I) :
      (∑ j, p j * g j i)^2 ≤
        (if i ∈ L then ∑ j, p j * (g j i)^2 else 0) + b * ∑ j, p j * (g j i)^2 := by
    by_cases h : i ∈ L
    · rw [ite_eq_left h]
      have H := cauchy p (fun _ => 1) (fun j => g j i) hp
      simp only [one_mul, one_pow, mul_one, hs] at H
      exact H.trans (le_add_of_nonneg_right
        (mul_nonneg hb (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _))))
    · rw [ite_eq_right h,zero_add]
      exact support p (fun j => g j i) hp b (hh i h)
  have H := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← Finset.mul_sum] at H
  have low : ∑ i ∈ L, ∑ j, p j * (g j i)^2 ≤ c * A := by
    rw [sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, p j * (c*A) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hl j) (hp j)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have tot : ∑ i, ∑ j, p j * (g j i)^2 = A := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, ht, ← Finset.sum_mul, hs, one_mul]
  rw [tot] at H
  linarith
