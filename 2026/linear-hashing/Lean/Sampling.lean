import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-! Convert probabilities of hitting sets into a bound on a moment norm.
    Finite induction avoids any assumptions about continuous distributions. -/
namespace Sampling
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {Y I : Type} [Fintype Y] [Fintype I]

/-- A nonnegative count of mean at least one and variance at most its
    mean is positive with probability at least one half. The moment
    bounds alone suffice even if some nonzero values are negative. -/
theorem hit_half (w X : I → ℝ) (hw : ∀ i, 0 ≤ w i) (μ : ℝ) (hm : 1 ≤ μ)
    (first : ∑ i, w i * X i = μ)
    (second : ∑ i, w i * (X i)^2 ≤ μ + μ^2) :
    1/2 ≤ ∑ i, w i * (if X i ≠ 0 then (1:ℝ) else 0) := by
  have hp : 0 < μ := by linarith
  have point (i : I) :
      4 * μ * (w i * X i) - w i * (X i)^2 ≤
        4 * μ^2 * (w i * (if X i ≠ 0 then (1:ℝ) else 0)) := by
    by_cases h : X i = 0
    · simp [h]
    rw [ite_eq_left h]
    nlinarith [mul_nonneg (hw i) (sq_nonneg (X i - 2*μ))]
  have h := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, first] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*μ^2)
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hm)]

def hit (B T : Finset Y) : ℝ :=
  if ∃ y ∈ T, y ∈ B then 1 else 0

/-- Put the normalization and the constant factor into w.
    The hypothesis only needs to be proved on indicators. -/
theorem from_hits (p : ℝ) (hp : 1 ≤ p) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : I → Finset Y)
    (hits : ∀ T : Finset Y, (T.card : ℝ) ^ (1/p) ≤ ∑ i, w i * hit (B i) T)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (M : I → ℝ) (hm : ∀ i, 0 ≤ M i)
    (hM : ∀ i, ∀ y ∈ B i, f y ≤ M i) :
    (∑ y, (f y)^p)^(1/p) ≤ ∑ i, w i * M i := by
  have hp' : 0 < p := by linarith
  have hpi : 0 < 1/p := by positivity
  suffices aux : ∀ (T : Finset Y) (f : Y → ℝ) (M : I → ℝ),
      (∀ y, 0 ≤ f y) → (∀ y, y ∉ T → f y = 0) →
      (∀ i, 0 ≤ M i) → (∀ i, ∀ y ∈ B i, f y ≤ M i) →
      (∑ y, (f y)^p)^(1/p) ≤ ∑ i, w i * M i from
    aux univ f M hf (by simp) hm hM
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro g K hg hsup hk hb
    rcases T.eq_empty_or_nonempty with ht | ht
    · have he (y : Y) : g y = 0 := hsup y (by simp [ht])
      simp only [he,Real.zero_rpow hp'.ne',sum_const_zero,Real.zero_rpow hpi.ne']
      exact sum_nonneg fun i _ => mul_nonneg (hw i) (hk i)
    obtain ⟨a,ha,hmin⟩ := exists_min_image T g ht
    let d : Y → ℝ := fun y => if y ∈ T then g a else 0
    let r : Y → ℝ := fun y => g y - d y
    let R : I → ℝ := fun i => K i - g a * hit (B i) T
    have hd (y : Y) : 0 ≤ d y := by unfold d; split <;> simp [hg]
    have hr (y : Y) : 0 ≤ r y := by
      unfold r d
      split
      · exact sub_nonneg.mpr (hmin y (by assumption))
      · simpa using hg y
    have hs (y : Y) (hy : y ∉ T.erase a) : r y = 0 := by
      by_cases hy' : y ∈ T
      · have e : y = a := by by_contra hh; exact hy (mem_erase.mpr ⟨hh,hy'⟩)
        simp [r,d,e,ha]
      · simp [r,d,hy',hsup y hy']
    have hR (i : I) : 0 ≤ R i := by
      unfold R hit
      split
      next h =>
        obtain ⟨y,hy,hb'⟩ := h
        simpa using sub_nonneg.mpr ((hmin y hy).trans (hb i y hb'))
      · simpa using hk i
    have hbound (i : I) (y : Y) (hy : y ∈ B i) : r y ≤ R i := by
      by_cases hy' : y ∈ T
      · have ht' : ∃ z ∈ T, z ∈ B i := ⟨y,hy',hy⟩
        simpa [r,d,hy',R,hit,ht'] using hb i y hy
      · rw [hs y (fun he => hy' (mem_of_mem_erase he))]
        exact hR i
    have rem := ih (T.erase a) (erase_ssubset ha) r R hr hs hR hbound
    have base : (∑ y, (d y)^p)^(1/p) ≤ g a * (∑ i, w i * hit (B i) T) := by
      have eq : (∑ y, (d y)^p) = (T.card : ℝ) * (g a)^p := by
        have ep (y : Y) : (d y)^p = if y ∈ T then (g a)^p else 0 := by
          unfold d; split <;> simp [Real.zero_rpow hp'.ne']
        simp only [ep, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,nsmul_eq_mul]
      rw [eq,Real.mul_rpow (by positivity) (Real.rpow_nonneg (hg a) p),
          ← Real.rpow_mul (hg a),mul_one_div_cancel hp'.ne',Real.rpow_one,mul_comm]
      exact mul_le_mul_of_nonneg_left (hits T) (hg a)
    have hfg (y : Y) : d y + r y = g y := by unfold r; ring
    have triangle := Real.Lp_add_le_of_nonneg univ hp (fun y _ => hd y) (fun y _ => hr y)
    simp only [hfg] at triangle
    apply triangle.trans
    apply (add_le_add base rem).trans
    rw [mul_sum,← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    unfold R
    ring

end
end Sampling
