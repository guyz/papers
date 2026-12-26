import Potential

/-! The finite obstruction after the one-map occupancy calculation.
    x labels an input list and i labels a map. Good lists have distinct entries. -/
namespace Lower
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem point (r M : ℝ) (hr : 1 ≤ r) (hm : 24/5 ≤ M) :
    21/2000 - (21/1280)*(r^128-M)^2 ≤ r-1 := by
  by_cases h : 2021/2000 ≤ r
  · linarith [sq_nonneg (r^128-M)]
  have hu : r^128 < 4 := by
    have hu' := pow_le_pow_left₀ (show 0 ≤ r by linarith) (le_of_not_ge h) 128
    exact hu'.trans_lt (by norm_num)
  have hw : 4/5 ≤ M-r^128 := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hw 2
  rw [← neg_sub (r^128) M, neg_sq] at hsq
  linarith

/-- Extract a single admissible support before the hash is drawn.
    r x i is the normalized 128-norm for the list x and map i.
    M i is the unconditional mean of its 128th power. -/
theorem at244 {X I : Type} [Fintype X] [Fintype I]
    (w : X → ℝ) (v : I → ℝ) (good : X → Prop)
    [DecidablePred good] (r : X → I → ℝ) (M : I → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (mass : 1/2 ≤ ∑ x, if good x then w x else 0)
    (hr : ∀ x, good x → ∀ i, 1 ≤ r x i) (hm : ∀ i, 24/5 ≤ M i)
    (var : ∀ i, ∑ x, w x * ((r x i)^128-M i)^2 ≤ 2^29 / 2^244) :
    ∃ x, good x ∧ 1/100 < ∑ i, v i * (r x i - 1) := by
  let cost (x : X) := ∑ i, v i * ((r x i)^128-M i)^2
  have upper : ∑ x, w x * cost x ≤ 2^29/2^244 := by
    calc
      _ = ∑ i, v i * ∑ x, w x * ((r x i)^128-M i)^2 := by
        simp only [cost,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ i, v i * (2^29/2^244) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (var i) (hv i))
      _ = _ := by rw [← sum_mul,hs,one_mul]
  have ex : ∃ x, good x ∧ cost x < 1/200 := by
    by_contra! neg
    have low : (∑ x, if good x then w x else 0) * (1/200) ≤
        ∑ x, w x * cost x := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      split
      next hx => exact mul_le_mul_of_nonneg_left (neg x hx) (hw x)
      next =>
        rw [zero_mul]
        exact mul_nonneg (hw x) (sum_nonneg (fun i _ => mul_nonneg (hv i) (sq_nonneg _)))
    linarith only [mass,low,upper]
  obtain ⟨x,hx,hc⟩ := ex
  refine ⟨x,hx,?_⟩
  have step : 21/2000 - (21/1280)*cost x ≤ ∑ i, v i * (r x i - 1) := by
    calc
      _ = ∑ i, v i * (21/2000 - 21/1280*((r x i)^128-M i)^2) := by
        simp only [cost,mul_sub]
        rw [sum_sub_distrib,← sum_mul,hs,one_mul,mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ _ := sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (point _ _ (hr x hx i) (hm i)) (hv i))
  linarith only [hc,step]
end
end Lower
