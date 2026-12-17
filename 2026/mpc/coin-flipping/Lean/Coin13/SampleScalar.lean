module
public import Coin13.Scalar
public import Coin13.SampleMean

@[expose] public section

/-!
# The scalar inequality at a sampled test point

The exact moment recursion evaluates `φ` at the excluded child `u`.  A sampler only has an
estimate `u'` of `u`.  Convexity of `|·|^p` at `u'` and the scalar inequality at `u'` with
increment `(u - u') + v` give

`|u + v|^p ≤ |u|^p + p φ(u') v + C 2^(p-1) (|u - u'|^p + |v|^p)`,

so the test `φ(u')` may be used and the estimate only costs `|u - u'|^p`.
-/

namespace Coin13

open Finset

/-- Convexity of `x ↦ x^p`: `(a + b)^p ≤ 2^(p-1) (a^p + b^p)` for `a, b ≥ 0`. -/
theorem add_rpow_le_two {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hc := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul] at hc
  have e1 : (1 / 2 * a + 1 / 2 * b) = (a + b) / 2 := by ring
  have h2pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  rw [e1, Real.div_rpow (add_nonneg ha hb) (by norm_num), div_le_iff₀ h2pos] at hc
  have h2 : (2 : ℝ) ^ (p - 1) = 2 ^ p / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [h2]
  calc (a + b) ^ p ≤ (1 / 2 * a ^ p + 1 / 2 * b ^ p) * 2 ^ p := hc
    _ = 2 ^ p / 2 * (a ^ p + b ^ p) := by ring

theorem abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)).trans
    (add_rpow_le_two hp (abs_nonneg a) (abs_nonneg b))

/-- The tangent line of `|·|^p` at `u'` lies below the graph. -/
theorem abs_rpow_tangent {p : ℝ} (hp : 1 < p) (u u' : ℝ) :
    |u'| ^ p + p * phi p u' * (u - u') ≤ |u| ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne u' 0 with h0 | h0
  · subst h0
    have e : phi p 0 = 0 := by simp [phi]
    rw [e, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_mul, add_zero]
    exact Real.rpow_nonneg (abs_nonneg u) p
  · have ht : 0 < |u'| := abs_pos.mpr h0
    have hne : |u'| ≠ 0 := ht.ne'
    have hx : 0 ≤ |u| := abs_nonneg u
    have hb := one_add_mul_self_le_rpow_one_add (s := |u| / |u'| - 1)
      (by linarith [div_nonneg hx ht.le]) hp.le
    have e1 : (1 + (|u| / |u'| - 1)) ^ p = |u| ^ p / |u'| ^ p := by
      rw [show 1 + (|u| / |u'| - 1) = |u| / |u'| by ring, Real.div_rpow hx ht.le]
    rw [e1] at hb
    have htp : 0 < |u'| ^ p := Real.rpow_pos_of_pos ht p
    have e2 : |u'| ^ p = |u'| ^ (p - 1) * |u'| := by
      have h := Real.rpow_add ht (p - 1) 1
      rwa [sub_add_cancel, Real.rpow_one] at h
    have e4 : |u'| ^ (p - 1) = |u'| ^ (p - 2) * |u'| := by
      have h := Real.rpow_add ht (p - 2) 1
      rwa [show p - 2 + 1 = p - 1 by ring, Real.rpow_one] at h
    have hxt : |u| / |u'| * |u'| = |u| := div_mul_cancel₀ _ hne
    have hb2 : |u'| ^ p + p * |u'| ^ (p - 1) * (|u| - |u'|) ≤ |u| ^ p := by
      have h3 := mul_le_mul_of_nonneg_right hb htp.le
      rw [div_mul_cancel₀ _ htp.ne'] at h3
      have e3 : (1 + p * (|u| / |u'| - 1)) * |u'| ^ p
          = |u'| ^ p + p * |u'| ^ (p - 1) * (|u| - |u'|) := by
        rw [e2]
        linear_combination (p * |u'| ^ (p - 1)) * hxt
      rwa [e3] at h3
    have hphi : phi p u' * (u - u') ≤ |u'| ^ (p - 1) * (|u| - |u'|) := by
      rw [phi_eq, e4]
      have h5 : 0 ≤ |u'| ^ (p - 2) := (Real.rpow_pos_of_pos ht _).le
      have h7 : u' * u ≤ |u'| * |u| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h8 : |u'| * |u'| = u' * u' := abs_mul_abs_self u'
      have h6 : u' * (u - u') ≤ |u'| * (|u| - |u'|) := by linarith
      calc |u'| ^ (p - 2) * u' * (u - u') = |u'| ^ (p - 2) * (u' * (u - u')) := by ring
        _ ≤ |u'| ^ (p - 2) * (|u'| * (|u| - |u'|)) := mul_le_mul_of_nonneg_left h6 h5
        _ = |u'| ^ (p - 2) * |u'| * (|u| - |u'|) := by ring
    have h9 := mul_le_mul_of_nonneg_left hphi hp0.le
    linarith

/-- **The scalar inequality at a displaced test point.** -/
theorem scalar_displaced {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hsc : ScalarIneq p C)
    (u u' v : ℝ) :
    |u + v| ^ p ≤ |u| ^ p + p * phi p u' * v + C * 2 ^ (p - 1) * (|u - u'| ^ p + |v| ^ p) := by
  have h1 := hsc u' ((u - u') + v)
  rw [show u' + (u - u' + v) = u + v by ring] at h1
  have h2 := abs_rpow_tangent hp u u'
  have h3 := mul_le_mul_of_nonneg_left (abs_add_rpow_le hp.le (u - u') v) hC
  linarith

/-- With `C = 2^(2-p)` the constant of the displaced inequality is two. -/
theorem scalar_displaced_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (u u' v : ℝ) :
    |u + v| ^ p ≤ |u| ^ p + p * phi p u' * v + 2 * (|u - u'| ^ p + |v| ^ p) := by
  have h := scalar_displaced hp1 (Real.rpow_nonneg (by norm_num) _)
    (scalarIneq_two_rpow hp1 hp2) u u' v
  have e : (2 : ℝ) ^ (2 - p) * 2 ^ (p - 1) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rwa [e] at h

/-- The scalar inequality with the test `φ` evaluated at an arbitrary point `u'`:
`|u + v|^p ≤ |u|^p + p φ(u') v + C (|u - u'|^p + |v|^p)` for all real `u`, `u'`, `v`. -/
def DisplacedIneq (p C : ℝ) : Prop :=
  ∀ u u' v : ℝ,
    |u + v| ^ p ≤ |u| ^ p + p * phi p u' * v + C * (|u - u'| ^ p + |v| ^ p)

theorem ScalarIneq.displaced {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hsc : ScalarIneq p C) :
    DisplacedIneq p (C * 2 ^ (p - 1)) :=
  fun u u' v => scalar_displaced hp hC hsc u u' v

/-- For `1 < p ≤ 2` the displaced inequality holds with constant two. -/
theorem displacedIneq_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) : DisplacedIneq p 2 :=
  fun u u' v => scalar_displaced_two hp1 hp2 u u' v

/-- A `p`-th power of a number of size at most two is at most twice its size. -/
theorem abs_rpow_le_two_mul {p x : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hx : |x| ≤ 2) :
    |x| ^ p ≤ 2 * |x| := by
  have e : |x| ^ p = |x| ^ (p - 1) * |x| := by
    have h := Real.rpow_add' (abs_nonneg x) (show p - 1 + 1 ≠ 0 by linarith)
    rwa [sub_add_cancel, Real.rpow_one] at h
  have h1 : |x| ^ (p - 1) ≤ 2 := by
    calc |x| ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg x) hx (by linarith)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)

/-- The weighted power-mean inequality of `Coin13.weighted_rpow_mean` for an arbitrary law:
if `M ∑ w |U|^p ≤ B` then `M ∑ w |U| ≤ B^(1/p)`. -/
theorem IsMean.weighted_rpow_mean {α : Type*} {M : (α → ℝ) → ℝ} (hM : IsMean M) {p : ℝ}
    (hp : 1 < p) (r : ℕ) (w U : ℕ → α → ℝ) (hw0 : ∀ s x, 0 ≤ w s x)
    (hw1 : ∀ x, ∑ s ∈ range r, w s x ≤ 1) {B : ℝ} (hB : 0 < B)
    (h : M (fun x => ∑ s ∈ range r, w s x * |U s x| ^ p) ≤ B) :
    M (fun x => ∑ s ∈ range r, w s x * |U s x|) ≤ B ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans one_pos hp
  set c := B ^ (1 / p) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hB _
  have hcp : c ^ p = B := by
    rw [hc, ← Real.rpow_mul hB.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ c / (p * B) * x ^ p + c * (p - 1) / p := by
    intro x hx
    have hb := one_add_mul_self_le_rpow_one_add (s := x / c - 1)
      (by linarith [div_nonneg hx hc0.le]) hp.le
    have e1 : (1 + (x / c - 1)) ^ p = x ^ p / B := by
      rw [show 1 + (x / c - 1) = x / c by ring, Real.div_rpow hx hc0.le, hcp]
    rw [e1] at hb
    have e2 : x = c / p * (1 + p * (x / c - 1)) + c * (p - 1) / p := by
      field_simp
      ring
    have e3 : c / p * (x ^ p / B) = c / (p * B) * x ^ p := by
      field_simp
    have hcp0 : 0 ≤ c / p := (div_pos hc0 hp0).le
    have := mul_le_mul_of_nonneg_left hb hcp0
    linarith
  have hcoef : 0 ≤ c * (p - 1) / p :=
    div_nonneg (mul_nonneg hc0.le (by linarith)) hp0.le
  have hpt : ∀ x, ∑ s ∈ range r, w s x * |U s x| ≤
      c / (p * B) * ∑ s ∈ range r, w s x * |U s x| ^ p + c * (p - 1) / p := by
    intro x
    calc ∑ s ∈ range r, w s x * |U s x|
        ≤ ∑ s ∈ range r, (c / (p * B) * (w s x * |U s x| ^ p) + c * (p - 1) / p * w s x) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := mul_le_mul_of_nonneg_left (key |U s x| (abs_nonneg _)) (hw0 s x)
          linarith
      _ = c / (p * B) * ∑ s ∈ range r, w s x * |U s x| ^ p
            + c * (p - 1) / p * ∑ s ∈ range r, w s x := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (hw1 x) hcoef
          linarith
  have hcoef2 : 0 ≤ c / (p * B) := (div_pos hc0 (mul_pos hp0 hB)).le
  calc M (fun x => ∑ s ∈ range r, w s x * |U s x|)
      ≤ M (fun x => c / (p * B) * ∑ s ∈ range r, w s x * |U s x| ^ p + c * (p - 1) / p) :=
        hM.mono _ _ hpt
    _ = c / (p * B) * M (fun x => ∑ s ∈ range r, w s x * |U s x| ^ p) + c * (p - 1) / p := by
        rw [hM.add, hM.smul, hM.const]
    _ ≤ c / (p * B) * B + c * (p - 1) / p := by
        have := mul_le_mul_of_nonneg_left h hcoef2
        linarith
    _ = c := by
        field_simp
        ring

end Coin13
