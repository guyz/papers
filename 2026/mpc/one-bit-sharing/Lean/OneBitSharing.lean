import Mathlib

/-! ## RateBinomial -/
section
/-! Estimates for weighted binomial coefficients using a single summand
and an exact mode. The endpoint parameters used later are rational. -/
namespace BitShare.Rate
open Finset
noncomputable section

abbrev lg (x : ℝ) := Real.logb 2 x

theorem lg2 : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) hx h

theorem lg_nat {x : ℕ} (h : 0 < x) : 0 ≤ lg x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem lg_one : lg 1 = 0 := by simp [lg]

theorem lg_pow_two (n : ℕ) : lg ((2:ℝ)^n) = n := by
  rw [lg, Real.logb_pow, ← lg, lg2, mul_one]

theorem lg_choose_le {n k : ℕ} (hk : k ≤ n) : lg (n.choose k) ≤ n := by
  exact (lg_mono (by exact_mod_cast Nat.choose_pos hk)
    (by exact_mod_cast Nat.choose_le_two_pow n k : (n.choose k : ℝ) ≤ (2:ℝ)^n)).trans_eq
    (lg_pow_two n)

def bin (p q : ℝ) (n k : ℕ) : ℝ := p^k * q^(n-k) * n.choose k

variable {n k i : ℕ} {p q : ℝ}

theorem bin_pos (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) : 0 < bin p q n k := by
  have := Nat.choose_pos hk
  unfold bin
  positivity

theorem lg_bin (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) :
    lg (bin p q n k) = k * lg p + ((n:ℝ) - k) * lg q + lg (n.choose k) := by
  have := Nat.choose_pos hk
  unfold bin lg
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow, Nat.cast_sub hk]

theorem tangent (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) (hs : p + q ≤ 1) :
    lg (n.choose k) ≤ k * (-lg p) + ((n:ℝ) - k) * (-lg q) := by
  have h : bin p q n k ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range (n+1), bin p q n i :=
        single_le_sum (f := bin p q n)
          (fun i hi => (bin_pos (Nat.le_of_lt_succ (mem_range.mp hi)) hp hq).le)
          (mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = (p+q)^n := (add_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) hs
  have := lg_mono (bin_pos hk hp hq) h
  rw [lg_bin hk hp hq, lg_one] at this
  linarith

private theorem adj (hi : i < n) (p q : ℝ) :
    bin p q n (i+1) * ((i+1:ℝ)*q) = bin p q n i * (((n:ℝ)-i)*p) := by
  have hc : (n.choose (i+1) : ℝ) * (i+1) = n.choose i * (((n-i:ℕ)):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [Nat.cast_sub hi.le] at hc
  unfold bin
  rw [pow_succ, show n-i = n-(i+1)+1 by omega, pow_succ]
  linear_combination p^i * q^(n-(i+1)) * p * q * hc

private theorem mode (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (he : n*p = (k:ℝ)) (hi : i ≤ n) : bin p q n i ≤ bin p q n k := by
  rcases le_total i k with h|h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have hjn : j < n := hj.trans_le hk
      have hk' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      have hle : (j+1:ℝ)*q ≤ ((n:ℝ)-j)*p := by
        nlinarith [congrArg (fun r : ℝ => (j:ℝ)*r) hs]
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*q by positivity)
      rw [adj hjn]
      exact mul_le_mul_of_nonneg_left hle (bin_pos hjn.le hp hq).le
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hjn : j < n := hi
      have hk' : (k:ℝ) ≤ j := by exact_mod_cast hj
      have hle : ((n:ℝ)-j)*p ≤ (j+1:ℝ)*q := by
        nlinarith [congrArg (fun r : ℝ => (j:ℝ)*r) hs]
      apply le_trans _ (ih hjn.le)
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*q by positivity)
      rw [adj hjn]
      exact mul_le_mul_of_nonneg_left hle (bin_pos hjn.le hp hq).le

theorem lower_choose (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (he : n*p = (k:ℝ)) :
    k * (-lg p) + ((n:ℝ)-k) * (-lg q) ≤ lg (n.choose k) + lg (n+1) := by
  have h : (1:ℝ) ≤ (n+1) * bin p q n k := by
    calc
      _ = (p+q)^n := by rw [hs, one_pow]
      _ = ∑ i ∈ range (n+1), bin p q n i := add_pow _ _ _
      _ ≤ _ := by
        simpa only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          sum_le_card_nsmul (range (n+1)) (bin p q n) (bin p q n k)
            (fun i hi => mode hk hp hq hs he (Nat.le_of_lt_succ (mem_range.mp hi)))
  have := lg_mono zero_lt_one h
  rw [lg_one, lg, Real.logb_mul (by positivity) (bin_pos hk hp hq).ne',
    ← lg, ← lg, lg_bin hk hp hq] at this
  linarith

end
end BitShare.Rate
end

/-! ## RateLogs -/
section
/-! Rational enclosures for the logarithms used in the finite binomial bounds.
Each argument is scaled by 1, 2 or 4 before applying the Taylor remainder. -/
namespace BitShare.Rate
open Real
noncomputable section

set_option maxHeartbeats 3500000

theorem log_low : 1.810966173 ≤ -lg 0.285 ∧ -lg 0.285 ≤ 1.810966178 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 4 * (0.285 : ℝ))
    (by norm_num) 11)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.285 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2), le_div_iff₀ (by positivity : 0 < Real.log 2)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_high : 1.043943345 ≤ -lg 0.485 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.485 : ℝ))
    (by norm_num) 6)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.485 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_frac : 0.862496474 ≤ -lg 0.55 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.55 : ℝ))
    (by norm_num) 9)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.55 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_clr_r : -lg 0.339101165 ≤ 1.560212357 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.339101165 : ℝ))
    (by norm_num) 20)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.339101165 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_ret_r : -lg 0.173117667 ≤ 2.530175135 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 4 * (0.173117667 : ℝ))
    (by norm_num) 19)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.173117667 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_mid_r : -lg 0.428988 ≤ 1.220990805 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.428988 : ℝ))
    (by norm_num) 11)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.428988 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_clr_h : -lg 0.333185728 ≤ 1.585601493 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 4 * (0.333185728 : ℝ))
    (by norm_num) 20)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.333185728 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_ret_h : -lg 0.169472194 ≤ 2.560879514 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 4 * (0.169472194 : ℝ))
    (by norm_num) 20)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.169472194 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_mid_h : -lg 0.38658 ≤ 1.371161097 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.38658 : ℝ))
    (by norm_num) 15)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.38658 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_lowc : 0.48398485 ≤ -lg 0.715 ∧ -lg 0.715 ≤ 0.483984855 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 1 * (0.715 : ℝ))
    (by norm_num) 18)
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2), le_div_iff₀ (by positivity : 0 < Real.log 2)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_highc : 0.95735566 ≤ -lg 0.515 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.515 : ℝ))
    (by norm_num) 6)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.515 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_fracc : 1.152003091 ≤ -lg 0.45 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.45 : ℝ))
    (by norm_num) 9)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.45 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_clr_rc : -lg 0.660898835 ≤ 0.597498645 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.660898835 : ℝ))
    (by norm_num) 20)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.660898835 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_ret_rc : -lg 0.826882333 ≤ 0.274246052 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 1 * (0.826882333 : ℝ))
    (by norm_num) 12)
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_mid_rc : -lg 0.571012 ≤ 0.808407033 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.571012 : ℝ))
    (by norm_num) 11)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.571012 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_clr_hc : -lg 0.666814272 ≤ 0.584643114 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 1 * (0.666814272 : ℝ))
    (by norm_num) 20)
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_ret_hc : -lg 0.830527806 ≤ 0.267899627 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 1 * (0.830527806 : ℝ))
    (by norm_num) 12)
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_mid_hc : -lg 0.61342 ≤ 0.705052892 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - 2 * (0.61342 : ℝ))
    (by norm_num) 15)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.61342 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end
end BitShare.Rate
end

/-! ## RateFinite -/
section
/-! Uniform finite estimates. The extraction depth is exactly floor(11a/20).
We lower bound a binomial by discarding the remainder modulo 20. -/
namespace BitShare.Rate
open Finset
noncomputable section

variable {n k l : ℕ} {p q r s : ℝ}

theorem upper (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ 1)
    (h₁ : -lg p ≤ r) (h₂ : -lg q ≤ s) :
    lg (n.choose k) ≤ k*r + ((n:ℝ)-k)*s := by
  apply (tangent hk hp hq hs).trans
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (by exact_mod_cast hk)))

theorem lower (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (he : n*p = (k:ℝ)) (h₁ : r ≤ -lg p) (h₂ : s ≤ -lg q) :
    k*r + ((n:ℝ)-k)*s ≤ lg (n.choose k) + lg (n+1) := by
  apply le_trans _ (lower_choose hk hp hq hs he)
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (by exact_mod_cast hk)))

theorem low_direct (hk : 200*k ≤ 57*n) : lg (n.choose k) ≤ 0.862175 * n := by
  have h := upper (show k ≤ n by omega) (by norm_num) (by norm_num) (by norm_num)
    log_low.2 log_lowc.2
  have hr : 200*(k:ℝ) ≤ 57*n := by exact_mod_cast hk
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem to_half (hk : k ≤ l) (hl : l ≤ n/2) : n.choose k ≤ n.choose l := by
  induction hk using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih => exact (Nat.choose_le_succ_of_lt_half_left (hi.trans_le hl)).trans ih

theorem low_lower (hk : 57*n ≤ k) (hl : k ≤ 100*n) :
    0.86217452 * (200*n) ≤ lg ((200*n).choose k) + lg (200*n+1) := by
  have h := lower (show 57*n ≤ 200*n by omega) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; ring) log_low.1 log_lowc.1
  have hc := lg_mono (by exact_mod_cast Nat.choose_pos (show 57*n ≤ 200*n by omega))
    (by exact_mod_cast to_half (n := 200*n) hk (by omega) :
      ((200*n).choose (57*n):ℝ) ≤ (200*n).choose k)
  push_cast at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem high_lower (n : ℕ) :
    0.99935068 * (200*n) ≤ lg ((200*n).choose (97*n)) + lg (200*n+1) := by
  have h := lower (show 97*n ≤ 200*n by omega) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; ring) log_high log_highc
  push_cast at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

def cut (a : ℕ) := 11*a/20

theorem cut_le (a : ℕ) : cut a ≤ a := by unfold cut; omega

theorem cut_bounds (a : ℕ) :
    (cut a : ℝ) ≤ 0.55*a ∧ 0.55*a ≤ (cut a : ℝ)+1 := by
  have h : 20*(cut a : ℝ) ≤ 11*a := by exact_mod_cast (show 20*cut a ≤ 11*a by unfold cut; omega)
  have j : 11*(a : ℝ) ≤ 20*cut a+20 := by
    exact_mod_cast (show 11*a ≤ 20*cut a+20 by unfold cut; omega)
  constructor <;> linarith

theorem cut_lower (a : ℕ) :
    0.99277445*a ≤ lg (a.choose (cut a)) + 20 + lg (a+1) := by
  let v := a/20
  have hm : 20*v ≤ a := by unfold v; omega
  have ht : 11*v ≤ cut a := by unfold v cut; omega
  have hgap : 9*v + cut a ≤ a := by unfold v cut; omega
  have hc : (20*v).choose (11*v) ≤ a.choose (cut a) := by
    calc
      _ = (20*v).choose (9*v) := by
        rw [← Nat.choose_symm (show 11*v ≤ 20*v by omega), show 20*v - 11*v = 9*v by omega]
      _ ≤ (9*v+cut a).choose (9*v) := Nat.choose_le_choose _ (by omega)
      _ = (9*v+cut a).choose (cut a) := by
        rw [← Nat.choose_symm (show cut a ≤ 9*v+cut a by omega), Nat.add_sub_cancel]
      _ ≤ _ := Nat.choose_le_choose _ hgap
  have h := lower (show 11*v ≤ 20*v by omega) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; ring) log_frac log_fracc
  have h₁ := lg_mono (by exact_mod_cast Nat.choose_pos (show 11*v ≤ 20*v by omega))
    (by exact_mod_cast hc : ((20*v).choose (11*v):ℝ) ≤ a.choose (cut a))
  have h₂ := lg_mono (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1 :
    (20*(v:ℝ)+1) ≤ a+1)
  have h₃ : (a:ℝ) ≤ 20*v+19 := by exact_mod_cast (show a ≤ 20*v+19 by unfold v; omega)
  push_cast at h
  linarith [Nat.cast_nonneg (α := ℝ) v]

end
end BitShare.Rate
end

/-! ## RatePiece -/
section
/-! Price of one arbitrary piece. The displayed affine bounds can be summed
over any profile. The common overhead includes both ceilings and the mode loss. -/
namespace BitShare.Rate
open Finset
noncomputable section

def overhead (b : ℕ) : ℝ := 20 + lg (b+1) + lg (4*b+1)

variable {b d a L m : ℕ}

theorem lg_plus (x : ℝ) (h : 0 ≤ x) : 0 ≤ lg (x+1) :=
  Real.logb_nonneg (by norm_num) (by linarith)

theorem overhead_pos (b : ℕ) : 0 ≤ overhead b := by
  unfold overhead
  exact add_nonneg (add_nonneg (by norm_num) (lg_plus _ (by positivity))) (lg_plus _ (by positivity))

def ratio (L a : ℕ) : ℝ := (L.choose (cut a):ℝ) / a.choose (cut a)

theorem ratio_ge (ha : a ≤ L) : 1 ≤ ratio L a := by
  have h := Nat.choose_pos (cut_le a)
  exact (one_le_div (by positivity : (0:ℝ) < a.choose (cut a))).mpr
    (by exact_mod_cast Nat.choose_le_choose _ ha)

/-- Every admissible count of colors is allowed, including the advertised ceiling. -/
structure Piece (b : ℕ) where
  d : ℕ
  a : ℕ
  L : ℕ
  m : ℕ
  miss : a ≤ L
  cap : L ≤ d
  len : d ≤ b
  pos : 0 < m
  cost : (m:ℝ) ≤ (4*b+1) * ratio L a

def ceilingPiece (ha : a ≤ L) (hl : L ≤ d) (hd : d ≤ b) (hb : 0 < b) : Piece b :=
  ⟨d, a, L, ⌈4*b*ratio L a⌉₊, ha, hl, hd, by
    have h : 0 < ratio L a := lt_of_lt_of_le zero_lt_one (ratio_ge ha)
    exact Nat.ceil_pos.mpr (by positivity), by
    have h : 0 < ratio L a := lt_of_lt_of_le zero_lt_one (ratio_ge ha)
    apply (Nat.ceil_lt_add_one (show 0 ≤ 4*b*ratio L a by positivity)).le.trans
    linarith [ratio_ge ha]⟩

namespace Piece

variable (P : Piece b)

def col : ℝ := lg P.m
def rem : ℝ := lg ((P.d-cut P.a).choose (P.a-cut P.a))

theorem col_pos : 0 ≤ P.col := lg_nat P.pos

theorem rem_pos : 0 ≤ P.rem :=
  lg_nat (Nat.choose_pos (Nat.sub_le_sub_right (P.miss.trans P.cap) _))

theorem rem_le : P.rem ≤ P.d := by
  apply (lg_choose_le (Nat.sub_le_sub_right (P.miss.trans P.cap) (cut P.a))).trans
  exact_mod_cast Nat.sub_le _ _

theorem col_le : P.col ≤ lg (4*b+1) + lg (P.L.choose (cut P.a)) - lg (P.a.choose (cut P.a)) := by
  have hp := Nat.choose_pos (cut_le P.a)
  have hq := Nat.choose_pos ((cut_le P.a).trans P.miss)
  have hm := lg_mono (by exact_mod_cast P.pos) P.cost
  unfold ratio lg at hm
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_div (by positivity) (by positivity)] at hm
  unfold col lg
  linarith only [hm]

theorem col_simple : P.col ≤ P.d + overhead b := by
  have h := lg_choose_le ((cut_le P.a).trans P.miss)
  have h' := lg_nat (Nat.choose_pos (cut_le P.a))
  have hc : (P.L:ℝ) ≤ P.d := by exact_mod_cast P.cap
  unfold overhead
  linarith only [P.col_le,h,h',hc,lg_plus b (by positivity)]

theorem col_base :
    P.col ≤ lg (P.L.choose (cut P.a)) - 0.99277445*P.a + overhead b := by
  have h := lg_mono (by positivity) (show (P.a:ℝ)+1 ≤ b+1 from
    add_le_add (by exact_mod_cast (P.miss.trans P.cap).trans P.len) le_rfl)
  unfold overhead
  linarith only [P.col_le,h,cut_lower P.a]

theorem weighted_r :
    P.col + 0.536*P.rem ≤
      0.454708*P.d + 0.5974991*((P.L:ℝ) - 0.515*P.d) + 4 + overhead b := by
  have j := upper ((cut_le P.a).trans P.miss) (by norm_num) (by norm_num)
    (by norm_num) log_clr_r log_clr_rc
  have k := upper (Nat.sub_le_sub_right (P.miss.trans P.cap) (cut P.a))
    (by norm_num) (by norm_num) (by norm_num) log_ret_r log_ret_rc
  rw [Nat.cast_sub (cut_le P.a), Nat.cast_sub ((cut_le P.a).trans (P.miss.trans P.cap))] at k
  have ha : (P.a:ℝ) ≤ P.L := by exact_mod_cast P.miss
  have hl : (P.L:ℝ) ≤ P.d := by exact_mod_cast P.cap
  unfold rem
  linarith only [P.col_base,j,k,ha,hl,(cut_bounds P.a).1,(cut_bounds P.a).2,
    Nat.cast_nonneg (α := ℝ) P.a]

theorem weighted_h :
    P.col + 0.5*P.rem ≤
      0.435042*P.d + 0.584644*((P.L:ℝ) - 0.515*P.d) + 4 + overhead b := by
  have j := upper ((cut_le P.a).trans P.miss) (by norm_num) (by norm_num)
    (by norm_num) log_clr_h log_clr_hc
  have k := upper (Nat.sub_le_sub_right (P.miss.trans P.cap) (cut P.a))
    (by norm_num) (by norm_num) (by norm_num) log_ret_h log_ret_hc
  rw [Nat.cast_sub (cut_le P.a), Nat.cast_sub ((cut_le P.a).trans (P.miss.trans P.cap))] at k
  have ha : (P.a:ℝ) ≤ P.L := by exact_mod_cast P.miss
  have hl : (P.L:ℝ) ≤ P.d := by exact_mod_cast P.cap
  unfold rem
  linarith only [P.col_base,j,k,ha,hl,(cut_bounds P.a).1,(cut_bounds P.a).2,
    Nat.cast_nonneg (α := ℝ) P.a]

end Piece
end
end BitShare.Rate
end

/-! ## RateCover -/
section
/-! Finite covering by repeated independent samples, by counting bad lists. -/
namespace BitShare.Rate
open Finset
noncomputable section

private theorem exp_miss {m t : ℕ} {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (_hg : 0 < g)
    (hga : g ≤ a) (hs : a ≤ 2^t) (hm : (t+1:ℝ)*a ≤ m*g) :
    a * ((1-g/a)*b)^m < b^m := by
  have h₀ : 0 ≤ 1-g/a := by
    apply sub_nonneg.mpr
    rwa [div_le_one ha]
  have h₁ : 1-g/a ≤ Real.exp (-(g/a)) := by
    simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-(g/a))
  have h₂ : -(m:ℝ)*(g/a) ≤ -(t+1:ℝ) := by
    rw [neg_mul, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ ha]
    exact hm
  have h₃ : (1-g/a)^m ≤ Real.exp (-(t+1:ℝ)) := by
    apply (pow_le_pow_left₀ h₀ h₁ m).trans
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_le_exp]
    rwa [neg_mul] at h₂
  have h₄ : a < Real.exp ((t:ℝ)+1) := by
    apply hs.trans_lt
    calc
      _ ≤ (Real.exp 1)^t := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ < _ := by rw [← Real.exp_nat_mul,mul_one, Real.exp_lt_exp]; linarith
  have h : a * (1-g/a)^m < 1 := by
    apply (mul_le_mul_of_nonneg_left h₃ ha.le).trans_lt
    rw [Real.exp_neg, ← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    exact h₄
  rw [mul_pow, ← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) h

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {g t : ℕ}

theorem cover_count (p : B → A → Prop) [∀ u x, Decidable (p u x)]
    (hg : 0 < g) (hg' : g ≤ Fintype.card A) (ht : Fintype.card A ≤ 2^t)
    (hr : ∀ x, Fintype.card {b // p b x} * Fintype.card A = g * Fintype.card B) :
    ∃ m : ℕ, 0 < m ∧ m*g ≤ (t+2)*Fintype.card A ∧
      ∃ f : Fin m → B, ∀ x, ∃ i, p (f i) x := by
  classical
  let a := Fintype.card A
  let b := Fintype.card B
  let m := (t+1)*a/g+1
  have ha : 0 < a := hg.trans_le hg'
  have hb : 0 < b := Fintype.card_pos
  have hm : (t+1)*a ≤ m*g := by
    unfold m
    rw [add_mul _ 1 g, one_mul]
    exact (Nat.lt_div_mul_add hg).le
  have hmg : m*g ≤ (t+2)*a := by
    unfold m
    rw [add_mul,one_mul,show t+2 = t+1+1 by rfl,add_mul (t+1),one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hg'
  refine ⟨m,Nat.succ_pos _,hmg,?_⟩
  by_contra! h
  choose x hx using h
  let bad (y : A) := {u : B // ¬p u y}
  let enc : (Fin m → B) → Σ y, Fin m → bad y :=
    fun f => ⟨x f,fun i => ⟨f i,hx f i⟩⟩
  have hinj : Function.Injective enc := by
    have hinv : Function.LeftInverse (fun s : Σ y, Fin m → bad y => fun i => (s.2 i).val) enc :=
      fun _ => rfl
    exact hinv.injective
  have henc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at henc
  have hc (y : A) : (Fintype.card (bad y) : ℝ) = (1-(g:ℝ)/a)*b := by
    have hcard : Fintype.card (bad y) = b - Fintype.card {u : B // p u y} :=
      Fintype.card_subtype_compl (fun u => p u y)
    have hle : Fintype.card {u : B // p u y} ≤ b :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hcard, Nat.cast_sub hle]
    have hpos : (0:ℝ) < a := by positivity
    have h1 : (Fintype.card {u : B // p u y} : ℝ) * a = (g:ℝ)*b := by
      exact_mod_cast hr y
    field_simp
    linarith
  have hcard : (b:ℝ)^m ≤ a * ((1-(g:ℝ)/a)*b)^m := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr henc
    push_cast at hh
    simp_rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hc] at hh
    simpa [a,b] using hh
  exact (exp_miss (m:=m) (t:=t) (g:=g) (a:=a) (b:=b)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hg')
    (by exact_mod_cast ht) (by exact_mod_cast hm)).not_ge hcard

end
end BitShare.Rate



/-! The arbitrary-profile partition cover, including empty parts. -/
namespace BitShare.Rate
open Finset
noncomputable section

private theorem regular {A B : Type} [Fintype A] [Fintype B]
    (p : B → A → Prop) [∀ u x, Decidable (p u x)] {g : ℕ}
    (hcol : ∀ u, Fintype.card {x // p u x} = g)
    (hrow : ∀ x y, ∃ e : B ≃ B, ∀ u, p u x ↔ p (e u) y) (x : A) :
    Fintype.card {u // p u x} * Fintype.card A = g * Fintype.card B := by
  have h (y : A) : Fintype.card {u // p u x} = Fintype.card {u // p u y} := by
    obtain ⟨e,he⟩ := hrow x y
    exact Fintype.card_congr (e.subtypeEquiv he)
  calc
    _ = ∑ _y : A, Fintype.card {u // p u x} := by simp [mul_comm]
    _ = ∑ y : A, Fintype.card {u // p u y} := sum_congr rfl (fun y _ => h y)
    _ = ∑ u : B, Fintype.card {y // p u y} := by
      simp_rw [Fintype.card_subtype,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hcol,mul_comm]

variable {s t a c d : ℕ}

abbrev Cube (t : ℕ) := Finset (Fin t)
abbrev row (t a : ℕ) (x : Cube t) := x.card = a

abbrev Slice (t a : ℕ) := {x : Cube t // x.card = a}

theorem slice_card (t a : ℕ) : Fintype.card (Slice t a) = t.choose a := by
  have he : (univ : Finset (Cube t)).filter (fun x => x.card = a) =
      powersetCard a univ := by ext; simp
  change Fintype.card {x : Cube t // x.card = a} = _
  rw [Fintype.card_subtype,he,card_powersetCard,card_univ,Fintype.card_fin]

def rename {X Y : Type} (e : X ≃ Y) : Finset X ≃o Finset Y :=
  ⟨e.finsetCongr, fun {_ _} => map_subset_map⟩

theorem rename_card {X Y : Type} (e : X ≃ Y) (x : Finset X) : (rename e x).card = x.card :=
  Finset.card_map _

private theorem same_orbit (x y : Slice t a) :
    ∃ w : Equiv.Perm (Fin t), rename w y.val = x.val := by
  have h : Fintype.card ↥y.val = Fintype.card ↥x.val := by simp [y.property,x.property]
  let e : ↥y.val ≃ ↥x.val := Fintype.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact e.extendSubtype_mem j hj
  · rw [rename_card,y.property,x.property]

def parts (ht : t = s+a) : Cube t ≃o Cube s × Cube a :=
  (rename ((finCongr ht).trans finSumFinEquiv.symm)).trans Finset.sumEquiv

theorem parts_card (ht : t = s+a) (x : Cube t) :
    (parts ht x).1.card + (parts ht x).2.card = x.card := by
  let f := (finCongr ht).trans finSumFinEquiv.symm
  have h := Finset.sumEquiv.symm_apply_apply (rename f x)
  rw [Finset.sumEquiv_symm_apply] at h
  change (Finset.sumEquiv (rename f x)).1.card + (Finset.sumEquiv (rename f x)).2.card = _
  rw [← Finset.card_disjSum,h,rename_card]

variable {u : ℕ}

private def hits (ht : t = s+u) (c d : ℕ) (w : Equiv.Perm (Fin t)) (x : Slice t (c+d)) :=
  let z := parts ht (rename w x.val)
  z.1.card = c ∧ z.2.card = d

private theorem hits_card (ht : t = s+u) (c d : ℕ) (w : Equiv.Perm (Fin t))
    [∀ x, Decidable (hits ht c d w x)] :
    Fintype.card {x // hits ht c d w x} = s.choose c * u.choose d := by
  let e := (rename w).trans (parts ht)
  have hh (y : Slice s c × Slice u d) : (e.symm (y.1.val,y.2.val)).card = c+d := by
    have h := parts_card ht (rename w (e.symm (y.1.val,y.2.val)))
    rw [rename_card] at h
    change (e (e.symm _)).1.card + (e (e.symm _)).2.card = _ at h
    rw [e.apply_symm_apply, y.1.property,y.2.property] at h
    exact h.symm
  have hback (y : Slice s c × Slice u d) :
      hits ht c d w ⟨e.symm (y.1.val,y.2.val),hh y⟩ := by
    change (e (e.symm _)).1.card = c ∧ (e (e.symm _)).2.card = d
    rw [e.apply_symm_apply]
    exact ⟨y.1.property,y.2.property⟩
  let f : {x // hits ht c d w x} ≃ Slice s c × Slice u d :=
    { toFun := fun x => (⟨(e x.val.val).1,x.property.1⟩,⟨(e x.val.val).2,x.property.2⟩)
      invFun := fun y => ⟨⟨_,hh y⟩,hback y⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (e.symm_apply_apply x.val.val))
      right_inv := fun y => Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }
  rw [Fintype.card_congr f, Fintype.card_prod,slice_card,slice_card]

theorem partition_cover (ht : t = s+u) (hc : c ≤ s) (hd : d ≤ u) :
    ∃ m : ℕ, 0 < m ∧ m * (s.choose c * u.choose d) ≤ (t+2) * t.choose (c+d) ∧
      ∃ f : Fin m → Cube t ≃o Cube s × Cube u,
        ∀ x, row t (c+d) x → ∃ i, row s c (f i x).1 ∧ row u d (f i x).2 := by
  classical
  let p := hits ht c d
  have hcol : ∀ w, Fintype.card {x // p w x} = s.choose c * u.choose d :=
    fun w => hits_card ht c d w
  have hrow (x y : Slice t (c+d)) :
      ∃ e : Equiv.Perm (Equiv.Perm (Fin t)), ∀ w, p w x ↔ p (e w) y := by
    obtain ⟨v,hv⟩ := same_orbit x y
    refine ⟨Equiv.mulRight v,?_⟩
    intro w
    have hw : rename (w * v) y.val = rename w x.val := by
      rw [← hv]
      change _ = Finset.map w.toEmbedding (Finset.map v.toEmbedding _)
      rw [Finset.map_map]
      rfl
    change hits ht c d w x ↔ hits ht c d (w * v) y
    unfold hits
    rw [hw]
  have hg : s.choose c * u.choose d ≤ Fintype.card (Slice t (c+d)) := by
    rw [← hcol 1]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hs : Fintype.card (Slice t (c+d)) ≤ 2^t := by
    rw [slice_card]
    exact Nat.choose_le_two_pow _ _
  obtain ⟨m,hm,hm',g,hg'⟩ := cover_count p
    (Nat.mul_pos (Nat.choose_pos hc) (Nat.choose_pos hd)) hg hs (regular p hcol hrow)
  rw [slice_card] at hm'
  refine ⟨m,hm,hm',fun i => (rename (g i)).trans (parts ht),?_⟩
  intro x hx
  exact hg' ⟨x,hx⟩

end
end BitShare.Rate
end

/-! ## RateProfile -/
section
/-! Aggregating a high part and paying for the biased split of a block. -/
namespace BitShare.Rate
open Finset
noncomputable section

/-- A high part of length t has z source positions present.
Zero-length pieces may always be added. -/
structure Profile (b t z p : ℕ) where
  piece : Fin p → Piece b
  size : ∑ i, (piece i).d = t
  misses : ∑ i, (piece i).L ≤ t-z

def profLoss (b p : ℕ) : ℝ := p * (4 + overhead b)

variable {b t z p x : ℕ}

theorem profLoss_pos (b p : ℕ) : 0 ≤ profLoss b p :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num) (overhead_pos _))

namespace Profile

variable (P : Profile b t z p)

def colors := ∑ i, (P.piece i).col
def retained := ∑ i, (P.piece i).rem

theorem total : ∑ i, ((P.piece i).d : ℝ) = t := by exact_mod_cast P.size

theorem dense (hz : 97*t ≤ 200*z) :
    ∑ i, ((P.piece i).L : ℝ) ≤ 0.515*t := by
  have h : 200*(∑ i, (P.piece i).L) ≤ 103*t := by have := P.misses; omega
  have h' : 200*(∑ i, ((P.piece i).L : ℝ)) ≤ 103*t := by exact_mod_cast h
  linarith

theorem colors_pos : 0 ≤ P.colors :=
  sum_nonneg (fun i _ => (P.piece i).col_pos)
theorem retained_pos : 0 ≤ P.retained :=
  sum_nonneg (fun i _ => (P.piece i).rem_pos)

theorem retained_le : P.retained ≤ t :=
  (sum_le_sum (fun i _ => (P.piece i).rem_le)).trans_eq P.total

theorem colors_le : P.colors ≤ t + profLoss b p := by
  apply (sum_le_sum (s := univ) (fun i _ => (P.piece i).col_simple)).trans
  rw [sum_add_distrib,P.total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold profLoss
  linarith [Nat.cast_nonneg (α := ℝ) p]

theorem weighted_r (hz : 97*t ≤ 200*z) :
    P.colors + 0.536*P.retained ≤ 0.454708*t + profLoss b p := by
  have h := sum_le_sum (s := univ) (fun i _ => (P.piece i).weighted_r)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,P.total] at h
  unfold colors retained profLoss
  linarith only [h,P.dense hz]

theorem weighted_h (hz : 97*t ≤ 200*z) :
    P.colors + 0.5*P.retained ≤ 0.435042*t + profLoss b p := by
  have h := sum_le_sum (s := univ) (fun i _ => (P.piece i).weighted_h)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,P.total] at h
  unfold colors retained profLoss
  linarith only [h,P.dense hz]

end Profile

structure Split (b x : ℕ) where
  l : ℕ
  t : ℕ
  y : ℕ
  z : ℕ
  m : ℕ
  size : b = l+t
  wt : x = y+z
  low : y ≤ l
  high : z ≤ t
  pos : 0 < m
  cost : m * (l.choose y * t.choose z) ≤ (b+2)*b.choose x
  cover : ∃ f : Fin m → Cube b ≃o Cube l × Cube t,
    ∀ w, row b x w → ∃ i, row l y (f i w).1 ∧ row t z (f i w).2

theorem get_split {l y : ℕ} (hs : b = l+t) (hw : x = y+z)
    (hl : y ≤ l) (hh : z ≤ t) :
    ∃ S : Split b x, S.l = l ∧ S.t = t ∧ S.y = y ∧ S.z = z := by
  subst x
  obtain ⟨m,hm,hc,hf⟩ := partition_cover hs hl hh
  exact ⟨⟨l,t,y,z,m,hs,rfl,hl,hh,hm,hc,hf⟩,rfl,rfl,rfl,rfl⟩

namespace Split
variable (S : Split b x)

def branch := lg S.m
def lowLog := lg (S.l.choose S.y)
def highLog := lg (S.t.choose S.z)

theorem branch_pos : 0 ≤ S.branch := lg_nat S.pos
theorem low_pos : 0 ≤ S.lowLog := lg_nat (Nat.choose_pos S.low)
theorem high_pos : 0 ≤ S.highLog := lg_nat (Nat.choose_pos S.high)
theorem low_le : S.lowLog ≤ S.l := lg_choose_le S.low
theorem low_block : S.lowLog ≤ b :=
  S.low_le.trans (by exact_mod_cast (show S.l ≤ b by have := S.size; omega))
theorem wt_le (S : Split b x) : x ≤ b := by
  have := S.size; have := S.wt; have := S.high; have := S.low; omega

theorem branch_le :
    S.branch + S.lowLog + S.highLog ≤ lg (b+2) + lg (b.choose x) := by
  have h₁ := S.pos
  have h₂ := Nat.choose_pos S.low
  have h₃ := Nat.choose_pos S.high
  have h₄ := Nat.choose_pos S.wt_le
  have hn := Nat.cast_le (α := ℝ) |>.mpr S.cost
  push_cast at hn
  have h := lg_mono (by positivity) hn
  unfold lg at h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)] at h
  unfold branch lowLog highLog lg
  linarith only [h]

theorem branch_block : S.branch ≤ b + lg (b+2) := by
  linarith only [S.branch_le,S.low_pos,S.high_pos,lg_choose_le S.wt_le]

end Split
end
end BitShare.Rate
end

/-! ## RateMiddle -/
section
/-! An integer split with exact high density. The low part absorbs at most
39 extra positions, staying on the increasing side of its binomial row. -/
namespace BitShare.Rate
noncomputable section

variable {b t z p x i j n : ℕ}

theorem lg_block_pos (b : ℕ) : 0 ≤ lg (b+2) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])

structure Middle (S : Split b x) (j i : ℕ) : Prop where
  low : S.l = 200*j
  high : S.t = 200*i
  count : S.z = 97*i
  start : 57*j ≤ S.y
  last : S.y ≤ 57*j+39
  half : S.y ≤ 100*j

theorem middle_exists (hb : b = 200*n) (ha : 57*n < x) (hh : x < 97*n) :
    ∃ (S : Split b x) (j i : ℕ), Middle S j i := by
  let j := (97*n-x+39)/40
  let i := n-j
  let y := x-97*i
  have hj : 1 ≤ j ∧ j ≤ n := by unfold j; omega
  have hi : n = j+i := by unfold i; omega
  have hy : 57*j ≤ y ∧ y ≤ 57*j+39 := by unfold y j i; unfold j; omega
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := get_split (show b = 200*j+200*i by omega)
    (show x = y+97*i by unfold y; omega) (by omega) (by omega)
  exact ⟨S,j,i,h₁,h₂,h₄,by omega,by omega,by omega⟩

namespace Middle
variable {S : Split b x} (h : Middle S j i)
include h

theorem dense : 97*S.t ≤ 200*S.z := by have := h.high; have := h.count; omega

theorem lower_left : 0.86217452*(200*j) ≤ S.lowLog + lg (b+2) := by
  have hb : 200*j ≤ b := by have := h.low; have := S.size; omega
  have h₁ := low_lower h.start h.half
  have h₂ := lg_mono (by positivity) (show (200*(j:ℝ)+1) ≤ b+2 by
    have : 200*(j:ℝ) ≤ b := by exact_mod_cast hb
    linarith)
  unfold Split.lowLog
  rw [h.low]
  linarith only [h₁,h₂]

theorem lower_right : 0.99935068*(200*i) ≤ S.highLog + lg (b+2) := by
  have hb : 200*i ≤ b := by have := h.high; have := S.size; omega
  have h₂ := lg_mono (by positivity) (show (200*(i:ℝ)+1) ≤ b+2 by
    have : 200*(i:ℝ) ≤ b := by exact_mod_cast hb
    linarith)
  unfold Split.highLog
  rw [h.high,h.count]
  linarith only [high_lower i,h₂]

theorem sizes : (b:ℝ) = 200*j + 200*i ∧ (S.t:ℝ) = 200*i ∧
    (x:ℝ) ≤ 57*j+97*i+39 := by
  have := S.size; have := S.wt; have := h.high; have := h.low
  have := h.count; have := h.last
  exact ⟨by exact_mod_cast (show b = 200*j+200*i by omega),by exact_mod_cast h.high,
    by exact_mod_cast (show x ≤ 57*j+97*i+39 by omega)⟩

theorem weighted_r (P : Profile b S.t S.z p) :
    S.branch + P.colors + 0.464*S.lowLog + (1-0.464)*P.retained ≤
    0.463868*b + 40 + 3*lg (b+2) + profLoss b p := by
  have hu := upper S.wt_le (by norm_num) (by norm_num)
    (by norm_num) log_mid_r log_mid_rc
  obtain ⟨hs,ht,hx⟩ := h.sizes
  linarith only [hu,hs,ht,hx,S.branch_le,h.lower_left,h.lower_right,P.weighted_r h.dense,
    Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j,lg_block_pos b]

theorem weighted_h (P : Profile b S.t S.z p) :
    S.branch + P.colors + 0.5*S.lowLog + (1-0.5)*P.retained ≤
    0.463807*b + 40 + 3*lg (b+2) + profLoss b p := by
  have hu := upper S.wt_le (by norm_num) (by norm_num)
    (by norm_num) log_mid_h log_mid_hc
  obtain ⟨hs,ht,hx⟩ := h.sizes
  linarith only [hu,hs,ht,hx,S.branch_le,h.lower_left,h.lower_right,P.weighted_h h.dense,
    Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j,lg_block_pos b]

end Middle
end
end BitShare.Rate
end

/-! ## RateWeighted -/
section
/-! Local minimax guarantee. Only the split depends on the price and source
count. The estimate holds for every subsequent piece profile. -/
namespace BitShare.Rate
noncomputable section

variable {b t z p x i j n : ℕ} {c : ℝ}

def loss (b p : ℕ) := 40 + 3*lg (b+2) + profLoss b p

theorem loss_nonneg (b p : ℕ) : 0 ≤ loss b p :=
  add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (lg_block_pos b))) (profLoss_pos _ _)

def budget (b p : ℕ) : ℝ := 0.464*b + loss b p

def cap (b p : ℕ) : ℝ := 3*b + loss b p

theorem budget_nonneg (b p : ℕ) : 0 ≤ budget b p :=
  add_nonneg (by positivity) (loss_nonneg _ _)

theorem budget_cap (b p : ℕ) : budget b p ≤ cap b p := by
  unfold budget cap
  linarith [Nat.cast_nonneg (α := ℝ) b]

theorem cap_nonneg (b p : ℕ) : 0 ≤ cap b p := (budget_nonneg _ _).trans (budget_cap _ _)

theorem interpolate {A B W D : ℝ} (hc : 0.464 ≤ c) (hc' : c ≤ 0.5)
    (h₁ : W + 0.464*A + (1-0.464)*B ≤ D)
    (h₂ : W + 0.5*A + (1-0.5)*B ≤ D) :
    W + c*A + (1-c)*B ≤ D := by
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hc)]

namespace Split
variable (S : Split b x) (P : Profile b S.t S.z p)

def Good (S : Split b x) (c : ℝ) : Prop :=
  ∀ (p : ℕ) (P : Profile b S.t S.z p),
    S.branch + P.colors + c*S.lowLog + (1-c)*P.retained ≤ budget b p

theorem bounds :
    S.branch + P.colors + S.lowLog ≤ cap b p ∧
    S.branch + P.colors + P.retained ≤ cap b p := by
  have ht : (S.t:ℝ) ≤ b := by exact_mod_cast (show S.t ≤ b by have := S.size; omega)
  unfold cap loss
  constructor <;>
    linarith only [ht,P.retained_le,S.low_block,P.colors_le,S.branch_block,lg_block_pos b]

theorem direct (he : S.t = 0)
    (h : c * lg (b.choose x) ≤ 0.464*b) : S.Good c := by
  have hs : S.l = b := by have := S.size; omega
  have hw : S.y = x := by have := S.wt; have := S.high; omega
  have hl : S.lowLog = lg (b.choose x) := by unfold lowLog; rw [hs,hw]
  have hm : S.branch ≤ lg (b+2) := by linarith only [S.branch_le,S.high_pos,hl]
  intro p P
  have hr := P.retained_le
  have hq := P.colors_le
  rw [show (S.t:ℝ) = 0 by exact_mod_cast he] at hr hq
  rw [hl,show P.retained = 0 from le_antisymm hr P.retained_pos]
  unfold budget loss
  linarith only [h,hm,hq,lg_block_pos b]

theorem all_high (he : S.l = 0) (hz : 97*b ≤ 200*x)
    (hc : 0.464 ≤ c) (hc' : c ≤ 0.5) : S.Good c := by
  have ht : S.t = b := by have := S.size; omega
  have hw : S.z = x := by have := S.wt; have := S.low; omega
  have h₀ := S.low_le
  rw [he,Nat.cast_zero] at h₀
  have hh : S.highLog = lg (b.choose x) := by unfold highLog; rw [ht,hw]
  have hm : S.branch ≤ lg (b+2) := by linarith only [S.branch_le,S.low_pos,hh]
  have hd : 97*S.t ≤ 200*S.z := by rw [ht,hw]; exact hz
  intro p P
  have hr := P.weighted_r hd
  have hq := P.weighted_h hd
  rw [show (S.t:ℝ) = b by exact_mod_cast ht] at hr hq
  unfold budget loss
  apply interpolate hc hc' <;>
    linarith only [h₀,hm,hr,hq,lg_block_pos b,Nat.cast_nonneg (α := ℝ) b]

theorem mixed (h : Middle S j i) (hc : 0.464 ≤ c) (hc' : c ≤ 0.5) : S.Good c := by
  intro p P
  unfold budget loss
  apply interpolate hc hc' <;>
    linarith only [h.weighted_r P,h.weighted_h P,Nat.cast_nonneg (α := ℝ) b]

end Split

theorem local_weighted (hb : b = 200*n) (hx : x ≤ b) (_hc : 0 ≤ c) (hc' : c ≤ 0.5) :
    ∃ S : Split b x, S.Good c := by
  by_cases h : c ≤ 0.464 ∨ x ≤ 57*n
  · obtain ⟨S,_,he,_⟩ := get_split (show b = b+0 by omega)
      (show x = x+0 by omega) hx le_rfl
    refine ⟨S,S.direct he ?_⟩
    rcases h with h | h
    · exact mul_le_mul h (lg_choose_le hx) (lg_nat (Nat.choose_pos hx)) (by norm_num)
    · have h₁ := low_direct (show 200*x ≤ 57*b by omega)
      have h₂ := mul_le_mul hc' h₁ (lg_nat (Nat.choose_pos hx)) (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]
  push Not at h
  by_cases h' : 97*n ≤ x
  · obtain ⟨S,he,_⟩ := get_split (show b = 0+b by omega)
      (show x = 0+x by omega) le_rfl hx
    exact ⟨S,S.all_high he (by omega) h.1.le hc'⟩
  obtain ⟨S,_,_,hs⟩ := middle_exists hb h.2 (by omega)
  exact ⟨S,S.mixed hs h.1.le hc'⟩

end
end BitShare.Rate
end

/-! ## RateBalance -/
section
/-! Adaptive orientation. The policy is fixed before the adversary chooses
the two counts and all subsequent profiles in this block. -/
namespace BitShare.Rate
open Finset
noncomputable section

/-- The two-coordinate estimate that controls the accumulated costs. -/
theorem balance_step (x y u v : ℝ) (price : max x 0 * u + max y 0 * v ≤ 0) :
    (max (x+u) 0)^2 + (max (y+v) 0)^2 ≤ (max x 0)^2 + (max y 0)^2 + (u^2+v^2) := by
  have one (a b : ℝ) : (max (a+b) 0)^2 ≤ (max a 0)^2 + 2*max a 0*b + b^2 := by
    calc
      _ ≤ (max a 0 + b)^2 := by
        rcases le_total (a+b) 0 with h|h
        · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
        rw [max_eq_left h]
        exact pow_le_pow_left₀ h (add_le_add_left (le_max_left _ _) _) _
      _ = _ := by ring
  linarith [one x u, one y v]

def energy (x y : ℝ) := (max x 0)^2 + (max y 0)^2

theorem adaptive (x y : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ u v, c*u+(1-c)*v ≤ 0 →
      energy (x+u) (y+v) ≤ energy x y + (u^2+v^2) := by
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have hy : 0 ≤ max y 0 := le_max_right _ _
  by_cases h : 0 < max x 0 + max y 0
  · refine ⟨max x 0/(max x 0+max y 0), div_nonneg hx h.le,
      (div_le_one h).mpr (by linarith),?_⟩
    intro u v hp
    apply balance_step
    have h₁ := mul_nonpos_of_nonneg_of_nonpos h.le hp
    have h₂ : (max x 0+max y 0)*(max x 0/(max x 0+max y 0)) = max x 0 :=
      mul_div_cancel₀ _ h.ne'
    linarith only [h₁,congrArg (fun r => r*u) h₂,congrArg (fun r => r*v) h₂]
  · refine ⟨0.5,by norm_num,by norm_num,?_⟩
    intro u v _
    apply balance_step
    rw [show max x 0 = 0 by linarith,show max y 0 = 0 by linarith]
    simp

structure Plan (b : ℕ) where
  rev : Bool
  split : ∀ x : Fin (b+1), Split b x.val

variable {b p n : ℕ}

namespace Plan
variable (D : Plan b) {x : Fin (b+1)}

abbrev Choices (p : ℕ) (x : Fin (b+1)) := Profile b (D.split x).t (D.split x).z p

def common (P : D.Choices p x) := (D.split x).branch + P.colors
def right (P : D.Choices p x) := if D.rev then P.retained else (D.split x).lowLog
def left (P : D.Choices p x) := if D.rev then (D.split x).lowLog else P.retained

def u (P : D.Choices p x) := D.common P + D.right P - budget b p
def v (P : D.Choices p x) := D.common P + D.left P - budget b p

theorem bound (P : D.Choices p x) :
    D.u P ^ 2 + D.v P ^ 2 ≤ 2*cap b p ^ 2 := by
  obtain ⟨ha,hb⟩ := (D.split x).bounds P
  have low := (D.split x).low_pos
  have br := (D.split x).branch_pos
  have co := P.colors_pos
  have re := P.retained_pos
  have h₁ := budget_nonneg b p
  have h₂ := budget_cap b p
  have square (r : ℝ) (hr : 0 ≤ r) (hk : r ≤ cap b p) :
      (r - budget b p)^2 ≤ cap b p ^ 2 := by
    exact sq_le_sq' (by linarith) (by linarith)
  have h₃ := square _ (add_nonneg (add_nonneg br co) low) ha
  have h₄ := square _ (add_nonneg (add_nonneg br co) re) hb
  unfold u v common right left
  cases D.rev <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [h₃,h₄]

end Plan

theorem priced_plan (hb : b = 200*n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ D : Plan b, ∀ p x (P : D.Choices p x), c*D.u P + (1-c)*D.v P ≤ 0 := by
  have plan {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.5) (x : Fin (b+1)) :
      ∃ S : Split b x.val, S.Good r :=
    local_weighted hb (Nat.le_of_lt_succ x.isLt) hr hr'
  by_cases h : c ≤ 0.5
  · choose f hf using plan hc h
    refine ⟨⟨false,f⟩,?_⟩
    intro p x P
    simp only [Plan.u,Plan.v,Plan.common,Plan.right,Plan.left,Bool.false_eq_true,↓reduceIte]
    linarith only [hf x p P]
  · choose f hf using plan (show 0 ≤ 1-c by linarith) (by linarith)
    refine ⟨⟨true,f⟩,?_⟩
    intro p x P
    simp only [Plan.u,Plan.v,Plan.common,Plan.right,Plan.left,↓reduceIte]
    linarith only [hf x p P]

theorem choose_plan (hb : b = 200*n) (U V : ℝ) :
    ∃ D : Plan b, ∀ p x (P : D.Choices p x),
      energy (U+D.u P) (V+D.v P) ≤ energy U V + 2*cap b p ^ 2 := by
  obtain ⟨c,hc,hc',had⟩ := adaptive U V
  obtain ⟨D,hD⟩ := priced_plan hb hc hc'
  exact ⟨D,fun p x P => (had _ _ (hD p x P)).trans (add_le_add le_rfl (D.bound P))⟩

end
end BitShare.Rate
end

/-! ## ShareBase -/
section
/-! Finite dealer randomness, views of entire coalitions, and exact security. -/
noncomputable section
open scoped BigOperators
namespace BitShare

abbrev Bit := ZMod 2

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ a, 0 < w a
  sum : ∑ a, w a = 1

namespace Law
variable {Ω Δ J : Type} [Fintype Ω] [Fintype Δ] [Fintype J]

def avg (μ : Law Ω) (f : Ω → ℝ) := ∑ a, μ.w a * f a

lemma avg_congr (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ a, f a = g a) :
    μ.avg f = μ.avg g := congrArg _ (funext h)

@[simp] lemma avg_const (μ : Law Ω) (x : ℝ) : μ.avg (fun _ => x) = x := by
  simp [avg,← Finset.sum_mul,μ.sum]

def prod (μ : Law Ω) (ν : Law Δ) : Law (Ω × Δ) where
  w z := μ.w z.1 * ν.w z.2
  pos z := mul_pos (μ.pos _) (ν.pos _)
  sum := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum,ν.sum,μ.sum]

lemma avg_prod (μ : Law Ω) (ν : Law Δ) (f : Ω × Δ → ℝ) :
    (μ.prod ν).avg f = μ.avg (fun x => ν.avg fun y => f (x,y)) := by
  simp [avg,prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma avg_comm (μ : Law Ω) (ν : Law Δ) (f : Ω → Δ → ℝ) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg fun x => f x y) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

def unif (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  sum := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul,hn]

lemma unif_avg [Nonempty Ω] (f : Ω → ℝ) :
    (unif Ω).avg f = (Fintype.card Ω : ℝ)⁻¹ * ∑ a, f a := by
  simp [unif,avg,Finset.mul_sum]

lemma unif_perm [Nonempty Ω] (e : Equiv.Perm Ω) (f : Ω → ℝ) :
    (unif Ω).avg (fun a => f (e a)) = (unif Ω).avg f := by
  rw [unif_avg,unif_avg,Equiv.sum_comp e]

end Law

structure Scheme (I : Type) where
  Seed : Type
  [fseed : Fintype Seed]
  law : Law Seed
  Share : I → Type
  [fshare : ∀ i, Fintype (Share i)]
  send : Bit → Seed → (i : I) → Share i

attribute [instance] Scheme.fseed Scheme.fshare

namespace Scheme
variable {I : Type} (S : Scheme I)

abbrev View (A : Set I) := (i : A) → S.Share i.val

def view (A : Set I) (s : Bit) (a : S.Seed) : S.View A :=
  fun i => S.send s a i.val

def Reads (A : Set I) :=
  ∀ s t a b, S.view A s a = S.view A t b → s = t

def Hides (A : Set I) :=
  ∀ s t (g : S.View A → ℝ), S.law.avg (fun a => g (S.view A s a)) =
    S.law.avg (fun a => g (S.view A t a))

lemma Reads.mono {S : Scheme I} {A B : Set I} (h : S.Reads A) (hab : A ⊆ B) :
    S.Reads B := by
  intro s t a b e
  exact h s t a b (funext fun i => congrFun e ⟨i.val,hab i.property⟩)

lemma Hides.anti {S : Scheme I} {A B : Set I} (h : S.Hides B) (hab : A ⊆ B) :
    S.Hides A := by
  intro s t g
  exact h s t (fun z => g fun i => z ⟨i.val,hab i.property⟩)

lemma hides_empty : S.Hides ∅ := by
  intro s t g
  have h (a : S.Seed) (u : Bit) : S.view ∅ u a = (fun i => False.elim i.property) :=
    funext fun i => False.elim i.property
  simp only [h,Law.avg_const]

end Scheme
end BitShare
end
end

/-! ## ShareDelivery -/
section
/-! An independent scheme per occurrence. The assigned bits may be arbitrarily correlated. -/
noncomputable section
open scoped Classical
namespace BitShare
namespace Law

variable {J : Type} [Fintype J] [DecidableEq J]
variable {Ω V : J → Type} [∀ j, Fintype (Ω j)] [∀ j, Fintype (V j)]

def pi (μ : ∀ j, Law (Ω j)) : Law ((j : J) → Ω j) where
  w z := ∏ j, (μ j).w (z j)
  pos z := Finset.prod_pos fun j _ => (μ j).pos _
  sum := by rw [← Fintype.prod_sum (fun j => (μ j).w)]; simp [Law.sum]

omit [∀ j, Fintype (V j)] in
lemma pi_mass (μ : ∀ j, Law (Ω j)) (f : ∀ j, Ω j → V j) (v : ∀ j, V j) :
    (pi μ).avg (fun a => if (fun j => f j (a j)) = v then 1 else 0) =
      ∏ j, (μ j).avg (fun x => if f j x = v j then 1 else 0) := by
  simp only [avg,mul_ite,mul_one,mul_zero]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_ite_zero]
  simp [funext_iff,pi]

lemma pi_avg (μ : ∀ j, Law (Ω j)) (f g : ∀ j, Ω j → V j)
    (h : ∀ j (k : V j → ℝ), (μ j).avg (fun a => k (f j a)) =
      (μ j).avg (fun a => k (g j a))) (r : ((j : J) → V j) → ℝ) :
    (pi μ).avg (fun a => r (fun j => f j (a j))) =
      (pi μ).avg (fun a => r (fun j => g j (a j))) := by
  have expand (u : ∀ j, Ω j → V j) :
      (pi μ).avg (fun a => r (fun j => u j (a j))) =
      ∑ v, ((pi μ).avg fun a => if (fun j => u j (a j)) = v then 1 else 0) * r v := by
    simp only [avg,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    simp [mul_ite,ite_mul]
  rw [expand f,expand g]
  apply Finset.sum_congr rfl
  intro v _
  rw [pi_mass,pi_mass]
  exact congrArg (· * r v) (Finset.prod_congr rfl fun j _ =>
    h j (fun x => if x = v j then 1 else 0))

end Law

namespace Scheme
variable {I J Ω : Type} [Fintype J] [DecidableEq J] [Fintype Ω]
variable (S : J → Scheme I) (μ : Law Ω) (x : Bit → Ω → J → Bit)

def deliver : Scheme I where
  Seed := Ω × ((j : J) → (S j).Seed)
  law := μ.prod (Law.pi fun j => (S j).law)
  Share i := (j : J) → (S j).Share i
  send s a i j := (S j).send (x s a.1 j) (a.2 j) i

def Compatible (A : Set I) (v w : J → Bit) :=
  ∀ j, v j = w j ∨ (S j).Hides A

lemma deliver_reads {A : Set I}
    (h : ∀ s t a b, (∀ j, (S j).Reads A → x s a j = x t b j) → s = t) :
    (deliver S μ x).Reads A := by
  intro s t a b e
  apply h s t a.1 b.1
  intro j hr
  apply hr _ _ (a.2 j) (b.2 j)
  exact funext fun i => congrFun (congrFun e i) j

lemma deliver_hides [Fintype I] {A : Set I}
    (h : ∀ s t (g : (J → Bit) → ℝ), (∀ v w, Compatible S A v w → g v = g w) →
      μ.avg (fun a => g (x s a)) = μ.avg (fun a => g (x t a))) :
    (deliver S μ x).Hides A := by
  intro s t k
  let K (v : (j : J) → (S j).View A) : ℝ := k (fun i j => v j i)
  let f (v : J → Bit) (j : J) := (S j).view A (v j)
  let g (v : J → Bit) := (Law.pi fun j => (S j).law).avg
    fun a => K (fun j => f v j (a j))
  have hg (v w : J → Bit) (hc : Compatible S A v w) : g v = g w := by
    apply Law.pi_avg _ (f v) (f w) _ K
    intro j r
    rcases hc j with he|hh
    · simp only [f,he]
    · exact hh _ _ _
  let F (r : Bit) (a : Ω × ((j : J) → (S j).Seed)) := K fun j => f (x r a.1) j (a.2 j)
  change (μ.prod (Law.pi fun j => (S j).law)).avg (F s) = (μ.prod (Law.pi fun j => (S j).law)).avg (F t)
  rw [Law.avg_prod,Law.avg_prod]
  exact h s t g hg

end Scheme
end BitShare
end
end

/-! ## ShareGates -/
section
/-! Formula gates with independent coins and overlapping sets of recipients. -/
noncomputable section
open scoped Classical
namespace BitShare

variable {J : Type} [Fintype J] [DecidableEq J]

def spike (i : J) (d : Bit) (j : J) : Bit := if i = j then d else 0

@[simp] lemma sum_spike (i : J) (d : Bit) : ∑ j, spike i d j = d := by
  simp [spike]

/-- The random vector r retains a fresh random entry even at j₀. -/
def split (j₀ : J) (s : Bit) (r : J → Bit) (j : J) :=
  r j + spike j₀ (s - ∑ k, r k) j

@[simp] lemma sum_split (j₀ : J) (s : Bit) (r : J → Bit) : ∑ j, split j₀ s r j = s := by
  simp [split,Finset.sum_add_distrib]

lemma split_shift (j₀ : J) (s t : Bit) (r : J → Bit) (j : J) :
    split j₀ t (r + spike j (t-s)) = split j₀ s r + spike j (t-s) := by
  funext i
  simp only [split,Pi.add_apply,Finset.sum_add_distrib,sum_spike]
  rw [show t - ((∑ k, r k) + (t-s)) = s - ∑ k, r k by abel]
  abel

namespace Scheme
variable {I : Type}

def replicate (I : Type) : Scheme I where
  Seed := Unit
  law := Law.unif _
  Share _ := Bit
  send s _ _ := s

lemma replicate_reads {A : Set I} (ha : A.Nonempty) : (replicate I).Reads A := by
  intro s t _ _ h
  obtain ⟨i,hi⟩ := ha
  exact congrFun h ⟨i,hi⟩

def leaf (i : I) : Scheme I where
  Seed := Unit
  law := Law.unif _
  Share _ := Bit
  send s _ j := if i = j then s else 0

lemma leaf_reads {A : Set I} {i : I} (hi : i ∈ A) : (leaf i).Reads A := by
  intro s t _ _ h
  simpa [view,leaf] using congrFun h ⟨i,hi⟩

lemma leaf_hides {A : Set I} {i : I} (hi : i ∉ A) : (leaf i).Hides A := by
  intro s t g
  apply Law.avg_congr
  intro a
  apply congrArg g
  funext j
  have h : i ≠ j.val := fun e => hi (e ▸ j.property)
  simp [view,leaf,h]

variable (S : J → Scheme I)

def anyOf : Scheme I := deliver S (Law.unif Unit) fun s _ _ => s

lemma any_reads {A : Set I} (h : ∃ j, (S j).Reads A) : (anyOf S).Reads A := by
  obtain ⟨j,hj⟩ := h
  exact deliver_reads _ _ _ fun _ _ _ _ e => e j hj

lemma any_hides [Fintype I] {A : Set I} (h : ∀ j, (S j).Hides A) : (anyOf S).Hides A := by
  apply deliver_hides
  intro s t g hg
  exact Law.avg_congr _ fun _ => hg _ _ fun j => Or.inr (h j)

def everyFrom (j₀ : J) : Scheme I := deliver S (Law.unif (J → Bit)) (split j₀)

lemma everyFrom_reads (j₀ : J) {A : Set I} (h : ∀ j, (S j).Reads A) :
    (everyFrom S j₀).Reads A := by
  apply deliver_reads
  intro s t a b e
  have he (j : J) := e j (h j)
  simpa using Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => he j)

lemma everyFrom_hides [Fintype I] (j₀ : J) {A : Set I} (h : ∃ j, (S j).Hides A) :
    (everyFrom S j₀).Hides A := by
  obtain ⟨j,hj⟩ := h
  apply deliver_hides
  intro s t g hg
  rw [← Law.unif_perm (Equiv.addRight (spike j (t-s))) (fun a => g (split j₀ t a))]
  apply Law.avg_congr
  intro a
  change g _ = g (split j₀ t (a + spike j (t-s)))
  rw [split_shift]
  apply hg
  intro k
  by_cases he : j = k
  · subst k; exact Or.inr hj
  · exact Or.inl (by simp [spike,he])

def allOf : Scheme I :=
  if h : Nonempty J then everyFrom S h.some else replicate I

lemma all_reads {A : Set I} (ha : A.Nonempty) (h : ∀ j, (S j).Reads A) : (allOf S).Reads A := by
  unfold allOf
  split
  · exact everyFrom_reads _ _ h
  · exact replicate_reads ha

lemma all_hides [Fintype I] {A : Set I} (h : ∃ j, (S j).Hides A) : (allOf S).Hides A := by
  have hn : Nonempty J := h.nonempty
  rw [allOf,dite_eq_left hn]
  exact everyFrom_hides _ _ h

end Scheme
end BitShare
end
end

/-! ## ShareThreshold -/
section
/-! Thresholds by recursively halving a set of signals, also used for negative literals
in the middle layer. There is no assumption of disjoint signal holders. -/
noncomputable section
open scoped Classical
namespace BitShare.Scheme
variable {I J : Type} [Fintype I]
variable {A : Set I}

def Works (S : Scheme I) (A : Set I) (p : Prop) :=
  (p → S.Reads A) ∧ (¬ p → S.Hides A)

omit [Fintype I] in
lemma Works.congr {S : Scheme I} {p q : Prop} (h : S.Works A p) (hp : p ↔ q) :
    S.Works A q := propext hp ▸ h

omit [Fintype I] in
lemma works_leaf (i : I) : (leaf i).Works A (i ∈ A) := ⟨leaf_reads,leaf_hides⟩

lemma works_any [Fintype J] [DecidableEq J] {S : J → Scheme I} {p : J → Prop}
    (h : ∀ j, (S j).Works A (p j)) : (anyOf S).Works A (∃ j, p j) := by
  constructor
  · rintro ⟨j,hj⟩
    exact any_reads _ ⟨j,(h j).1 hj⟩
  · intro hg
    exact any_hides _ fun j => (h j).2 fun hj => hg ⟨j,hj⟩

lemma works_all [Fintype J] [DecidableEq J] {S : J → Scheme I} {p : J → Prop}
    (ha : A.Nonempty) (h : ∀ j, (S j).Works A (p j)) :
    (allOf S).Works A (∀ j, p j) := by
  constructor
  · intro hp
    exact all_reads _ ha fun j => (h j).1 (hp j)
  · intro hp
    obtain ⟨j,hj⟩ := not_forall.mp hp
    exact all_hides _ ⟨j,(h j).2 hj⟩

def meet (S T : Scheme I) := allOf (fun b : Bool => if b then S else T)

lemma works_meet {S T : Scheme I} {p q : Prop} (ha : A.Nonempty)
    (hs : S.Works A p) (ht : T.Works A q) : (meet S T).Works A (p ∧ q) := by
  have h (b : Bool) : (if b then S else T).Works A (if b then p else q) := by
    cases b
    · exact ht
    · exact hs
  exact (works_all ha h).congr (by simp [and_comm])

def never (I : Type) := anyOf (fun _ : Empty => replicate I)

lemma never_hides : (never I).Hides A := any_hides _ fun j => j.elim

def half (s : Finset J) : Finset J :=
  (Finset.exists_subset_card_eq (s:=s) (Nat.div_le_self s.card 2)).choose

lemma half_sub (s : Finset J) : half s ⊆ s :=
  (Finset.exists_subset_card_eq (s:=s) (Nat.div_le_self s.card 2)).choose_spec.1

lemma half_card (s : Finset J) : (half s).card = s.card / 2 :=
  (Finset.exists_subset_card_eq (s:=s) (Nat.div_le_self s.card 2)).choose_spec.2

def threshAux [DecidableEq J] (S : J → Scheme I) : ℕ → Finset J → ℕ → Scheme I
  | 0,s,k => if k = 0 then replicate I else
      if k = 1 then anyOf (fun j : s => S j.val) else never I
  | n+1,s,k => anyOf fun a : Fin (k+1) =>
      meet (threshAux S n (half s) a.val) (threshAux S n (s \ half s) (k-a.val))

lemma threshAux_works [DecidableEq J] {S : J → Scheme I} (ha : A.Nonempty) (U : Finset J)
    (h : ∀ j, (S j).Works A (j ∈ U)) (n : ℕ) (s : Finset J) (k : ℕ) (hs : s.card ≤ 2^n) :
    (threshAux S n s k).Works A (k ≤ (U ∩ s).card) := by
  induction n generalizing s k with
  | zero =>
    rw [threshAux]
    split
    · rename_i hk
      exact ⟨fun _ => replicate_reads ha,fun hh => False.elim (hh (by omega))⟩
    · rename_i hk
      split
      · rename_i hk'
        subst k
        refine (works_any (fun j : s => h j.val)).congr ?_
        rw [Finset.one_le_card]
        simp [Finset.Nonempty,and_comm]
      · rename_i hk'
        have hle : (U ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
        simp only [pow_zero] at hs
        exact ⟨fun hh => False.elim (by omega), fun _ => never_hides⟩
  | succ n ih =>
    have hsum : (U ∩ (s \ half s)).card + (U ∩ half s).card = (U ∩ s).card := by
      rw [← Finset.inter_sdiff_assoc]
      have eq : (U ∩ s) ∩ half s = U ∩ half s := by
        rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (half_sub s)]
      rw [← eq,Finset.card_sdiff_add_card_inter]
    rw [pow_succ] at hs
    have h₁ : (half s).card ≤ 2^n := by rw [half_card]; omega
    have h₂ : (s \ half s).card ≤ 2^n := by
      rw [Finset.card_sdiff_of_subset (half_sub s),half_card]
      omega
    rw [threshAux]
    refine (works_any (fun a : Fin (k+1) =>
      works_meet ha (ih _ a.val h₁) (ih _ (k-a.val) h₂))).congr ?_
    constructor
    · rintro ⟨a,hl,hr⟩
      omega
    · intro hle
      refine ⟨⟨k - (U ∩ (s \ half s)).card,by omega⟩,?_⟩
      dsimp
      omega

def threshold [DecidableEq J] (S : J → Scheme I) (s : Finset J) (k : ℕ) :=
  threshAux S (Nat.clog 2 s.card) s k

lemma threshold_works [DecidableEq J] {S : J → Scheme I} (ha : A.Nonempty) (U : Finset J)
    (h : ∀ j, (S j).Works A (j ∈ U)) (s : Finset J) (k : ℕ) :
    (threshold S s k).Works A (k ≤ (U ∩ s).card) :=
  threshAux_works ha U h _ _ _ (Nat.le_pow_clog (by decide) _)

end BitShare.Scheme
end
end

/-! ## ShareTerminal -/
section
/-! Terminal sharing with one pad per distinct forbidden left projection
and one column per distinct positive right projection. -/
noncomputable section
open scoped Classical
namespace BitShare.Scheme

variable {I : Type} [Fintype I]

structure Task (I : Type) where
  P : Set (Set I)
  F : Set (Set I)
  nonempty : ∀ A ∈ P, A.Nonempty
  sep : ∀ A ∈ P, ∀ B ∈ F, ¬ A ⊆ B

def Solves (S : Scheme I) (T : Task I) :=
  (∀ A ∈ T.P, S.Reads A) ∧ (∀ B ∈ T.F, S.Hides B)

namespace Task

variable (T : Task I) (L : Set I)

abbrev Rows := (fun F => F ∩ L) '' T.F
abbrev Cols := (fun P => P \ L) '' T.P

def usePad (d : T.Rows L) (e : T.Cols L) :=
  ¬ ∃ A ∈ T.P, A \ L = e.val ∧ A ∩ L ⊆ d.val

def mask (r : T.Rows L → Bit) (e : T.Cols L) : Bit :=
  ∑ d, if T.usePad L d e then r d else 0

def message (s : Bit) (r : T.Rows L → Bit) : T.Rows L ⊕ T.Cols L → Bit :=
  Sum.elim r (fun e => s - T.mask L r e)

def padHolder (H : Set I) := anyOf fun i : H => leaf i.val

def column (H : Set I) := allOf fun i : H => leaf i.val

lemma padHolder_reads {H A : Set I} (i : I) (hi : i ∈ H) (ha : i ∈ A) :
    (padHolder H).Reads A := any_reads _ ⟨⟨i,hi⟩,leaf_reads ha⟩

lemma padHolder_hides {H A : Set I} (h : ∀ i ∈ H, i ∉ A) :
    (padHolder H).Hides A :=
  any_hides _ fun i => leaf_hides (h i i.property)

lemma column_reads {H A : Set I} (h : H ⊆ A) (ha : A.Nonempty) :
    (column H).Reads A :=
  all_reads _ ha fun i => leaf_reads (h i.property)

lemma column_hides {H A : Set I} (h : ¬ H ⊆ A) :
    (column H).Hides A := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  exact all_hides _ ⟨⟨i,hi⟩,leaf_hides hi'⟩

def receiver : T.Rows L ⊕ T.Cols L → Scheme I :=
  Sum.elim (fun d => padHolder (L \ d.val))
    (fun e => column e.val)

def terminal := deliver (T.receiver L) (Law.unif _) (T.message L)

theorem terminal_reads {A : Set I} (ha : A ∈ T.P) : (T.terminal L).Reads A := by
  apply deliver_reads
  intro s t a b h
  let e : T.Cols L := ⟨A \ L, A,ha,rfl⟩
  have hr : (T.receiver L (.inr e)).Reads A := by
    exact column_reads (H:=e.val) (fun _ hi => hi.1) (T.nonempty A ha)
  have hm : T.mask L a e = T.mask L b e := by
    refine Finset.sum_congr rfl ?_
    intro d _
    split
    · rename_i hd
      have hn : ¬ A ∩ L ⊆ d.val := fun hh => hd ⟨A,ha,rfl,hh⟩
      obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
      exact h (.inl d) (padHolder_reads i ⟨hi.2,hi'⟩ hi.1)
    · rfl
  have he : s - T.mask L a e = t - T.mask L b e := h (.inr e) hr
  rw [hm] at he
  exact sub_left_inj.mp he

theorem terminal_hides {B : Set I} (hb : B ∈ T.F) : (T.terminal L).Hides B := by
  apply deliver_hides
  intro s t g hg
  let d : T.Rows L := ⟨B ∩ L,B,hb,rfl⟩
  rw [← Law.unif_perm (Equiv.addRight (spike d (t-s))) (fun x => g (T.message L t x))]
  apply Law.avg_congr
  intro a
  apply hg
  rintro (j|e)
  · by_cases hj : d = j
    · subst j
      right
      exact padHolder_hides (H:=L \ d.val) fun _ hi hb => hi.2 ⟨hb,hi.1⟩
    · left
      change a j = (a + spike d (t-s)) j
      simp [spike,hj]
  · by_cases he : e.val ⊆ B
    · left
      have hu : T.usePad L d e := by
        rintro ⟨A,ha,he',hsub⟩
        apply T.sep A ha B hb
        intro i hi
        by_cases hil : i ∈ L
        · exact (hsub ⟨hi,hil⟩).1
        · exact he (he' ▸ (show i ∈ A \ L from ⟨hi,hil⟩))
      have hm : T.mask L (a + spike d (t-s)) e = T.mask L a e + (t-s) := by
        have hd (i : T.Rows L) :
            (if T.usePad L i e then (a + spike d (t-s)) i else 0) =
            (if T.usePad L i e then a i else 0) + spike d (t-s) i := by
          by_cases h : d = i
          · subst i; simp [hu]
          · simp [spike,h]
        simp only [mask,hd,Finset.sum_add_distrib,sum_spike]
      change s - T.mask L a e = t - T.mask L (a + spike d (t-s)) e
      rw [hm]
      abel
    · right
      exact column_hides he

theorem terminal_solves : (T.terminal L).Solves T :=
  ⟨fun _ => T.terminal_reads L,fun _ => T.terminal_hides L⟩

end Task
end BitShare.Scheme
end
end

/-! ## RateScheme -/
section
/-! A concrete cost for a finite scheme. Recording the seed cost controls
the minimum mass even if distinct seeds give the same joint view. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I J Ω : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype Ω]
variable {C D : ℝ} {S : Scheme I}

def Fits (S : Scheme I) (C : ℝ) :=
  ∀ a : S.Seed, 1 + (∑ i, lg (Fintype.card (S.Share i))) - lg (S.law.w a) ≤ C

theorem Fits.mono (h : Fits S C) (hC : C ≤ D) : Fits S D :=
  fun a => (h a).trans hC

omit [Fintype I] in
theorem seed_nonempty (S : Scheme I) : Nonempty S.Seed := by
  by_contra hn
  let : IsEmpty S.Seed := not_nonempty_iff.mp hn
  have h := S.law.sum
  simp at h

omit [Fintype I] in
theorem share_pos (S : Scheme I) (i : I) : 0 < Fintype.card (S.Share i) :=
  Fintype.card_pos_iff.mpr ⟨S.send 0 (seed_nonempty S).some i⟩

omit [DecidableEq J] in
theorem lg_prod (f : J → ℕ) (hp : ∀ j, 0 < f j) :
    lg (∏ j, f j : ℕ) = ∑ j, lg (f j) := by
  rw [Nat.cast_prod]
  exact Real.logb_prod _ _ (fun j _ => by exact_mod_cast (hp j).ne')

theorem fits_deliver (S : J → Scheme I) (μ : Law Ω) (x : Bit → Ω → J → Bit)
    {C : J → ℝ} {D : ℝ} (h : ∀ j, Fits (S j) (C j)) (hd : ∀ a, -lg (μ.w a) ≤ D) :
    Fits (Scheme.deliver S μ x) (1 + D + ∑ j, C j) := by
  rintro ⟨a,b⟩
  change 1 + (∑ i, lg (Fintype.card ((j : J) → (S j).Share i))) -
    lg (μ.w a * ∏ j, (S j).law.w (b j)) ≤ _
  have hc (i : I) : lg (Fintype.card ((j : J) → (S j).Share i)) =
      ∑ j, lg (Fintype.card ((S j).Share i)) := by
    rw [Fintype.card_pi]
    exact lg_prod _ (fun j => share_pos (S j) i)
  have hw : lg (μ.w a * ∏ j, (S j).law.w (b j)) =
      lg (μ.w a) + ∑ j, lg ((S j).law.w (b j)) := by
    unfold lg
    rw [Real.logb_mul (μ.pos a).ne' (prod_ne_zero_iff.mpr fun j _ => ((S j).law.pos _).ne'),
      Real.logb_prod _ _ (fun j _ => ((S j).law.pos _).ne')]
  simp_rw [hc,hw]
  rw [sum_comm]
  have hsum := sum_le_sum (s := univ) (fun j _ => h j (b j))
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
  linarith only [hsum,hd a,Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

theorem unif_cost [Nonempty Ω] (a : Ω) :
    -lg ((Law.unif Ω).w a) = lg (Fintype.card Ω) := by
  simp [Law.unif,lg,Real.logb_inv]

theorem bits_cost (a : J → Bit) : -lg ((Law.unif _).w a) = Fintype.card J := by
  rw [unif_cost,Fintype.card_fun,ZMod.card]
  push_cast
  exact lg_pow_two _

theorem fits_any (T : J → Scheme I) {B : J → ℝ} (h : ∀ j, Fits (T j) (B j)) :
    Fits (Scheme.anyOf T) (1 + ∑ j, B j) := by
  have hu : ∀ a, -lg ((Law.unif Unit).w a) ≤ 0 := by
    intro a
    rw [unif_cost,Fintype.card_unit,Nat.cast_one,lg_one]
  exact (fits_deliver T _ _ h hu).mono (by linarith)

theorem fits_every (T : J → Scheme I) (j₀ : J) {B : J → ℝ} (h : ∀ j, Fits (T j) (B j)) :
    Fits (Scheme.everyFrom T j₀) (1 + (Fintype.card J:ℝ) + ∑ j, B j) :=
  fits_deliver T _ _ h (fun a => (bits_cost a).le)

theorem fits_replicate (I : Type) [Fintype I] :
    Fits (Scheme.replicate I) (1+(Fintype.card I:ℝ)) := by
  intro a
  simp [Scheme.replicate,Bit,ZMod.card,Law.unif]

theorem fits_leaf (i : I) : Fits (Scheme.leaf i) (1+(Fintype.card I:ℝ)) := by
  intro a
  simp [Scheme.leaf,Bit,ZMod.card,Law.unif]

theorem fits_all (T : J → Scheme I) {B : J → ℝ} (h : ∀ j, Fits (T j) (B j)) :
    Fits (Scheme.allOf T) (1+(Fintype.card I:ℝ) + Fintype.card J + ∑ j, B j) := by
  unfold Scheme.allOf
  split
  · rename_i hj
    exact (fits_every T hj.some h).mono (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])
  · rename_i hj
    let : IsEmpty J := not_nonempty_iff.mp hj
    simpa using fits_replicate I

end
end BitShare.Rate
end

/-! ## RateTerminal -/
section
/-! Polynomial cost of the concrete terminal sharing, and padded lengths. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem fits_pad (H : Set I) :
    Fits (Scheme.Task.padHolder H) ((Fintype.card I+2:ℝ)^2) := by
  apply (fits_any (fun i : H => Scheme.leaf i.val) (fun i => fits_leaf i.val)).mono
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card H:ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_le_of_injective (fun i : H => i.val) Subtype.val_injective
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem fits_column (H : Set I) :
    Fits (Scheme.Task.column H) ((Fintype.card I+2:ℝ)^2) := by
  apply (fits_all (fun i : H => Scheme.leaf i.val) (fun i => fits_leaf i.val)).mono
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card H:ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_le_of_injective (fun i : H => i.val) Subtype.val_injective
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem fits_terminal (T : Scheme.Task I) (L : Set I) :
    Fits (T.terminal L) ((Fintype.card I+3:ℝ)^2 *
        (1+Fintype.card (T.Rows L)+Fintype.card (T.Cols L))) := by
  have h (j : T.Rows L ⊕ T.Cols L) :
      Fits (T.receiver L j) ((Fintype.card I+2:ℝ)^2) := by
    cases j with
    | inl a => exact fits_pad (L \ a.val)
    | inr b => exact fits_column b.val
  apply (fits_deliver (T.receiver L) (Law.unif _) (T.message L) h
    (fun a => (bits_cost a).le)).mono
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Nat.cast_add]
  have h₁ : 0 ≤ (Fintype.card I:ℝ) * Fintype.card (T.Rows L) := by positivity
  have h₂ : 0 ≤ (Fintype.card I:ℝ) * Fintype.card (T.Cols L) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I),
    Nat.cast_nonneg (α := ℝ) (Fintype.card (T.Rows L)),
    Nat.cast_nonneg (α := ℝ) (Fintype.card (T.Cols L))]

theorem terminal_bound (T : Scheme.Task I) (L : Set I) :
    ∃ S : Scheme I, S.Solves T ∧ Fits S ((Fintype.card I+3:ℝ)^2 *
        (1+Fintype.card (T.Rows L)+Fintype.card (T.Cols L))) :=
  ⟨T.terminal L,T.terminal_solves L,fits_terminal T L⟩

def padded (S : Scheme I) := ∑ i, ⌈lg (Fintype.card (S.Share i))⌉₊

variable {S : Scheme I} {C : ℝ}

theorem Fits.padded_seed (h : Fits S C) (a : S.Seed) :
    1 + (padded S:ℝ) - lg (S.law.w a) ≤ C + Fintype.card I := by
  have hu := sum_le_sum (s := univ)
    (fun i _ => (Nat.ceil_lt_add_one (lg_nat (share_pos S i))).le)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  rw [padded,Nat.cast_sum]
  linarith only [hu,h a]

theorem Fits.padded_le (h : Fits S C) : (padded S:ℝ) ≤ C + Fintype.card I := by
  let a := (seed_nonempty S).some
  have ha : S.law.w a ≤ 1 :=
    (single_le_sum (f := S.law.w) (fun i _ => (S.law.pos i).le) (mem_univ a)).trans_eq S.law.sum
  linarith only [h.padded_seed a,lg_mono (S.law.pos a) ha,lg_one]

/-- Joint mass at one secret and complete share vector. -/
def joint (S : Scheme I) (s : Bit) (v : (i : I) → S.Share i) : ℝ :=
  (∑ a : S.Seed, if S.send s a = v then S.law.w a else 0) / 2

theorem Fits.padded_joint (h : Fits S C) (s : Bit) (v : (i : I) → S.Share i)
    (hv : 0 < joint S s v) : 1 + (padded S:ℝ) - lg (joint S s v) ≤ 1 + C + Fintype.card I := by
  have he : ∃ a, S.send s a = v := by
    by_contra! hab
    simp [joint,hab] at hv
  obtain ⟨a,ha⟩ := he
  have hl : S.law.w a / 2 ≤ joint S s v := by
    unfold joint
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ = (if S.send s a = v then S.law.w a else 0) := by simp [ha]
      _ ≤ _ := single_le_sum (f := fun b => if S.send s b = v then S.law.w b else 0)
          (fun b _ => ite_nonneg (S.law.pos b).le le_rfl) (mem_univ a)
  have hm := lg_mono (div_pos (S.law.pos a) (by norm_num)) hl
  rw [lg, Real.logb_div (S.law.pos a).ne' (by norm_num),← lg,← lg,lg2] at hm
  linarith only [h.padded_seed a,hm]

end
end BitShare.Rate
end

/-! ## RateTree -/
section
/-! Integer branching factors and the cost recurrence. A node can adapt
to the entire preceding branch. Its orientation and menu of split covers
are chosen before the source and observer profiles. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {b p n t z : ℕ}

namespace Profile
variable (P : Profile b t z p)

def candidates := ∏ i, (P.piece i).m
def completions := ∏ i, ((P.piece i).d - cut (P.piece i).a).choose
    ((P.piece i).a - cut (P.piece i).a)

theorem candidates_pos : 0 < P.candidates := prod_pos fun i _ => (P.piece i).pos

theorem completions_pos : 0 < P.completions :=
  prod_pos fun i _ => Nat.choose_pos (Nat.sub_le_sub_right
    ((P.piece i).miss.trans (P.piece i).cap) _)

theorem lg_candidates : lg P.candidates = P.colors :=
  lg_prod _ (fun i => (P.piece i).pos)

theorem lg_completions : lg P.completions = P.retained :=
  lg_prod _ (fun i => Nat.choose_pos (Nat.sub_le_sub_right
    ((P.piece i).miss.trans (P.piece i).cap) _))

end Profile

theorem lg_times {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    lg (u*v:ℕ) = lg u + lg v := by
  rw [Nat.cast_mul,lg,Real.logb_mul (by positivity) (by positivity)]

namespace Plan
variable (D : Plan b) {x : Fin (b+1)} (P : D.Choices p x)

def branches := (D.split x).m * P.candidates
def columns := if D.rev then P.completions else (D.split x).l.choose (D.split x).y
def rows := if D.rev then (D.split x).l.choose (D.split x).y else P.completions

theorem branches_pos : 0 < D.branches P := Nat.mul_pos (D.split x).pos P.candidates_pos

theorem columns_pos : 0 < D.columns P := by
  unfold columns
  split
  · exact P.completions_pos
  · exact Nat.choose_pos (D.split x).low

theorem rows_pos : 0 < D.rows P := by
  unfold rows
  split
  · exact Nat.choose_pos (D.split x).low
  · exact P.completions_pos

theorem lg_branches : lg (D.branches P) = D.common P := by
  rw [branches,lg_times (D.split x).pos P.candidates_pos,P.lg_candidates]
  rfl

theorem lg_columns : lg (D.columns P) = D.right P := by
  unfold columns right
  split
  · exact P.lg_completions
  · rfl

theorem lg_rows : lg (D.rows P) = D.left P := by
  unfold rows left
  split
  · rfl
  · exact P.lg_completions

theorem branch_cap : lg (D.branches P) ≤ cap b p := by
  rw [D.lg_branches]
  exact (le_add_of_nonneg_right (D.split x).low_pos).trans ((D.split x).bounds P).1

end Plan

inductive Tree (b p : ℕ) : ℕ → Type
| leaf : Tree b p 0
| node {n : ℕ} (D : Plan b)
    (next : ∀ (x : Fin (b+1)), D.Choices p x → Tree b p n) : Tree b p (n+1)

/-- The continuation with the largest cost may be chosen independently
at each node. Q covers auxiliary work per block and Z the terminal work
per list entry. The early case also allows a partially processed block. -/
inductive Charge (Q Z : ℝ) : {n : ℕ} → Tree b p n → ℕ → ℕ → ℝ → Prop
| leaf {R F : ℕ} {C : ℝ} (hc : 0 < C)
    (h : C ≤ Z*(1+R+F)) : Charge Q Z Tree.leaf R F C
| stop {n : ℕ} {D : Plan b} {next : ∀ x, D.Choices p x → Tree b p n}
    {R F k : ℕ} {C : ℝ} (hc : 0 < C) (hk : 0 < k) (hk' : lg k ≤ cap b p)
    (h : C ≤ Q*k*(Z*(1+R+F))) : Charge Q Z (.node D next) R F C
| step {n : ℕ} {D : Plan b} {next : ∀ x, D.Choices p x → Tree b p n}
    {R F : ℕ} {C c : ℝ} (x : Fin (b+1)) (P : D.Choices p x)
    (sub : Charge Q Z (next x P) (R * D.columns P) (F * D.rows P) c)
    (hc : 0 < C) (h : C ≤ Q*(D.branches P)*c) : Charge Q Z (.node D next) R F C

variable {Q Z C : ℝ} {R F : ℕ} {T : Tree b p n}

theorem Charge.pos (h : Charge Q Z T R F C) : 0 < C := by cases h <;> assumption

theorem terminal_charge {I : Type} [Fintype I] (A : Scheme.Task I) (L : Set I)
    (hr : Fintype.card (A.Cols L) ≤ R) (hf : Fintype.card (A.Rows L) ≤ F) (Q : ℝ) :
    ∃ (S : Scheme I) (C : ℝ), S.Solves A ∧ Fits S C ∧
      Charge Q ((Fintype.card I+3:ℝ)^2) (Tree.leaf (b := b) (p := p)) R F C := by
  obtain ⟨S,hs,hc⟩ := terminal_bound A L
  refine ⟨S,_,hs,hc,.leaf (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have h₁ : (Fintype.card (A.Cols L):ℝ) ≤ R := by exact_mod_cast hr
  have h₂ : (Fintype.card (A.Rows L):ℝ) ≤ F := by exact_mod_cast hf
  linarith

end
end BitShare.Rate
end

/-! ## RateAccum -/
section
/-! Backward induction bounds every branch of the adaptive tree, even
when a threshold ends the branch before all blocks are visited. -/
namespace BitShare.Rate
noncomputable section

variable {b p n j R F : ℕ} {Q Z U V L W : ℝ}

theorem lg_mul {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    lg (a*d) = lg a + lg d := Real.logb_mul ha.ne' hd.ne'

theorem leaf_cost (hz : 0 < Z) (hR : 0 < R) (hF : 0 < F)
    (hr : lg R ≤ W) (hf : lg F ≤ W) :
    lg (Z*(1+R+F)) ≤ lg Z + 2 + W := by
  rw [lg_mul hz (by positivity)]
  have h₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have h₂ : 1 ≤ (F:ℝ) := by exact_mod_cast hF
  have h₃ : lg 4 = 2 := by
    have h := lg_pow_two 2
    norm_num at h
    exact h
  rcases le_total (R:ℝ) F with h|h
  · have hu := lg_mono (by positivity) (show (1+(R:ℝ)+F) ≤ 4*F by linarith)
    rw [lg_mul (by norm_num) (by positivity),h₃] at hu
    linarith
  · have hu := lg_mono (by positivity) (show (1+(R:ℝ)+F) ≤ 4*R by linarith)
    rw [lg_mul (by norm_num) (by positivity),h₃] at hu
    linarith

theorem energy_le (hL : 0 ≤ L) (h : energy U V + (j:ℝ)*(2*cap b p ^ 2) ≤ L^2) :
    U ≤ L ∧ V ≤ L := by
  have he : energy U V ≤ L^2 :=
    (le_add_of_nonneg_right (by positivity)).trans h
  unfold energy at he
  have hx : max U 0 ≤ L := by nlinarith [sq_nonneg (max V 0)]
  have hy : max V 0 ≤ L := by nlinarith [sq_nonneg (max U 0)]
  exact ⟨(le_max_left _ _).trans hx,(le_max_left _ _).trans hy⟩

theorem accumulated (hb : b = 200*n) (hq : 1 ≤ Q) (hz : 0 < Z) (hL : 0 ≤ L)
    (h : energy U V + (j:ℝ)*(2*cap b p ^ 2) ≤ L^2) :
    ∃ T : Tree b p j, ∀ (R F : ℕ) (W C : ℝ), 0 < R → 0 < F →
      lg R ≤ W+U → lg F ≤ W+V → Charge Q Z T R F C →
      lg C ≤ lg Z + 2 + W + j*(lg Q + budget b p) + L + cap b p := by
  have hq' : 0 < Q := by linarith
  have hq'' : 0 ≤ lg Q := Real.logb_nonneg (by norm_num) hq
  induction j generalizing U V with
  | zero =>
    refine ⟨.leaf,?_⟩
    intro R F W C hR hF hr hf cost
    obtain ⟨hu,hv⟩ := energy_le hL h
    have h₀ := leaf_cost hz hR hF (show lg R ≤ W+L by linarith) (by linarith)
    cases cost with
    | leaf hc step =>
      rw [Nat.cast_zero,zero_mul]
      linarith only [lg_mono hc step,h₀,cap_nonneg b p]
  | succ j ih =>
    obtain ⟨D,hD⟩ := choose_plan hb U V
    have he (x : Fin (b+1)) (P : D.Choices p x) :
        energy (U+D.u P) (V+D.v P) + (j:ℝ)*(2*cap b p ^ 2) ≤ L^2 := by
      push_cast at h
      linarith only [h,hD p x P]
    choose next hn using (fun x P => ih (he x P))
    refine ⟨.node D next,?_⟩
    intro R F W C hR hF hr hf cost
    rw [Nat.cast_succ]
    cases cost with
    | @stop _ _ _ _ _ k _ hc hk hk' stop =>
      obtain ⟨hu,hv⟩ := energy_le hL h
      have h₀ := leaf_cost hz hR hF (show lg R ≤ W+L by linarith) (by linarith)
      have ht := lg_mono hc stop
      rw [lg_mul (by positivity) (by positivity),lg_mul hq' (by positivity)] at ht
      have h₁ : 0 ≤ (j:ℝ)*(lg Q + budget b p) :=
        mul_nonneg (by positivity) (add_nonneg hq'' (budget_nonneg _ _))
      linarith only [ht,h₀,hk',h₁,budget_nonneg b p]
    | step x P sub hc step =>
      have hr' : lg (R * D.columns P : ℕ) ≤ W + budget b p - D.common P + (U+D.u P) := by
        rw [lg_times hR (D.columns_pos P),D.lg_columns,Plan.u]
        linarith only [hr]
      have hf' : lg (F * D.rows P : ℕ) ≤ W + budget b p - D.common P + (V+D.v P) := by
        rw [lg_times hF (D.rows_pos P),D.lg_rows,Plan.v]
        linarith only [hf]
      have hx := hn x P _ _ _ _ (Nat.mul_pos hR (D.columns_pos P))
        (Nat.mul_pos hF (D.rows_pos P)) hr' hf' sub
      have ht := lg_mono hc step
      have hp : (0:ℝ) < D.branches P := by exact_mod_cast D.branches_pos P
      rw [lg_mul (mul_pos hq' hp) sub.pos,lg_mul hq' hp,D.lg_branches] at ht
      linarith only [ht,hx]

theorem balanced_tree (hb : b = 200*n) (p k : ℕ) (hq : 1 ≤ Q) (hz : 0 < Z) :
    ∃ T : Tree b p (k^2), ∀ C, Charge Q Z T 1 1 C →
      lg C ≤ lg Z + 2 + (k:ℝ)^2 * (lg Q + budget b p) + (2*k+1)*cap b p := by
  have hp := cap_nonneg b p
  have h : energy 0 0 + ((k^2:ℕ):ℝ)*(2*cap b p ^ 2) ≤ (2*k*cap b p)^2 := by
    simp only [energy,max_self,Nat.cast_pow]
    nlinarith [sq_nonneg ((k:ℝ)*cap b p)]
  obtain ⟨T,hT⟩ := accumulated hb hq hz (by positivity) h
  refine ⟨T,?_⟩
  intro C hC
  have hh := hT 1 1 0 C (by decide) (by decide) (by simp) (by simp) hC
  push_cast at hh
  linarith only [hh]

end
end BitShare.Rate
end

/-! ## RatePadding -/
section
/-! A concrete choice of padded sizes. There are k² blocks of 200 k⁶
positions, each with room for 200 k³ pieces of length at most k³. -/
namespace BitShare.Rate
noncomputable section

def block (k : ℕ) := 200*k^6
def pieces (k : ℕ) := 200*k^3
def total (k : ℕ) := 200*k^8
def terminalFactor (k : ℕ) := ((total k:ℝ)+3)^2

theorem block_total (k : ℕ) : block k * k^2 = total k := by
  unfold block total
  ring

theorem block_pieces (k : ℕ) : pieces k * k^3 = block k := by
  unfold block pieces
  ring

variable {k : ℕ} {Q D : ℝ}

theorem lg_small (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (hb : a ≤ 1024*(k:ℝ)^8) : lg a ≤ 18*k := by
  have h₁ : lg k ≤ k := (lg_mono (by positivity)
    (show (k:ℝ) ≤ 2^k by exact_mod_cast (@Nat.lt_two_pow_self k).le)).trans_eq (lg_pow_two k)
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := lg_mono ha hb
  rw [show (1024:ℝ) = 2^10 by norm_num,lg_mul (by positivity) (by positivity),lg_pow_two,
    show lg ((k:ℝ)^8) = (8:ℕ)*lg k by exact Real.logb_pow _ _ _] at h
  push_cast at h
  linarith

theorem loss_block (hk : 0 < k) : loss (block k) (pieces k) ≤ 13000*(k:ℝ)^4 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (1:ℝ) ≤ (k:ℝ)^8 := one_le_pow₀ hk'
  have h₂ : (block k:ℝ) ≤ 200*(k:ℝ)^8 := by
    unfold block
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk' (by decide : 6 ≤ 8)) (by norm_num)
  have h₃ := lg_small hk (a := (block k:ℝ)+2) (by positivity) (by linarith)
  have h₄ := lg_small hk (a := (block k:ℝ)+1) (by positivity) (by linarith)
  have h₅ := lg_small hk (a := 4*(block k:ℝ)+1) (by positivity) (by linarith)
  have h₆ : 4 + overhead (block k) ≤ 60*k := by unfold overhead; linarith
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 200*(k:ℝ)^3 by positivity)
  have h₈ : (k:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast Nat.le_pow (a := k) (by decide : 0 < 4)
  unfold loss profLoss pieces
  push_cast
  linarith only [hk',h₃,h₇,h₈]

theorem factor_lg (hk : 0 < k) : lg (terminalFactor k) ≤ 36*k := by
  have h₁ : (1:ℝ) ≤ (k:ℝ)^8 := one_le_pow₀ (by exact_mod_cast hk)
  have h₂ := lg_small hk (a := (total k:ℝ)+3) (by positivity) (by
    unfold total
    push_cast
    linarith)
  rw [terminalFactor,lg,Real.logb_pow,← lg]
  push_cast
  linarith

theorem block_budget (hk : 0 < k) (hd : 0 ≤ D) (hq : lg Q ≤ D*(k:ℝ)^4) :
    lg (terminalFactor k) + 2 +
        (k:ℝ)^2 * (lg Q + budget (block k) (pieces k)) +
        (2*k+1)*cap (block k) (pieces k) ≤
    0.464*total k + (60000+D)*(k:ℝ)^7 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (k:ℝ) ≤ (k:ℝ)^7 := by exact_mod_cast Nat.le_pow (a := k) (by decide : 0 < 7)
  have h₂ := pow_le_pow_right₀ hk' (by decide : 4 ≤ 6)
  have h₃ := pow_le_pow_right₀ hk' (by decide : 6 ≤ 7)
  have h₄ : cap (block k) (pieces k) ≤ 13600*(k:ℝ)^6 := by
    have h := loss_block hk
    rw [cap,show (block k:ℝ) = 200*k^6 by simp [block]]
    linarith only [h,h₂]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*(k:ℝ)+1 by positivity)
  have h₆ : lg Q + budget (block k) (pieces k) ≤
      0.464*(200*(k:ℝ)^6) + (13000+D)*(k:ℝ)^4 := by
    rw [budget,show (block k:ℝ) = 200*k^6 by simp [block]]
    linarith only [hq,loss_block hk]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ (k:ℝ)^2 by positivity)
  rw [show (total k:ℝ) = 200*k^8 by simp [total]]
  linarith only [h₁,hk',h₃,h₅,h₇,factor_lg hk,mul_le_mul_of_nonneg_left h₃ hd]

theorem padded_tree (hk : 0 < k) (hd : 0 ≤ D) (hq : 1 ≤ Q) (hQ : lg Q ≤ D*(k:ℝ)^4) :
    ∃ T : Tree (block k) (pieces k) (k^2), ∀ C, Charge Q (terminalFactor k) T 1 1 C →
      lg C ≤ 0.464*total k + (60000+D)*(k:ℝ)^7 := by
  obtain ⟨T,hT⟩ := balanced_tree (show block k = 200*k^6 by rfl) (pieces k) k hq
    (show 0 < terminalFactor k by unfold terminalFactor; positivity)
  exact ⟨T,fun C hc => (hT C hc).trans (block_budget hk hd hQ)⟩

end
end BitShare.Rate
end

/-! ## RateLimit -/
section
/-! Uniform conversion from padded sizes to arbitrary player counts.
The bound also allows one extra bit per player for alphabet rounding. -/
namespace BitShare.Rate
open Filter
noncomputable section

variable {n k : ℕ} {D ε C : ℝ}

theorem choose_size {m : ℕ} (hn : total (m+1) < n) :
    ∃ k, m+1 < k ∧ n ≤ total k ∧ total (k-1) < n := by
  have hex : ∃ k, n ≤ total k :=
    ⟨n,(Nat.le_pow (a := n) (by decide : 0 < 8)).trans (by unfold total; omega)⟩
  let k := Nat.find hex
  have hp : n ≤ total k := Nat.find_spec hex
  have h : m+1 < k := by
    by_contra! hc
    have h₁ := Nat.pow_le_pow_left hc 8
    unfold total at hn hp
    omega
  exact ⟨k,h,hp,lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))⟩

theorem spacing (hk : 2 ≤ k) (hn : total (k-1) < n) :
    (total k:ℝ) ≤ n + 1600*(k:ℝ)^7 ∧ (k:ℝ)^8 ≤ 2*n := by
  let j := k-1
  have hj : k = j+1 := by unfold j; omega
  have hn' : 200*(j:ℝ)^8 ≤ n := by exact_mod_cast hn.le
  have hk' : (k:ℝ) ≤ 2*j := by exact_mod_cast (show k ≤ 2*j by omega)
  have hp := pow_le_pow_left₀ (by positivity) hk' 8
  refine ⟨?_,by linarith only [hn',hp,Nat.cast_nonneg (α := ℝ) n]⟩
  have h : (k:ℝ)^8 ≤ (j:ℝ)^8 + 8*(k:ℝ)^7 := by
    rw [show (k:ℝ) = (j:ℝ)+1 by exact_mod_cast hj]
    rw [← sub_nonneg]
    ring_nf
    positivity
  rw [show (total k:ℝ) = 200*k^8 by simp [total]]
  linarith only [hn',h]

theorem total_small (hk : 0 < k) :
    lg (total k) ≤ 18*(k:ℝ)^7 := by
  have h₁ : (k:ℝ) ≤ (k:ℝ)^7 := by exact_mod_cast Nat.le_pow (a := k) (by decide : 0 < 7)
  apply (lg_small hk (show (0:ℝ) < total k by unfold total; positivity) ?_).trans
  · linarith
  · unfold total
    push_cast
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem absorb (hd : 0 ≤ D) (he : 0 < ε) (hk : 2 ≤ k)
    (hl : 2*(61000+D) ≤ ε*k) (hn : total (k-1) < n)
    (hc : 0 < C) (hC : lg C ≤ 0.464*total k + (60000+D)*(k:ℝ)^7) :
    C + total k ≤ (2:ℝ)^((0.464+ε)*n) := by
  obtain ⟨hp,hr⟩ := spacing hk hn
  let U := 0.464*total k + (60000+D)*(k:ℝ)^7
  have h₁ : (1:ℝ) ≤ (k:ℝ)^7 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have h₂ : lg (total k) ≤ U := by
    unfold U
    linarith only [total_small (show 0 < k by omega),h₁,
      Nat.cast_nonneg (α := ℝ) (total k),mul_nonneg hd (show 0 ≤ (k:ℝ)^7 by positivity)]
  have h₃ : U+1 ≤ (0.464+ε)*n := by
    unfold U
    linarith only [hp,h₁,mul_le_mul_of_nonneg_left hr he.le,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (k:ℝ)^7 by positivity)]
  calc
    _ ≤ (2:ℝ)^U + 2^U := add_le_add
      ((Real.logb_le_iff_le_rpow (by norm_num) hc).mp hC)
      ((Real.logb_le_iff_le_rpow (by norm_num)
        (show (0:ℝ) < total k by unfold total; positivity)).mp h₂)
    _ = (2:ℝ)^(U+1) := by rw [Real.rpow_add (by norm_num) U 1,Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h₃

theorem rate (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 2 ≤ k ∧ n ≤ total k ∧ total (k-1) < n ∧
      ∀ Q : ℝ, 1 ≤ Q → lg Q ≤ D*(k:ℝ)^4 →
        ∃ T : Tree (block k) (pieces k) (k^2), ∀ C, Charge Q (terminalFactor k) T 1 1 C →
          C + total k ≤ (2:ℝ)^((0.464+ε)*n) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(61000+D)/ε)
  apply eventually_atTop.mpr
  refine ⟨total (m+1)+1,?_⟩
  intro n hn
  obtain ⟨k,hk,h₁,h₂⟩ := choose_size (m := m) (n := n) (by omega)
  have h₃ : 2*(61000+D) ≤ ε*k := by
    have h₄ := (div_lt_iff₀ he).mp hm
    have h₅ : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right h₅ he.le]
  refine ⟨k,by omega,h₁,h₂,?_⟩
  intro Q hq hQ
  obtain ⟨T,hT⟩ := padded_tree (show 0 < k by omega) hd hq hQ
  exact ⟨T,fun C hc => absorb hd he (by omega) h₃ h₂ hc.pos (hT C hc)⟩

end
end BitShare.Rate
end

/-! ## InputMean -/
section
noncomputable section
namespace BitShare.Color
open Finset
variable {U V X : Type} [Fintype U] [Fintype V] [Fintype X]

def mean (f : U → ℝ) : ℝ := (∑ i, f i) / Fintype.card U

lemma add (f g : U → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

lemma sum (w : V → U → ℝ) : mean (fun x => ∑ i, w i x) = ∑ i, mean (w i) := by
  unfold mean
  rw [sum_comm, sum_div]

lemma avg_prod [DecidableEq U] (h : U → V → ℝ) :
    mean (fun f : U → V => ∏ i, h i (f i)) = ∏ i, mean (h i) := by
  simp only [mean, ← Fintype.prod_sum h,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ]

lemma witness [Nonempty U] (f : U → ℝ) (h : mean f < 1) : ∃ x, f x < 1 := by
  by_contra! hu
  have ha := sum_le_sum (s:=univ) (fun i _ => hu i)
  have hc : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [mean, div_lt_iff₀ hc] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at ha
  linarith

def wt [DecidableEq U] {k : ℕ} [NeZero k] (s : Finset U) (u : ℝ) (x : U) (b : Fin k) : ℝ :=
  if x ∈ s then (if b=0 then u else 1) else 1

lemma wt_mean {k : ℕ} [NeZero k] [DecidableEq U] (s : Finset U) (u : ℝ) :
    mean (fun f : U → Fin k => ∏ x, wt s u x (f x)) = (1 + (u-1)/(k:ℝ))^s.card := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  rw [avg_prod (fun x => wt s u x)]
  have he (x : U) : mean (wt (k:=k) s u x) = if x ∈ s then (1+(u-1)/k) else 1 := by
    by_cases hx : x ∈ s
    · have he : wt (k:=k) s u x = fun b => 1 + if b=0 then u-1 else 0 := by
        funext b
        unfold wt
        simp only [hx,ite_true]
        split <;> ring
      rw [he, mean, sum_add_distrib]
      simp [hx]
      field_simp

    · simp [mean,wt,hx,ne_of_gt hk]
  simp_rw [he]
  rw [← prod_filter]
  simp

def pack {k : ℕ} [NeZero k] (s : Finset U) (f : U → Fin k) : Finset U :=
  s.filter fun u => f u = 0

lemma moment {k : ℕ} [NeZero k] [DecidableEq U] (s : Finset U) :
    mean (fun f : U → Fin k => (2:ℝ)^(pack s f).card) = (1 + 1/(k:ℝ))^s.card := by
  have hh (f : U → Fin k) :
      (∏ x, wt s 2 x (f x)) = (2:ℝ)^(pack s f).card := by
    unfold wt
    rw [← prod_filter]
    simp only [filter_mem_eq_inter, univ_inter, ← prod_filter, prod_const,pack]
  simpa only [hh, show (2:ℝ)-1=1 by norm_num] using wt_mean (k:=k) s 2

lemma miss {k : ℕ} [NeZero k] [DecidableEq U] (s : Finset U) :
    mean (fun f : U → Fin k => if pack s f = ∅ then (1:ℝ) else 0) = (1-1/(k:ℝ))^s.card := by
  have hh (f : U → Fin k) :
      (∏ x, wt s 0 x (f x)) = if pack s f = ∅ then (1:ℝ) else 0 := by
    unfold wt
    rw [← prod_filter]
    simp only [filter_mem_eq_inter, univ_inter]
    simp_rw [show ∀ x, (if f x = 0 then (0:ℝ) else 1) = if f x ≠ 0 then 1 else 0 by
      intro x; by_cases h : f x=0 <;> simp [h]]
    rw [Finset.prod_boole]
    have hiff : (∀ x ∈ s, f x ≠ 0) ↔ pack s f = ∅ := by
      simp [pack,Finset.ext_iff]
    simp only [hiff]
  simpa only [hh,zero_add,neg_div,sub_eq_add_neg] using wt_mean (k:=k) s 0

end BitShare.Color
end
end

/-! ## InputColors -/
section
noncomputable section
namespace BitShare.Color
open Finset
variable {U V X : Type} [Fintype U] [Fintype V] [Fintype X]

lemma proj [Nonempty U] [DecidableEq V] (i : V) (g : U → ℝ) :
    mean (fun f : V → U => g (f i)) = mean g := by
  let h (j : V) (u : U) := if j=i then g u else 1
  have he := avg_prod h
  have hc : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hx (f : V → U) : (∏ j, h j (f j)) = g (f i) := by simp [h]
  have hy (j) : mean (h j) = if j=i then mean g else 1 := by
    by_cases he' : j=i
    · simp [h,he']
    · simp [mean,h,he',hc]
  simpa only [hx,hy,prod_ite_eq',mem_univ,ite_true] using he

lemma small_total {w : V → U → ℝ} {p : ℝ}
    (hw : ∀ i, mean (w i) ≤ p) :
    mean (fun x => ∑ i, w i x) ≤ (Fintype.card V : ℝ) * p := by
  rw [sum w]
  simpa using sum_le_sum (s:=univ) (fun i _ => hw i)

private lemma miss_bd {g k m b : ℕ} (hg : 0 < g) (hk : g ≤ k) (hm : (b+2)*k ≤ m*g) :
    (((1-1/(k:ℝ)) ^ g)^m) ≤ 1/2^(b+2) := by
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h0 : 0 ≤ (1 - 1/(k:ℝ)) := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hkp |>.trans (by norm_num))
  have h1 : (1 - 1/(k:ℝ)) ≤ Real.exp (-(1/(k:ℝ))) := by
    simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-(1/(k:ℝ)))
  rw [← pow_mul]
  apply (pow_le_pow_left₀ h0 h1 (g*m)).trans
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,one_div (2^(b+2):ℝ)]
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 (b+2)).trans
  rw [← Real.exp_nat_mul,mul_one, Real.exp_le_exp, ← mul_div_assoc,mul_one,
    le_div_iff₀ (by linarith : 0 < (k:ℝ))]
  rw [Nat.mul_comm g m]
  exact_mod_cast hm

private lemma mass_bd {b m k : ℕ} (hk : k ≤ 2^b) (hm : m ≤ (b+3)*k) :
    (2:ℝ)^b * (m * (3/2^(4*(b+2)))) ≤ 1/4 := by
  have hb : (b:ℝ)+3 ≤ 2^(b+2) := by
    exact_mod_cast (show b+3 ≤ 2^(b+2) from Nat.lt_two_pow_self)
  have hl : (m:ℝ) ≤ ((b:ℝ)+3)*2^b := by exact_mod_cast hm.trans (Nat.mul_le_mul_left _ hk)
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have ht : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  rw [Nat.mul_comm 4, pow_mul, pow_add]
  rw [pow_add] at hl'
  field_simp
  nlinarith [show (2:ℝ)^b * m ≤ 2^b * (2^b * 2^2 * 2^b) from
    mul_le_mul_of_nonneg_left hl' (by positivity), mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ (2^b)^3 by positivity)]

theorem cover {g k b : ℕ} [DecidableEq U]
    (P : X → Finset U) (Q : V → Finset U)
    (hp : ∀ x, (P x).card = g) (hq : ∀ y, (Q y).card = k)
    (hx : Fintype.card X ≤ 2^b) (hy : Fintype.card V ≤ 2^b)
    (hg : 0 < g) (hkg : g ≤ k) (hk : k ≤ 2^b) :
    ∃ m : ℕ, 0 < m ∧ m*g ≤ (b+3)*k ∧
      ∃ S : Fin m → Finset U, (∀ x, ∃ i, (P x ∩ S i).Nonempty) ∧
        ∀ (i : Fin m) y, (Q y ∩ S i).card < 4*(b+2) := by
  classical
  have hk' := hg.trans_le hkg
  let : NeZero k := ⟨hk'.ne'⟩
  let m := (b+2)*k/g+1
  have hm : (b+2)*k ≤ m*g := by
    unfold m
    rw [add_mul _ 1 g,one_mul]
    exact (Nat.lt_div_mul_add hg).le
  have hmg : m*g ≤ (b+3)*k := by
    unfold m
    rw [add_mul,one_mul,show b+3 = b+2+1 by rfl,add_mul (b+2),one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hkg
  have hmk : m ≤ (b+3)*k := (Nat.le_mul_of_pos_right m hg).trans hmg
  let Z := Fin m → U → Fin k
  let A (x : X) (f : Z) := ∏ i, if pack (P x) (f i) = ∅ then (1:ℝ) else 0
  let B (y : V) (i : Fin m) (f : Z) :=
    (2:ℝ)^(pack (Q y) (f i)).card / 2^(4*(b+2))
  have ha x : mean (A x) ≤ 1 / (2:ℝ)^(b+2) := by
    unfold A
    rw [avg_prod (fun (_ : Fin m) (v : U → Fin k) => if pack (P x) v = ∅ then (1:ℝ) else 0)]
    simp only [miss, hp x,prod_const,card_univ,Fintype.card_fin]
    exact miss_bd hg hkg hm
  have hb y i : mean (B y i) ≤ 3/(2:ℝ)^(4*(b+2)) := by
    unfold B
    rw [proj i (fun (f : U → Fin k) => (2:ℝ)^(pack (Q y) f).card / 2^(4*(b+2)))]
    have ht : mean (fun (f : U → Fin k) => (2:ℝ)^(pack (Q y) f).card) ≤ 3 := by
      rw [moment,hq y]
      exact (Real.one_add_div_pow_le_exp (by linarith [Nat.cast_nonneg (α:=ℝ) k])).trans
        (by linarith [Real.exp_one_lt_d9])
    unfold mean at ht ⊢
    rw [← sum_div, div_right_comm]
    gcongr
  have hA : mean (fun f => ∑ x, A x f) ≤ 1/4 := by
    apply (small_total ha).trans
    have hx' : (Fintype.card X : ℝ) ≤ 2^b := by exact_mod_cast hx
    apply (mul_le_mul_of_nonneg_right hx' (by positivity : (0:ℝ) ≤ 1/2^(b+2))).trans
    rw [pow_add]
    field_simp
    norm_num
  have hB : mean (fun f => ∑ y, ∑ i, B y i f) ≤ 1/4 := by
    apply (small_total (fun y => small_total (hb y))).trans
    rw [Fintype.card_fin]
    have hy' : (Fintype.card V : ℝ) ≤ 2^b := by exact_mod_cast hy
    exact (mul_le_mul_of_nonneg_right hy' (by positivity)).trans (mass_bd hk hmk)
  obtain ⟨f,hf⟩ := witness (fun f => (∑ x, A x f) + ∑ y, ∑ i, B y i f) (by rw [add]; linarith)
  have ha' (x) : 0 ≤ A x f := by unfold A; exact prod_nonneg fun _ _ => by split <;> norm_num
  have hb' (y) (i) : 0 ≤ B y i f := by unfold B; positivity
  have hi (y) : 0 ≤ ∑ i, B y i f := sum_nonneg fun _ _ => hb' y _
  have eq (s : Finset U) (i : Fin m) : s ∩ pack univ (f i) = pack s (f i) := by
    ext; simp [pack]
  refine ⟨m,Nat.succ_pos _,hmg,fun i => pack univ (f i), ?_, ?_⟩
  · intro x
    by_contra! h
    have h1 : A x f = 1 := prod_eq_one fun i _ => by rw [← eq (P x) i, h i, ite_eq_left rfl]
    have he := single_le_sum (s:=univ) (f:=fun x => A x f) (fun x _ => ha' x) (mem_univ x)
    linarith [sum_nonneg (s:=univ) (fun y _ => hi y)]
  · intro i y
    rw [eq]
    by_contra! h
    have h1 : 1 ≤ B y i f := (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
    have hi' := single_le_sum (s:=univ) (f:=fun i => B y i f) (fun i _ => hb' y i) (mem_univ i)
    have he := single_le_sum (s:=univ) (f:=fun y => ∑ i, B y i f) (fun y _ => hi y) (mem_univ y)
    linarith [sum_nonneg (s:=univ) (fun x _ => ha' x)]

end BitShare.Color
end
end

/-! ## InputHash -/
section
noncomputable section
namespace BitShare.Color
open Finset
variable {U V : Type} [Fintype U] [Fintype V]

private theorem pair_bound [DecidableEq U] (k : ℕ) (hk : 0 < k) (i j : U) (hne : i ≠ j) :
    mean (fun f : U → Fin k => if f i = f j then (1:ℝ) else 0) ≤ 1/(k:ℝ) := by
  let T := {f : U → Fin k // f i = f j}
  let code : T × Fin k → U → Fin k := fun a x => if x=i then a.2 else a.1.val x
  have hi : Function.Injective code := by
    rintro ⟨⟨f,hf⟩,x⟩ ⟨⟨g,hg⟩,y⟩ he
    have eq (u) (hu : u ≠ i) : f u = g u := by simpa [code,hu] using congrFun he u
    have efg : f = g := by
      ext u
      by_cases hu : u=i
      · rw [hu,hf,hg,eq j hne.symm]
      · rw [eq u hu]
    have ex : x = y := by simpa [code] using congrFun he i
    subst g y
    rfl
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have hpos : 0 < Fintype.card (U → Fin k) := by
    rw [Fintype.card_fun,Fintype.card_fin]; positivity
  have hcast : (0:ℝ) < Fintype.card (U → Fin k) := by exact_mod_cast hpos
  have hh : (∑ f : U → Fin k, if f i = f j then (1:ℝ) else 0) = Fintype.card T := by
    rw [← sum_filter]
    simp [T,Fintype.card_subtype]
  rw [mean,hh,div_le_div_iff₀ hcast (by positivity),one_mul]
  exact_mod_cast h

open scoped Classical in
private theorem one_set [DecidableEq U] (s : Finset U) {d k : ℕ} (hs : s.card < d)
    (hk : k = 4*d^2) :
    mean (fun f : U → Fin k => if Set.InjOn f (s : Set U) then (0:ℝ) else 1) ≤ 1/2 := by
  have hd : 0 < d := by omega
  have hkp : 0 < k := by rw [hk]; positivity
  let bad (u v : U) (f : U → Fin k) : ℝ := if u = v then 0 else if f u = f v then 1 else 0
  have hn (u v f) : 0 ≤ bad u v f := by unfold bad; split_ifs <;> norm_num
  have hm (u v) : mean (bad u v) ≤ 1/(k:ℝ) := by
    by_cases he : u=v
    · simp [bad,he,mean]
    · simpa [bad,he] using pair_bound k hkp u v he
  let err (f : U → Fin k) : ℝ := if Set.InjOn f (s : Set U) then 0 else 1
  have he (f : U → Fin k) : err f ≤ ∑ u ∈ s, ∑ v ∈ s, bad u v f := by
    unfold err
    split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _ _
    · rename_i he
      unfold Set.InjOn at he
      push Not at he
      obtain ⟨u,hu,v,hv,hfv,hne⟩ := he
      have h1 : bad u v f = 1 := by simp [bad,hne,hfv]
      rw [← h1]
      exact le_trans (single_le_sum (f:=fun v => bad u v f) (fun v _ => hn _ _ _) hv)
        (single_le_sum (f:=fun u => ∑ v ∈ s, bad u v f)
          (fun u _ => sum_nonneg fun v _ => hn _ _ _) hu)
  change mean err ≤ _
  calc
    _ ≤ mean (fun f => ∑ u ∈ s, ∑ v ∈ s, bad u v f) :=
      div_le_div_of_nonneg_right (sum_le_sum fun f _ => he f) (Nat.cast_nonneg _)
    _ = ∑ u ∈ s, ∑ v ∈ s, mean (bad u v) := by
      unfold mean
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun u _ => by rw [sum_comm, sum_div]
    _ ≤ ∑ _ ∈ s, ∑ _ ∈ s, 1/(k:ℝ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => hm _ _
    _ ≤ 1/2 := by
      simp only [sum_const,nsmul_eq_mul]
      have hle : (s.card:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
      have hke : (k:ℝ) = 4*d^2 := by exact_mod_cast hk
      field_simp
      nlinarith

theorem hash {b : ℕ} (s : V → Finset U) (hs : ∀ y, (s y).card < 4*(b+2))
    (hv : Fintype.card V ≤ 2^b) :
    ∃ H : Fin (b+2) → U → Fin (4*(4*(b+2))^2), ∀ y, ∃ j, Set.InjOn (H j) ↑(s y) := by
  classical
  let k := 4*(4*(b+2))^2
  have hk : 0 < k := by unfold k; positivity
  let : NeZero k := ⟨hk.ne'⟩
  let err (y : V) (f : U → Fin k) : ℝ := if Set.InjOn f ↑(s y) then 0 else 1
  let bad (y : V) (H : Fin (b+2) → U → Fin k) := ∏ j, err y (H j)
  have hm (y : V) : mean (bad y) ≤ (1/2 : ℝ)^(b+2) := by
    unfold bad
    rw [avg_prod (fun _ => err y)]
    simp only [prod_const,card_univ,Fintype.card_fin]
    have hnn : 0 ≤ mean (err y) := by
      unfold mean
      exact div_nonneg (sum_nonneg fun f _ => by unfold err; split <;> norm_num) (Nat.cast_nonneg _)
    have hem : mean (err y) ≤ 1/2 := one_set (s y) (hs y) rfl
    exact pow_le_pow_left₀ hnn hem _
  have htot : mean (fun H => ∑ y, bad y H) < 1 := by
    rw [sum bad]
    apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun y _ => hm y))
    simp only [sum_const,card_univ,nsmul_eq_mul,div_pow,one_pow,pow_add]
    have hv' : (Fintype.card V : ℝ) ≤ 2^b := by exact_mod_cast hv
    field_simp
    linarith [show (0:ℝ) < 2^b by positivity]
  obtain ⟨H,hH⟩ := witness _ htot
  refine ⟨H, fun y => ?_⟩
  by_contra! h
  have hb : bad y H = 1 := prod_eq_one fun i _ => by simp [err,h i]
  have hn (y : V) : 0 ≤ bad y H := prod_nonneg fun i _ => by unfold err; split <;> norm_num
  exact hH.not_ge (hb ▸ single_le_sum (s:=univ) (f:=fun y => bad y H) (fun y _ => hn y) (mem_univ y))

end BitShare.Color
end
end

/-! ## RateColors -/
section
/-! Specializing the finite coloring and perfect hashing arguments to a
piece. Candidates are actual subsets, including the empty candidate at u=0. -/
namespace BitShare.Rate
open Finset
noncomputable section

structure Paint (b d a L m : ℕ) where
  S : Fin m → Finset (Cube d)
  H : Fin m → Fin (b+2) → Cube d → Fin (4*(4*(b+2))^2)
  size : ∀ i w, w ∈ S i → w.card = cut a
  hit : ∀ X : Slice d a, ∃ i, ∃ w ∈ S i, w ⊆ X.val
  inject : ∀ i (Y : Slice d L), ∃ j, Set.InjOn (H i j) {w | w ∈ S i ∧ w ⊆ Y.val}

variable {b d a L m : ℕ}

theorem paint (hb : 0 < b) (ha : a ≤ L) (hl : L ≤ d) (hd : d ≤ b) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ (4*b+1)*ratio L a ∧ Nonempty (Paint b d a L m) := by
  let P (x : Slice d a) := x.val.powersetCard (cut a)
  let Q (y : Slice d L) := y.val.powersetCard (cut a)
  have hP (x : Slice d a) : (P x).card = a.choose (cut a) := by
    unfold P; rw [card_powersetCard,x.property]
  have hQ (y : Slice d L) : (Q y).card = L.choose (cut a) := by
    unfold Q; rw [card_powersetCard,y.property]
  have hc (v : ℕ) : Fintype.card (Slice d v) ≤ 2^b := by
    rw [slice_card]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hd)
  have hg := Nat.choose_pos (cut_le a)
  have hk := (Nat.choose_le_two_pow L (cut a)).trans (Nat.pow_le_pow_right
    (by decide) (hl.trans hd))
  obtain ⟨m,hm,hcost,W,hW,hW'⟩ := Color.cover P Q hP hQ (hc a) (hc L) hg
    (Nat.choose_le_choose (cut a) ha) hk
  choose H hH using (fun i => Color.hash (fun y => Q y ∩ W i) (hW' i) (hc L))
  let S (i : Fin m) := (W i).filter (fun w => w.card = cut a)
  have h₁ : (m:ℝ) * a.choose (cut a) ≤ (4*b+1) * L.choose (cut a) := by
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (show b+3 ≤ 4*b+1 by omega))
  refine ⟨m,hm,?_,⟨⟨S,H,?_,?_,?_⟩⟩⟩
  · unfold ratio
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h₁
  · exact fun i w hw => (mem_filter.mp hw).2
  · intro X
    obtain ⟨i,w,hw⟩ := hW X
    obtain ⟨hp,hs⟩ := mem_inter.mp hw
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hp
    exact ⟨i,w,mem_filter.mpr ⟨hs,hcard⟩,hsub⟩
  · intro i Y
    obtain ⟨j,hj⟩ := hH i Y
    refine ⟨j,hj.mono ?_⟩
    intro w hw
    obtain ⟨hw,hs⟩ := hw
    obtain ⟨hW,hcard⟩ := mem_filter.mp hw
    exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hs,hcard⟩,hW⟩

def Painted (P : Piece b) := Nonempty (Paint b P.d P.a P.L P.m)

theorem painted_piece (hb : 0 < b) (ha : a ≤ L) (hl : L ≤ d) (hd : d ≤ b) :
    ∃ P : Piece b, P.d = d ∧ P.a = a ∧ P.L = L ∧ Painted P := by
  obtain ⟨m,hm,hc,hp⟩ := paint hb ha hl hd
  exact ⟨⟨d,a,L,m,ha,hl,hd,hm,hc⟩,rfl,rfl,rfl,hp⟩

theorem painted_profile {p t z : ℕ} (hb : 0 < b) (d a L : Fin p → ℕ)
    (ha : ∀ i, a i ≤ L i) (hl : ∀ i, L i ≤ d i) (hd : ∀ i, d i ≤ b)
    (ht : ∑ i, d i = t) (hz : ∑ i, L i ≤ t-z) :
    ∃ P : Profile b t z p, ∀ i, (P.piece i).d = d i ∧ (P.piece i).a = a i ∧
      (P.piece i).L = L i ∧ Painted (P.piece i) := by
  choose W hW using fun i => painted_piece hb (ha i) (hl i) (hd i)
  have h₁ : ∑ i, (W i).d = t := (sum_congr rfl (fun i _ => (hW i).1)).trans ht
  have h₂ : ∑ i, (W i).L ≤ t-z := (sum_congr rfl (fun i _ => (hW i).2.2.1)).trans_le hz
  exact ⟨⟨W,h₁,h₂⟩,hW⟩

end
end BitShare.Rate
end

/-! ## RateThreshold -/
section
/-! Cost of the explicit balanced threshold implementation. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] {C D : ℝ} {S T : Scheme I}

theorem fits_meet (h₁ : Fits S C) (h₂ : Fits T D) :
    Fits (Scheme.meet S T) (3 + C + D) := by
  let U (b : Bool) := if b then S else T
  let B (b : Bool) := if b then C else D
  have h (b : Bool) : Fits (U b) (B b) := by cases b; exact h₂; exact h₁
  unfold Scheme.meet Scheme.allOf
  split
  · rename_i hb
    apply (fits_every U hb.some h).mono
    simp [B]
    linarith
  · rename_i hb
    exact False.elim (hb inferInstance)

theorem fits_never (I : Type) [Fintype I] : Fits (Scheme.never I) 1 := by
  simpa [Scheme.never] using fits_any (fun _ : Empty => Scheme.replicate I)
    (fun _ => fits_replicate I)

variable [DecidableEq J] {U : J → Scheme I} {K : ℕ}

theorem fits_threshAux (h : ∀ j, Fits (U j) C) (hC : 1+Fintype.card I ≤ C)
    (n : ℕ) (s : Finset J) (k : ℕ) (hs : s.card ≤ 2^n) (hk : k ≤ K) :
    Fits (Scheme.threshAux U n s k) ((8*((K:ℝ)+1))^(n+1)*C) := by
  have h₁ : 1 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have h₂ : 1 ≤ 8*((K:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  induction n generalizing k s with
  | zero =>
    have hb : 2*C ≤ (8*((K:ℝ)+1))^(0+1)*C := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by linarith)
    rw [Scheme.threshAux]
    split
    · exact (fits_replicate I).mono (by linarith)
    split
    · apply (fits_any (fun j : s => U j.val) (fun j => h j.val)).mono
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      have hs' : (s.card:ℝ) ≤ 1 := by rw [pow_zero] at hs; exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ C by linarith)]
    · exact (fits_never I).mono (by linarith)
  | succ n ih =>
    rw [pow_succ] at hs
    have h₃ : (Scheme.half s).card ≤ 2^n := by rw [Scheme.half_card]; omega
    have h₄ : (s \ Scheme.half s).card ≤ 2^n := by
      rw [card_sdiff_of_subset (Scheme.half_sub s), Scheme.half_card]
      omega
    let E := (8*((K:ℝ)+1))^(n+1)*C
    have he : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₂) h₁
    rw [Scheme.threshAux]
    apply (fits_any _ (fun a : Fin (k+1) =>
      fits_meet (ih _ a.val h₃ (by omega)) (ih _ (k-a.val) h₄ (by omega)))).mono
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change 1 + ((k:ℝ)+1)*(3+E+E) ≤ _
    calc
      _ ≤ 1 + ((K:ℝ)+1)*(3+E+E) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (add_le_add (by exact_mod_cast hk) le_rfl) (by linarith))
      _ ≤ 8*((K:ℝ)+1)*E := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
      _ = _ := by unfold E; rw [pow_succ _ (n+1)]; ring

theorem fits_threshold (h : ∀ j, Fits (U j) C) (hC : 1+Fintype.card I ≤ C)
    (s : Finset J) (k : ℕ) :
    Fits (Scheme.threshold U s k) ((8*((k:ℝ)+1))^(Nat.clog 2 s.card + 1)*C) :=
  fits_threshAux h hC _ _ _ (Nat.le_pow_clog (by decide) _) le_rfl

end
end BitShare.Rate
end

/-! ## RateTask -/
section
/-! Restrictions of designated families and their cost under covering gates.
Positive coalitions use true, forbidden coalitions false. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {d : ℕ}

def side (T : Scheme.Task I) (o : Bool) : Set (Set I) := if o then T.P else T.F

def trim (T : Scheme.Task I) (o : Bool) (f : Set I → Prop) : Scheme.Task I where
  P := {A | A ∈ T.P ∧ (o = true → f A)}
  F := {A | A ∈ T.F ∧ (o = false → f A)}
  nonempty A h := T.nonempty A h.1
  sep A h B g := T.sep A h.1 B g.1

theorem trim_mem {T : Scheme.Task I} {o q : Bool} {f : Set I → Prop} {A : Set I} :
    A ∈ side (trim T o f) q ↔ A ∈ side T q ∧ (o=q → f A) := by cases q <;> rfl

def bits (o : Bool) (J : Fin d → I) (A : Set I) : Cube d :=
  univ.filter fun i => if o then J i ∈ A else J i ∉ A

@[simp] theorem mem_bits {o : Bool} {J : Fin d → I} {A : Set I} {i : Fin d} :
    i ∈ bits o J A ↔ (if o then J i ∈ A else J i ∉ A) := by simp [bits]

theorem bits_compl (o : Bool) (J : Fin d → I) (A : Set I) :
    bits (!o) J A = (bits o J A)ᶜ := by ext i; cases o <;> simp

theorem bits_le (o : Bool) (J : Fin d → I) (A : Set I) :
    (bits o J A).card ≤ d := by simpa using card_le_univ (bits o J A)

def gas (D : ℝ) (k : ℕ) : ℝ := (2:ℝ)^(D*(k:ℝ)^4)

variable [Fintype I] {T : Scheme.Task I} {C B : ℝ}

def wins (T : Scheme.Task I) (C : ℝ) := ∃ S : Scheme I, S.Solves T ∧ Fits S C

theorem wins.mono (h : wins T C) (hl : C ≤ B) : wins T B := by
  obtain ⟨S,hs,hc⟩ := h
  exact ⟨S,hs,hc.mono hl⟩

theorem wins_cover {J : Type} [Fintype J] [Nonempty J] (T : Scheme.Task I) (o : Bool)
    (f : J → Set I → Prop) (hc : 1 ≤ C)
    (h : ∀ A ∈ side T o, ∃ i, f i A) (hw : ∀ i, wins (trim T o (f i)) C) :
    wins T (3*(Fintype.card J:ℝ)*C) := by
  choose S hs hS using hw
  have hn : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hl : 1 + (Fintype.card J:ℝ) + ∑ _ : J, C ≤ 3*Fintype.card J*C := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    nlinarith
  cases o
  · let i := Classical.arbitrary J
    refine ⟨Scheme.everyFrom S i,⟨?_,?_⟩,(fits_every S i hS).mono hl⟩
    · intro A ha
      exact Scheme.everyFrom_reads S i (fun j => (hs j).1 A ⟨ha,by simp⟩)
    · intro A ha
      obtain ⟨j,hj⟩ := h A ha
      exact Scheme.everyFrom_hides S i ⟨j,(hs j).2 A ⟨ha,fun _ => hj⟩⟩
  · refine ⟨Scheme.anyOf S,⟨?_,?_⟩,(fits_any S hS).mono (by linarith)⟩
    · intro A ha
      obtain ⟨j,hj⟩ := h A ha
      exact Scheme.any_reads S ⟨j,(hs j).1 A ⟨ha,fun _ => hj⟩⟩
    · intro A ha
      exact Scheme.any_hides S (fun j => (hs j).2 A ⟨ha,by simp⟩)

theorem wins_trivial (T : Scheme.Task I) (o : Bool) (h : ¬ (side T o).Nonempty) :
    wins T (1+(Fintype.card I:ℝ)) := by
  cases o
  · exact ⟨_,⟨fun A ha => Scheme.replicate_reads (T.nonempty A ha),
      fun A ha => False.elim (h ⟨A,ha⟩)⟩,fits_replicate I⟩
  · exact ⟨_,⟨fun A ha => False.elim (h ⟨A,ha⟩),fun _ _ => Scheme.never_hides⟩,
      (fits_never I).mono (by simp)⟩

end
end BitShare.Rate
end

/-! ## RateLedger -/
section
/-! A code for the membership pattern on already processed coordinates.
The code need only be injective on distinct projected patterns. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {T V : Scheme.Task I} {o : Bool} {r f b t z p d : ℕ}
    {U W : Set I}

def Marked (T : Scheme.Task I) (o : Bool) (U : Set I) (r : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X), Fintype.card X ≤ r ∧
    ∃ e : side T o → X, ∀ A B, e A = e B → ∀ i ∈ U, i ∈ A.val ↔ i ∈ B.val

theorem Marked.start (T : Scheme.Task I) (o : Bool) : Marked T o ∅ 1 :=
  ⟨Unit,inferInstance,by simp,fun _ => (),by simp⟩

theorem Marked.restrict (h : Marked T o U r) (hs : side V o ⊆ side T o) : Marked V o U r := by
  obtain ⟨X,fin,hc,e,he⟩ := h
  exact ⟨X,fin,hc,fun A => e ⟨A.val,hs A.property⟩,fun _ _ hh => he _ _ hh⟩

theorem Marked.join (h : Marked T o U r) (g : Marked T o W f) : Marked T o (U ∪ W) (r*f) := by
  obtain ⟨X,fx,hx,e,he⟩ := h
  obtain ⟨Y,fy,hy,l,hl⟩ := g
  refine ⟨X × Y,inferInstance,?_,fun A => (e A,l A),?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hx hy
  · intro A B hh i hi
    rcases hi with hi|hi
    · exact he _ _ (congrArg Prod.fst hh) i hi
    · exact hl _ _ (congrArg Prod.snd hh) i hi

theorem Marked.image [Fintype I] (h : Marked T o U r) (g : Set I → Set I)
    (hg : ∀ A B : Set I, (∀ i ∈ U, i ∈ A ↔ i ∈ B) → g A = g B) :
    Fintype.card (g '' side T o) ≤ r := by
  obtain ⟨X,fx,hx,e,he⟩ := h
  have hh (Z : g '' side T o) : ∃ a : side T o, g a.val = Z.val := by
    obtain ⟨a,ha,hg⟩ := Z.property
    exact ⟨⟨a,ha⟩,hg⟩
  choose a ha using hh
  apply le_trans _ hx
  apply Fintype.card_le_of_injective (fun z => e (a z))
  intro A B heq
  apply Subtype.ext
  rw [← ha A,← ha B]
  exact hg _ _ (he _ _ heq)

theorem agree_iff (o : Bool) (J : Fin d → I) (A B : Set I)
    (h : bits o J A = bits o J B) (i : Fin d) : J i ∈ A ↔ J i ∈ B := by
  have hm : i ∈ bits o J A ↔ i ∈ bits o J B := by rw [h]
  cases o
  · apply not_iff_not.mp
    simpa using hm
  · simpa using hm

theorem mark_low (J : Fin d → I) {y : ℕ}
    (h : ∀ A ∈ side T o, (bits o J A).card = y) :
    Marked T o (Set.range J) (d.choose y) := by
  refine ⟨Slice d y,inferInstance,(slice_card _ _).le,
    fun A => ⟨bits o J A.val,h A.val A.property⟩,?_⟩
  rintro A B he _ ⟨i,rfl⟩
  exact agree_iff o J _ _ (congrArg Subtype.val he) i

def region {d : Fin p → ℕ} (J : ∀ i, Fin (d i) → I) : Set I := {u | ∃ i j, J i j = u}

theorem mark_high (P : Profile b t z p) (J : ∀ i, Fin (P.piece i).d → I)
    (w : ∀ i, Cube (P.piece i).d) (hw : ∀ i, (w i).card = cut (P.piece i).a)
    (ha : ∀ A ∈ side T o, ∀ i, (bits o (J i) A).card = (P.piece i).a)
    (hs : ∀ A ∈ side T o, ∀ i, w i ⊆ bits o (J i) A) :
    Marked T o (region J) P.completions := by
  let X (i : Fin p) := ((w i)ᶜ : Cube (P.piece i).d).powersetCard
    ((P.piece i).a - cut (P.piece i).a)
  have hh (A : side T o) (i : Fin p) : bits o (J i) A.val \ w i ∈ X i := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    · rw [card_sdiff_of_subset (hs _ A.property i),ha _ A.property i,hw]
  let e (A : side T o) (i : Fin p) : X i := ⟨_,hh A i⟩
  refine ⟨(i : Fin p) → ↥(X i),inferInstance,?_,e,?_⟩
  · rw [Fintype.card_pi]
    simp only [Fintype.card_coe,X,card_powersetCard,card_compl,Fintype.card_fin,hw]
    exact le_rfl
  · rintro A B he _ ⟨i,j,rfl⟩
    refine agree_iff o (J i) _ _ ?_ j
    have he' : bits o (J i) A.val \ w i = bits o (J i) B.val \ w i :=
      congrArg Subtype.val (congrFun he i)
    calc
      _ = bits o (J i) A.val \ w i ∪ w i := (sdiff_union_of_subset (hs _ A.property i)).symm
      _ = _ := by rw [he',sdiff_union_of_subset (hs _ B.property i)]

def quota (R F : ℕ) (o : Bool) := if o then R else F

def Ledger (T : Scheme.Task I) (M : Bool → Set I) (R F : ℕ) :=
  ∀ o, Marked T o (M o) (quota R F o)

variable {M : Bool → Set I} {R F : ℕ}

theorem Ledger.trim (h : Ledger T M R F) (q : Bool) (f : Set I → Prop) :
    Ledger (Rate.trim T q f) M R F :=
  fun o => (h o).restrict (fun _ hA => (trim_mem.mp hA).1)

theorem Ledger.terminal [Fintype I] (h : Ledger T M R F)
    (full : ∀ i, i ∈ M false ∨ i ∈ M true) :
    Fintype.card (T.Cols (M false)) ≤ R ∧ Fintype.card (T.Rows (M false)) ≤ F := by
  constructor
  · apply (h true).image (fun P => P \ M false)
    intro A B he
    ext i
    rcases full i with hi|hi
    · simp [hi]
    · simp [he i hi]
  · apply (h false).image (fun P => P ∩ M false)
    intro A B he
    ext i
    by_cases hi : i ∈ M false
    · simp [hi,he i hi]
    · simp [hi]

end
end BitShare.Rate
end

/-! ## RateState -/
section
/-! Profiles inserted into the projection ledger, with either orientation. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {T : Scheme.Task I} {M : Bool → Set I}
    {R F k b p : ℕ} {D : Plan b} {x : Fin (b+1)}

def extend (M : Bool → Set I) (o : Bool) (low high : Set I) :=
  fun q => M q ∪ if q = o then high else low

theorem Ledger.extend (h : Ledger T M R F) (P : D.Choices p x)
    {low high : Set I}
    (hl : Marked T (!D.rev) low ((D.split x).l.choose (D.split x).y))
    (hh : Marked T D.rev high P.completions) :
    Ledger T (Rate.extend M D.rev low high) (R * D.columns P) (F * D.rows P) := by
  intro q
  by_cases hq : q = D.rev
  · subst q
    have eq : quota (R*D.columns P) (F*D.rows P) D.rev = quota R F D.rev * P.completions := by
      unfold quota Plan.columns Plan.rows
      cases D.rev <;> simp
    rw [eq,Rate.extend,ite_eq_left (by rfl)]
    exact (h _).join hh
  · have hq' : q = (!D.rev) := by
      cases q <;> cases he : D.rev <;>
        simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false,not_false_eq_true,
          Bool.false_eq_true,Bool.true_eq_false]
    have eq : quota (R*D.columns P) (F*D.rows P) q =
        quota R F q * ((D.split x).l.choose (D.split x).y) := by
      rw [hq']
      unfold quota Plan.columns Plan.rows
      cases D.rev <;> simp
    rw [eq,Rate.extend,ite_eq_right hq]
    apply (h _).join
    rw [hq']
    exact hl

theorem extend_grows (M : Bool → Set I) (o : Bool) (low high : Set I) (q : Bool) :
    M q ⊆ extend M o low high q := Set.subset_union_left

theorem extend_mem (M : Bool → Set I) (o : Bool) {low high : Set I} {i : I}
    (hi : i ∈ low ∨ i ∈ high) :
    i ∈ extend M o low high false ∨ i ∈ extend M o low high true := by
  cases o <;> simp [extend] <;> tauto

theorem branch_bound {u : ℕ} (S : Split b u) (p : ℕ) : lg S.m ≤ cap b p := by
  change S.branch ≤ _
  unfold cap loss
  linarith only [S.branch_block,lg_block_pos b,profLoss_pos b p,Nat.cast_nonneg (α := ℝ) b]

/-- A branch continuation. It may be asked to solve any restricted task,
provided the processed coordinates and both budgets have been updated. -/
structure Ready [Fintype I] (D : Plan (block k)) (J : Fin (block k) → I) (M : Bool → Set I)
    (R F : ℕ) (C : ℝ) : Prop where
  base : 1 + (Fintype.card I:ℝ) ≤ C
  split : ∀ x, 1 + (Fintype.card I:ℝ) ≤ C / (D.split x).m
  child : ∀ x (P : D.Choices (pieces k) x),
    1 + (Fintype.card I:ℝ) ≤ C / D.branches P
  resume : ∀ x (P : D.Choices (pieces k) x) (A : Scheme.Task I) (N : Bool → Set I),
    Ledger A N (R * D.columns P) (F * D.rows P) →
    (∀ q, M q ⊆ N q) → (∀ i, J i ∈ N false ∨ J i ∈ N true) →
    wins A (C / D.branches P)

end
end BitShare.Rate
end

/-! ## RateOverhead -/
section
/-! Multipliers for the two profile choices, the split, and the leading
count. The multiplicities of the split and color tuples remain explicit. -/
namespace BitShare.Rate
noncomputable section

abbrev Counts (k : ℕ) := Fin (pieces k) → Fin (block k+1)

def gateFactor (k : ℕ) := 3*(Fintype.card (Counts k):ℝ)
def menu (k : ℕ) (A : ℝ) := gateFactor k * (gateFactor k * (gas 100000 k * A))
def aux (k : ℕ) := 3*((block k:ℝ)+1)*(3*menu k 1)

variable {k : ℕ} {A : ℝ}

theorem gas_ge (k : ℕ) : 1 ≤ gas 100000 k :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem gas_th (k : ℕ) : gas 1000 k ≤ gas 100000 k := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem gate_ge (k : ℕ) : 1 ≤ gateFactor k := by
  have h : (1:ℝ) ≤ Fintype.card (Counts k) := by exact_mod_cast Fintype.card_pos
  unfold gateFactor
  linarith

theorem menu_ge (k : ℕ) (hA : 1 ≤ A) : 1 ≤ menu k A :=
  one_le_mul_of_one_le_of_one_le (gate_ge k) <|
    one_le_mul_of_one_le_of_one_le (gate_ge k) <|
      one_le_mul_of_one_le_of_one_le (gas_ge k) hA

theorem aux_ge (k : ℕ) : 1 ≤ aux k :=
  one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (block k)] : 1 ≤ 3*((block k:ℝ)+1))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (menu_ge k le_rfl))

theorem lg_counts (hk : 0 < k) : lg (Fintype.card (Counts k)) ≤ 3600*(k:ℝ)^4 := by
  have hb : lg ((block k:ℝ)+1) ≤ 18*k := by
    apply lg_small hk (by positivity)
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold block
    push_cast
    linarith only [pow_le_pow_right₀ h (by decide : 6 ≤ 8),one_le_pow₀ (n := 8) h]
  unfold Counts
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,lg,Real.logb_pow,← lg]
  unfold pieces
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (k:ℝ)^3 by positivity)]

theorem lg_aux (hk : 0 < k) : lg (aux k) ≤ 200000*(k:ℝ)^4 := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast Nat.le_pow (a := k) (by decide : 0 < 4)
  have h₃ : lg 3 ≤ 2 := by
    have h := lg_mono (by norm_num) (show (3:ℝ) ≤ 2^2 by norm_num)
    rw [lg_pow_two] at h
    norm_num at h
    exact h
  have h₄ : lg (gas 100000 k) = 100000*(k:ℝ)^4 :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have h₅ : lg ((block k:ℝ)+1) ≤ 18*k := by
    apply lg_small hk (by positivity)
    unfold block
    push_cast
    linarith only [pow_le_pow_right₀ h₁ (by decide : 6 ≤ 8),one_le_pow₀ (n := 8) h₁]
  have h₆ : 0 < gas 100000 k := lt_of_lt_of_le zero_lt_one (gas_ge k)
  have h₇ : 0 < gateFactor k := lt_of_lt_of_le zero_lt_one (gate_ge k)
  have h₈ : lg (gateFactor k) = lg 3 + lg (Fintype.card (Counts k)) :=
    lg_mul (by norm_num) (by exact_mod_cast Fintype.card_pos)
  unfold aux menu
  rw [mul_one,lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
    lg_mul (by positivity) (by positivity),lg_mul h₇ (by positivity),lg_mul h₇ h₆,h₈,h₄]
  linarith only [h₁,h₂,h₃,h₅,lg_counts hk]

theorem menu_cancel (k : ℕ) (C : ℝ) {m : ℕ} (hm : 0 < m) :
    3*(m:ℝ)*menu k (C/m) = 3*menu k C := by
  unfold menu
  have h : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem aux_cancel (k : ℕ) (C : ℝ) :
    3*(Fintype.card (Fin (block k+1)):ℝ)*(3*menu k C) = aux k*C := by
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  unfold aux menu
  ring

end
end BitShare.Rate
end

/-! ## ShareTilt -/
section
/-! The acyclic expansion and a lower bound on every tilted matrix atom. -/
noncomputable section
open scoped Classical
namespace BitShare

structure Tilt (C F D J : Type) [Field F] [Fintype F] [Fintype C] [Fintype D] where
  u : C → D → F
  v : C → D → F
  diag : ∀ c, u c ⬝ᵥ v c = 1
  A : C → (J → F) →ₗ[F] F
  onto : ∀ s : Finset C, s.card ≤ Fintype.card D + 1 →
    ∀ f : C → F, ∃ z, ∀ c ∈ s, A c z = f c
  err : C → F → ℝ
  zero : ∀ c, ∑ a, err c a = 0
  small : ∀ c a, |err c a| * Fintype.card C ≤ 1/8

namespace Tilt
variable {C F D J : Type} [Field F] [Fintype F] [Fintype C] [Fintype D]
variable (T : Tilt C F D J)

abbrev RSpace (D J F : Type) := D → J → F

def q (c d : C) := T.u d ⬝ᵥ T.v c

@[simp] lemma diag_q (c : C) : T.q c c = 1 := T.diag c

/-- Sink characterization, restricted to nonempty induced subsets. -/
def Acyclic (e : Finset C) :=
  ∀ b : Finset C, b ⊆ e → b.Nonempty →
    ∃ c ∈ b, ∀ d ∈ b, c ≠ d → T.q c d = 0

lemma acyclic_bound {e : Finset C} (h : T.Acyclic e) : e.card ≤ Fintype.card D := by
  have hl : LinearIndependent F (fun i : e => T.u i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let b := Finset.univ.filter (fun j : e => g j ≠ 0)
    have hb : b.image Subtype.val ⊆ e := by
      intro d hd
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
      exact j.property
    obtain ⟨c,hc,hc'⟩ := h _ hb
      ⟨i.val,Finset.mem_image.mpr ⟨i,by simp [b,hi],rfl⟩⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    have ha := congrArg (fun w : D → F => w ⬝ᵥ T.v j.val) hg
    rw [sum_dotProduct,zero_dotProduct,Finset.sum_eq_single j] at ha
    · simp [smul_dotProduct,T.diag] at ha
      exact (Finset.mem_filter.mp hj).2 ha
    · intro k _ hk
      rw [smul_dotProduct]
      by_cases hk' : g k = 0
      · simp [hk']
      have he : T.u k.val ⬝ᵥ T.v j.val = 0 :=
        hc' _ (Finset.mem_image.mpr ⟨k,by simp [b,hk'],rfl⟩)
          (fun he => hk (Subtype.ext he.symm))
      simp [he]
    · simp
  simpa using hl.fintype_card_le_finrank

lemma add_sink [DecidableEq C] (e : Finset C) (c : C) (hq : ∀ d ∈ e, T.q c d = 0) :
    T.Acyclic (insert c e) ↔ T.Acyclic e := by
  constructor
  · exact fun h b hb => h b (hb.trans (Finset.subset_insert _ _))
  · intro h b hb hne
    by_cases hc : c ∈ b
    · exact ⟨c,hc,fun d hd hcd => hq d ((Finset.mem_insert.mp (hb hd)).resolve_left hcd.symm)⟩
    · exact h b (fun d hd => (Finset.mem_insert.mp (hb hd)).resolve_left
        (fun he => hc (he ▸ hd))) hne

def shear (c : C) (a : J → F) : RSpace D J F := fun i => T.v c i • a

def arg (c : C) (R : RSpace D J F) : F := T.A c (∑ i, T.u c i • R i)

lemma arg_shear (c d : C) (a : J → F) (R : RSpace D J F) :
    T.arg d (R + T.shear c a) = T.arg d R + T.q c d * T.A d a := by
  simp only [arg,shear,Pi.add_apply,smul_add,Finset.sum_add_distrib,smul_smul,
    ← Finset.sum_smul,map_add,map_smul,smul_eq_mul,q,dotProduct]

lemma arg_sub (c d : C) (a : J → F) (R : RSpace D J F) :
    T.arg d (R - T.shear c a) = T.arg d R - T.q c d * T.A d a := by
  simp only [arg,shear,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,smul_smul,
    ← Finset.sum_smul,map_sub,map_smul,smul_eq_mul,q,dotProduct]

def term (e : Finset C) (R : RSpace D J F) :=
  if T.Acyclic e then ∏ d ∈ e, T.err d (T.arg d R) else 0

def rho (R : RSpace D J F) := ∑ e ∈ (Finset.univ : Finset C).powerset, T.term e R

private lemma prod_bound (f : C → ℝ) (h : ∀ c, |f c| * Fintype.card C ≤ 1/8)
    (s : Finset C) : (∏ c ∈ s, (1 + |f c|)) ≤ 1 + 2 * ∑ c ∈ s, |f c| ∧
    (∑ c ∈ s, |f c|) ≤ 1/8 := by
  have bound (t : Finset C) : (∑ c ∈ t, |f c|) ≤ 1/8 := by
    by_cases hn : Nonempty C
    · have hp : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
      apply le_of_mul_le_mul_right _ hp
      rw [Finset.sum_mul]
      have hi := Finset.sum_le_sum (s:=t) (fun c _ => h c)
      rw [Finset.sum_const,nsmul_eq_mul] at hi
      have hc : (t.card : ℝ) ≤ Fintype.card C := by exact_mod_cast Finset.card_le_univ t
      linarith
    · have he : t = ∅ := Finset.eq_empty_of_forall_notMem fun c _ => hn ⟨c⟩
      rw [he,Finset.sum_empty]
      norm_num
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    refine ⟨?_,bound _⟩
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    nlinarith [ih.1,ih.2,abs_nonneg (f a)]

lemma rho_bound (R : RSpace D J F) : |T.rho R - 1| ≤ 1/4 := by
  let p := (Finset.univ : Finset C).powerset
  let f (c : C) := T.err c (T.arg c R)
  have he : ∅ ∈ p := by simp [p]
  have ht : T.term ∅ R = 1 := by
    have ha : T.Acyclic ∅ := fun b hb hne =>
      False.elim (by obtain ⟨c,hc⟩ := hne; simpa using hb hc)
    simp [term,ha]
  have hs := Finset.sum_erase_add p (fun e => T.term e R) he
  rw [ht] at hs
  change |(∑ e ∈ p, T.term e R) - 1| ≤ _
  rw [← hs,add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu := prod_bound f (fun c => T.small _ _) Finset.univ
  have hu' : (∏ c, (1 + |f c|)) ≤ 1 + 1/4 := by linarith [hu.1,hu.2]
  rw [Finset.prod_one_add,← Finset.sum_erase_add p _ he,Finset.prod_empty] at hu'
  apply le_trans (b:=∑ e ∈ p.erase ∅, ∏ d ∈ e, |f d|)
  · refine Finset.sum_le_sum ?_
    intro e _
    unfold term
    split
    · exact le_of_eq (Finset.abs_prod _ _)
    · rw [abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  · linarith

end Tilt
end BitShare
end
end

/-! ## ShareConditional -/
section
/-! Conditional identity by cancellation against arbitrary centered tests. -/
noncomputable section
open scoped Classical
namespace BitShare.Tilt
variable {C F D J : Type} [Field F] [Fintype F] [Fintype C] [Fintype D]
  [DecidableEq C] [Fintype J] [DecidableEq J]

private lemma vanish (z : J → F) (w : (J → F) → ℝ) (u : (J → F) → F) (f : F → ℝ)
    (hw : ∀ a (t : F), w (a + t • z) = w a) (hu : ∀ a (t : F), u (a + t • z) = u a + t)
    (hf : ∑ t, f t = 0) : ∑ a, w a * f (u a) = 0 := by
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  calc
    _ = ∑ _t : F, ∑ a, w a * f (u a) := by simp [nsmul_eq_mul]
    _ = ∑ t : F, ∑ a, w (a + t • z) * f (u (a + t • z)) := by
      exact Finset.sum_congr rfl fun t _ =>
        (Equiv.sum_comp (Equiv.addRight (t • z)) (fun a => w a * f (u a))).symm
    _ = 0 := by
      simp only [hw,hu]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero ?_
      intro a _
      rw [← Finset.mul_sum]
      have e : ∑ t, f (u a + t) = 0 := (Equiv.sum_comp (Equiv.addLeft (u a)) f).trans hf
      rw [e,mul_zero]

variable (T : Tilt C F D J)

omit [DecidableEq C] [Fintype J] [DecidableEq J] in
private lemma vary (Z : RSpace D J F) (c d : C) (z a : J → F) (t : F) :
    T.arg d (Z - T.shear c (a + t • z)) =
      T.arg d (Z - T.shear c a) - t * (T.q c d * T.A d z) := by
  rw [arg_sub,arg_sub,map_add,map_smul,smul_eq_mul]
  ring

private lemma outgoing (Z : RSpace D J F) (c : C) (f : F → ℝ) (e : Finset C)
    (d : C) (hd : d ∈ e) (hne : c ≠ d) (hq : T.q c d ≠ 0) :
    (∑ a, T.term e (Z - T.shear c a) * f (T.arg c (Z - T.shear c a))) = 0 := by
  by_cases he : T.Acyclic e
  · have n := T.acyclic_bound he
    obtain ⟨z,hz⟩ := T.onto (insert c e) ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right n 1)) (fun i => if i = d then -(T.q c d)⁻¹ else 0)
    have hdz : T.q c d * T.A d z = -1 := by
      rw [hz d (Finset.mem_insert_of_mem hd)]
      simp [hq]
    have fixed (i : C) (hi : i ∈ insert c e) (hid : i ≠ d) (a : J → F) (t : F) :
        T.arg i (Z - T.shear c (a + t • z)) = T.arg i (Z - T.shear c a) := by
      rw [vary,hz i hi]
      simp [hid]
    let w (a : J → F) := (∏ i ∈ e.erase d, T.err i (T.arg i (Z - T.shear c a))) *
      f (T.arg c (Z - T.shear c a))
    have eq (a : J → F) :
        T.term e (Z - T.shear c a) * f (T.arg c (Z - T.shear c a)) =
        w a * T.err d (T.arg d (Z - T.shear c a)) := by
      unfold term w
      rw [ite_eq_left he,← Finset.prod_erase_mul _ _ hd]
      ring
    simp_rw [eq]
    refine vanish z w (fun a => T.arg d (Z - T.shear c a)) (T.err d) ?_ ?_ (T.zero d)
    · intro a t
      unfold w
      rw [fixed c (Finset.mem_insert_self _ _) hne]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i hi
      obtain ⟨hid,hie⟩ := Finset.mem_erase.mp hi
      rw [fixed i (Finset.mem_insert_of_mem hie) hid]
    · intro a t
      rw [vary,hdz]
      ring
  · simp [term,he]

private lemma at_center (Z : RSpace D J F) (c : C) (f : F → ℝ) (e : Finset C)
    (hf : ∑ x, (1 + T.err c x) * f x = 0) (hc : c ∉ e)
    (he : ∀ d ∈ e, T.q c d = 0) :
    ∑ a, (T.term e (Z - T.shear c a) + T.term (insert c e) (Z - T.shear c a)) *
       f (T.arg c (Z - T.shear c a)) = 0 := by
  have fixed (a : J → F) :
      (∏ i ∈ e, T.err i (T.arg i (Z - T.shear c a))) =
        ∏ i ∈ e, T.err i (T.arg i Z) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [arg_sub,he i hi,zero_mul,sub_zero]
  have pair (a : J → F) :
      (T.term e (Z - T.shear c a) + T.term (insert c e) (Z - T.shear c a)) *
        f (T.arg c (Z - T.shear c a)) =
        T.term e Z * ((1 + T.err c (T.arg c (Z - T.shear c a))) *
          f (T.arg c (Z - T.shear c a))) := by
    simp only [term,T.add_sink e c he,Finset.prod_insert hc,fixed]
    split <;> ring
  simp_rw [pair]
  obtain ⟨z,hz⟩ := T.onto {c} (by simp) (fun _ => -1)
  refine vanish z (fun _ => T.term e Z) (fun a => T.arg c (Z - T.shear c a))
    (fun x => (1 + T.err c x) * f x) (fun _ _ => rfl) ?_ hf
  intro a t
  rw [vary,hz c (by simp),diag_q]
  ring

theorem centered (Z : RSpace D J F) (c : C) (f : F → ℝ)
    (hf : ∑ x, (1 + T.err c x) * f x = 0) :
    ∑ a, T.rho (Z - T.shear c a) * f (T.arg c (Z - T.shear c a)) = 0 := by
  have split_rho (R : RSpace D J F) : T.rho R =
      ∑ e ∈ ((Finset.univ : Finset C).erase c).powerset,
        (T.term e R + T.term (insert c e) R) := by
    unfold rho
    rw [Finset.sum_add_distrib,← Finset.sum_powerset_insert (Finset.notMem_erase c _)
      (fun e => T.term e R),Finset.insert_erase (Finset.mem_univ _)]
  simp only [split_rho,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro e he
  have hc : c ∉ e := fun h => Finset.notMem_erase c _ (Finset.mem_powerset.mp he h)
  by_cases hq : ∀ d ∈ e, T.q c d = 0
  · exact T.at_center Z c f e hf hc hq
  · push Not at hq
    obtain ⟨d,hd,hn⟩ := hq
    have hne : c ≠ d := fun h => hc (h ▸ hd)
    simp only [add_mul,Finset.sum_add_distrib]
    rw [T.outgoing Z c f e d hd hne hn,
      T.outgoing Z c f (insert c e) d (Finset.mem_insert_of_mem hd) hne hn,zero_add]

end BitShare.Tilt
end
end

/-! ## ShareMatrix -/
section
/-! The normalized joint sampler for the shift and matrix. -/
noncomputable section
open scoped Classical
namespace BitShare.Tilt
variable {C F D J : Type} [Field F] [Fintype F] [Fintype C] [Fintype D]
  [DecidableEq D] [Fintype J] [DecidableEq J]
variable (T : Tilt C F D J)

abbrev Tape (D J F : Type) := (J → F) × RSpace D J F

def Z (c : C) (a : Tape D J F) := a.2 + T.shear c a.1

def normal := ∑ a : Tape D J F, T.rho a.2

lemma normal_pos : 0 < T.normal := by
  apply Finset.sum_pos (s:=Finset.univ) _ Finset.univ_nonempty
  intro a _
  linarith [(abs_le.mp (T.rho_bound a.2)).1]

def law : Law (Tape D J F) where
  w a := T.rho a.2 / T.normal
  pos a := div_pos (by linarith [(abs_le.mp (T.rho_bound a.2)).1]) T.normal_pos
  sum := by rw [← Finset.sum_div]; exact div_self T.normal_pos.ne'

lemma law_bound (a : Tape D J F) :
    (3 * (Fintype.card (Tape D J F) : ℝ))⁻¹ ≤ T.law.w a := by
  have hn : (0 : ℝ) < Fintype.card (Tape D J F) := by exact_mod_cast Fintype.card_pos
  have hu : T.normal ≤ Fintype.card (Tape D J F) * (5/4:ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _ =>
      show T.rho (Prod.snd (b : Tape D J F)) ≤ (5/4:ℝ) by
        linarith [(abs_le.mp (T.rho_bound b.2)).2])
    simpa [normal,nsmul_eq_mul] using h
  change _ ≤ T.rho a.2 / T.normal
  rw [← one_div,div_le_div_iff₀ (by positivity) T.normal_pos]
  nlinarith [(abs_le.mp (T.rho_bound a.2)).1]

theorem avg_centered [DecidableEq C] (c : C) (g : RSpace D J F → F → ℝ)
    (hg : ∀ Z, ∑ x, (1 + T.err c x) * g Z x = 0) :
    T.law.avg (fun a => g (T.Z c a) (T.arg c a.2)) = 0 := by
  simp only [Law.avg,law,Z,div_mul_eq_mul_div,← Finset.sum_div,Fintype.sum_prod_type]
  apply div_eq_zero_iff.mpr
  left
  have shift (a : J → F) :
      (∑ R, T.rho R * g (R + T.shear c a) (T.arg c R)) =
        ∑ z, T.rho (z - T.shear c a) * g z (T.arg c (z - T.shear c a)) := by
    refine Fintype.sum_equiv (Equiv.addRight (T.shear c a)) _ _ ?_
    intro R
    simp
  simp_rw [shift]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun z _ => T.centered z c (g z) (hg z)

theorem conditional [DecidableEq C] (c : C) (f g : RSpace D J F → F → ℝ)
    (h : ∀ Z, (∑ x, (1 + T.err c x) * f Z x) = ∑ x, (1 + T.err c x) * g Z x) :
    T.law.avg (fun a => f (T.Z c a) (T.arg c a.2)) =
      T.law.avg (fun a => g (T.Z c a) (T.arg c a.2)) := by
  have hh := T.avg_centered c (fun Z x => f Z x - g Z x) fun Z => by
    rw [show (∑ x, (1 + T.err c x) * (f Z x - g Z x)) =
      (∑ x, (1 + T.err c x) * f Z x) - ∑ x, (1 + T.err c x) * g Z x by
        simp only [mul_sub,Finset.sum_sub_distrib], h Z,sub_self]
  simpa only [Law.avg,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using hh

end BitShare.Tilt
end
end

/-! ## InputPadDef -/
section
noncomputable section
namespace BitShare
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

structure Padded (S : Scheme I) (d : ℕ) (ν : (Bit × (I → Fin d → Bit)) → ℝ) : Prop where
  nn (y) : 0 ≤ ν y
  total : ∑ y, ν y = 1
  reads {A : Set I} (ha : S.Reads A) (y z : Bit × (I → Fin d → Bit))
    (hy : 0 < ν y) (hz : 0 < ν z) (he : ∀ i ∈ A, y.2 i = z.2 i) : y.1 = z.1
  hides {A : Set I} (ha : S.Hides A) (s t : Bit) (g : Bit → (↥A → Fin d → Bit) → ℝ) :
    (∑ y, ν y * g (s + y.1) (fun i => y.2 i.val)) = ∑ y, ν y * g (t + y.1) (fun i => y.2 i.val)

end BitShare
end
end

/-! ## ShareSelector -/
section
/-! The public codebook, binary measurements and selected-row algebra.
Every coordinate of an inner share is protected separately. -/
noncomputable section
open scoped Classical
namespace BitShare

abbrev Message (I : Type) (d : ℕ) := Bit × (I → Fin d → Bit)
abbrev Posn (I : Type) (d : ℕ) := Option (I × Fin d)
abbrev Mask (I B : Type) (d : ℕ) := Posn I d → B → Bit

def value {I : Type} {d : ℕ} (m : Message I d) : Posn I d → Bit :=
  fun k => k.elim m.1 fun i => m.2 i.1 i.2

def present {I : Type} {d : ℕ} (A : Set I) (h : Bit) (b : A → Fin d → Bit) :
    Message I d := (h, fun i => if hi : i ∈ A then b ⟨i,hi⟩ else 0)

def Visible {I : Type} {d : ℕ} (A : Set I) : Posn I d → Prop :=
  fun k => k.elim True fun i => i.1 ∈ A

def bonus {I : Type} {d : ℕ} (t : Bit) : Posn I d → Bit :=
  fun k => k.elim t fun _ => 0

def chooseBit (b : Bool) : Bit := if b then 1 else 0

structure Selector (C I F D J B L : Type) (d : ℕ) [Field F] [Fintype F]
    [Fintype C] [Fintype D] [Fintype B] [Fintype I] [DecidableEq I] where
  T : Tilt C F D J
  p : C → B → Bit
  left : C → D → Bool
  right : C → B → Bool
  matched : ∀ c i, T.v c i = if left c i then 1 else 0
  diag : ∀ c, p c ⬝ᵥ (fun i => chooseBit (right c i)) = 1
  cross : ∀ c e, c ≠ e → T.q c e = 0 ∨ p e ⬝ᵥ (fun i => chooseBit (right c i)) = 0
  head : B
  bits : F ↪ (L → Bit)
  G : C → F → Message I d
  ν : C → Message I d → ℝ
  pos : ∀ c a, 0 < ν c (G c a)
  correct : ∀ c (g : Message I d → ℝ),
    ∑ a, (1 + T.err c a) * g (G c a) = (Fintype.card F : ℝ) * ∑ y, ν c y * g y

namespace Selector
open BitShare.Tilt
variable {C I F D J B L : Type} {d : ℕ} [Field F] [Fintype F] [Fintype C]
  [Fintype D] [Fintype B] [Fintype I] [DecidableEq I]
variable (P : Selector C I F D J B L d)

def Y (c : C) (R : RSpace D J F) := P.G c (P.T.arg c R)

def scalar (c e : C) := P.p e ⬝ᵥ (fun i => chooseBit (P.right c i))

def binary (R : RSpace D J F) (k : Posn I d) (b : B) :=
  ∑ e, P.p e b * value (P.Y e R) k

def offset (c : C) (R : RSpace D J F) : Mask I B d :=
  fun k b => chooseBit (P.right c b) * P.binary R k b

lemma offset_sum (c : C) (R : RSpace D J F) (k : Posn I d) :
    ∑ b, P.offset c R k b = ∑ e, P.scalar c e * value (P.Y e R) k := by
  simp only [offset,binary,scalar,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring

variable [DecidableEq C]
def other (c : C) (Z : RSpace D J F) (k : Posn I d) :=
  ∑ e ∈ Finset.univ.erase c, P.scalar c e * value (P.Y e Z) k

lemma selected_sum (c : C) (a : Tape D J F) (k : Posn I d) :
    ∑ b, P.offset c a.2 k b =
    value (P.Y c a.2) k + P.other c (P.T.Z c a) k := by
  rw [offset_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hd : P.scalar c c = 1 := P.diag c
  rw [hd,one_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro e he
  rcases P.cross c e (Finset.mem_erase.mp he).1.symm with hq|hz
  · simp only [Y,Z,Tilt.arg_shear,hq,zero_mul,add_zero]
  · change P.scalar c e = 0 at hz
    simp [hz]

variable [DecidableEq B]
def sendBit (t : Bit) (R : RSpace D J F) (r : Mask I B d)
    (k : Posn I d) (b : B) (w : Bool) :=
  split P.head (bonus t k) (r k) b + chooseBit w * P.binary R k b

omit [DecidableEq C] in
lemma readBit (c : C) (t : Bit) (R : RSpace D J F) (r : Mask I B d) (k : Posn I d) :
    ∑ b, P.sendBit t R r k b (P.right c b) = bonus t k + ∑ b, P.offset c R k b := by
  simp only [sendBit,Finset.sum_add_distrib,sum_split,offset]

omit [DecidableEq C] in
lemma split_adjust (h : Bit) (r a : B → Bit) (b : B) :
    split P.head (h + ∑ i, a i) (r + a) b = split P.head h r b + a b := by
  simp only [split,Pi.add_apply,Finset.sum_add_distrib,add_sub_add_right_eq_sub]
  abel

lemma selected_mask (c : C) (t : Bit) (a : Tape D J F) (r : Mask I B d)
    (k : Posn I d) (b : B) :
    P.sendBit t a.2 r k b (P.right c b) =
      split P.head (bonus t k + (value (P.Y c a.2) k + P.other c (P.T.Z c a) k))
        ((r + P.offset c a.2) k) b := by
  rw [← selected_sum,Pi.add_apply,P.split_adjust]
  rfl

omit [DecidableEq C] [DecidableEq B] in
def row (a : Tape D J F) (i : D) (w : Bool) (j : J) :=
  a.2 i j + if w then a.1 j else 0

omit [DecidableEq C] [DecidableEq B] in
lemma selected_row (c : C) (a : Tape D J F) (i : D) (j : J) :
    row a i (P.left c i) j = P.T.Z c a i j := by
  simp only [row,Z,shear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,P.matched]
  split <;> simp

end Selector
end BitShare
end
end

/-! ## ShareWires -/
section
/-! Correlated assignment to all possible deliveries and the middle-layer view. -/
noncomputable section
open scoped Classical
namespace BitShare.Selector
open BitShare.Tilt Scheme

abbrev Wire (I D J B L : Type) (d : ℕ) :=
  Bool ⊕ ((D × Bool × J × L) ⊕ (Posn I d × B × Bool))

abbrev Coins (I F D J B : Type) (d : ℕ) := Bit × Tape D J F × Mask I B d

variable {C I F D J B L : Type} {d : ℕ} [Field F] [Fintype F] [Fintype C]
  [Fintype D] [Fintype B] [Fintype I] [DecidableEq I] [DecidableEq B]
variable (P : Selector C I F D J B L d)

def assign (s : Bit) (x : Coins I F D J B d) : Wire I D J B L d → Bit
  | .inl true => s
  | .inl false => x.1
  | .inr (.inl (i,w,j,l)) => P.bits (row x.2.1 i w j) l
  | .inr (.inr (k,b,w)) => P.sendBit (s - x.1) x.2.1.2 x.2.2 k b w

def Layer (K : Wire I D J B L d → Scheme I) (A : Set I) (c : C) :=
  (K (.inl false)).Reads A ∧ (K (.inl true)).Hides A ∧
  (∀ i w j l, (K (.inr (.inl (i,w,j,l)))).Works A (w = P.left c i)) ∧
  (∀ k b w, (K (.inr (.inr (k,b,w)))).Works A (Visible A k ∧ w = P.right c b))

variable [DecidableEq C]

def sim (c : C) (q : Bit) (Z : RSpace D J F) (y : Message I d) (r : Mask I B d) :
    Wire I D J B L d → Bit
  | .inl true => 0
  | .inl false => q
  | .inr (.inl (i,_,j,l)) => P.bits (Z i j) l
  | .inr (.inr (k,b,_)) => split P.head (value y k + P.other c Z k) (r k) b

variable {K : Wire I D J B L d → Scheme I} {A : Set I} {c : C}
variable {P}

lemma simulate (h : P.Layer K A c) (s q : Bit) (a : Tape D J F) (r : Mask I B d) :
    Compatible K A (P.assign s (q,a,r))
      (P.sim c q (P.T.Z c a)
        (present A (s-q+(P.Y c a.2).1) (fun i => (P.Y c a.2).2 i.val))
        (r + P.offset c a.2)) := by
  rintro (w|⟨i,w,j,l⟩|⟨k,b,w⟩)
  · cases w
    · exact Or.inl rfl
    · exact Or.inr h.2.1
  · by_cases hw : w = P.left c i
    · subst w
      left
      simp only [assign,sim,P.selected_row]
    · exact Or.inr ((h.2.2.1 i w j l).2 hw)
  · by_cases hw : Visible A k ∧ w = P.right c b
    · obtain ⟨hv,rfl⟩ := hw
      left
      simp only [assign,sim,P.selected_mask]
      rw [← add_assoc]
      have hk : bonus (s-q) k + value (P.Y c a.2) k =
          value (present A (s-q+(P.Y c a.2).1) (fun i => (P.Y c a.2).2 i.val)) k := by
        rcases k with _|⟨i,t⟩
        · rfl
        · change i ∈ A at hv
          simp [bonus,value,present,hv]
      rw [hk]
    · exact Or.inr ((h.2.2.2 k b w).2 hw)

lemma recover (h : P.Layer K A c) (S : Scheme I) (hpad : Padded S d (P.ν c))
    (hr : S.Reads A) (s t : Bit) (x x' : Coins I F D J B d)
    (e : ∀ i, (K i).Reads A → P.assign s x i = P.assign t x' i) : s = t := by
  rcases x with ⟨q,a,r⟩
  rcases x' with ⟨q',a',r'⟩
  have eq : q = q' := e (.inl false) h.1
  subst q'
  have hz : P.T.Z c a = P.T.Z c a' := by
    funext i j
    apply P.bits.injective
    funext l
    have hl := e _ ((h.2.2.1 i (P.left c i) j l).1 rfl)
    simpa only [assign,P.selected_row] using hl
  have hy (k : Posn I d) (hk : Visible A k) :
      bonus (s-q) k + value (P.Y c a.2) k =
        bonus (t-q) k + value (P.Y c a'.2) k := by
    have hb (b : B) := e _ ((h.2.2.2 k b (P.right c b)).1 ⟨hk,rfl⟩)
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => hb b)
    simp only [assign,readBit,selected_sum,hz,← add_assoc,add_left_inj] at hs
    exact hs
  have he : (P.Y c a.2).1 = (P.Y c a'.2).1 := by
    apply hpad.reads hr _ _ (P.pos c _) (P.pos c _)
    intro i hi
    funext j
    simpa [bonus,value,Y] using hy (some (i,j)) hi
  have hn : s - q + (P.Y c a.2).1 = t - q + (P.Y c a'.2).1 := hy none trivial
  simpa [he] using hn

variable [Fintype J] [DecidableEq J] [DecidableEq D] [Fintype L]
variable (P)

def law : Law (Coins I F D J B d) := (Law.unif Bit).prod (P.T.law.prod (Law.unif _))

def build (K : Wire I D J B L d → Scheme I) := deliver K P.law P.assign

variable {P}

omit [DecidableEq C] in
lemma above (h : (K (.inl true)).Reads A) : (P.build K).Reads A :=
  deliver_reads _ _ _ fun _ _ _ _ e => e (.inl true) h

omit [DecidableEq C] in
lemma below (h₀ : (K (.inl false)).Hides A) (h₁ : (K (.inl true)).Hides A) :
    (P.build K).Hides A := by
  apply deliver_hides
  intro s t g hg
  unfold law
  rw [Law.avg_prod,Law.avg_prod]
  rw [← Law.unif_perm (Equiv.addRight (t-s)) (fun q =>
    (P.T.law.prod (Law.unif (Mask I B d))).avg (fun a => g (P.assign t (q,a))))]
  apply Law.avg_congr
  intro q
  apply Law.avg_congr
  intro a
  apply hg
  rintro (w|⟨i,w,j,l⟩|⟨k,b,w⟩)
  · cases w
    · exact Or.inr h₀
    · exact Or.inr h₁
  · exact Or.inl rfl
  · left
    change P.sendBit (s-q) a.1.2 a.2 k b w = P.sendBit (t - (q + (t-s))) a.1.2 a.2 k b w
    rw [show t - (q + (t-s)) = s-q by abel]

lemma middle_reads (h : P.Layer K A c) (S : Scheme I) (hpad : Padded S d (P.ν c))
    (hr : S.Reads A) : (P.build K).Reads A :=
  deliver_reads _ _ _ (P.recover h S hpad hr)

end BitShare.Selector
end
end

/-! ## SharePrivacy -/
section
/-! Exact equality of the full views. We first integrate out the parity masks
by an explicit permutation, then the entire matrix sampler by its conditional law. -/
noncomputable section
open scoped Classical
namespace BitShare.Selector
open BitShare.Tilt Scheme

variable {C I F D J B L : Type} {d : ℕ} [Field F] [Fintype F] [Fintype C]
  [Fintype D] [Fintype B] [Fintype I] [DecidableEq I] [DecidableEq B]
  [DecidableEq C] [Fintype J] [DecidableEq J] [DecidableEq D] [Fintype L]
variable {P : Selector C I F D J B L d} {A : Set I}
  {K : Wire I D J B L d → Scheme I} {c : C}

theorem middle_hides (h : P.Layer K A c) (S : Scheme I) (hpad : Padded S d (P.ν c))
    (hs : S.Hides A) : (P.build K).Hides A := by
  apply deliver_hides
  intro s t g hg
  unfold law
  rw [Law.avg_prod,Law.avg_prod]
  apply Law.avg_congr
  intro q
  let μ := Law.unif (Mask I B d)
  let k (Z : RSpace D J F) (b : Bit) (v : A → Fin d → Bit) :=
    μ.avg fun r => g (P.sim c q Z (present A b v) r)
  let f (u : Bit) (Z : RSpace D J F) (y : Message I d) :=
    k Z (u-q+y.1) (fun i => y.2 i.val)
  have reduce (u : Bit) : (P.T.law.prod μ).avg (fun x => g (P.assign u (q,x))) =
      P.T.law.avg (fun a => f u (P.T.Z c a) (P.G c (P.T.arg c a.2))) := by
    rw [Law.avg_prod]
    apply Law.avg_congr
    intro a
    let y := present A (u-q+(P.Y c a.2).1) (fun i => (P.Y c a.2).2 i.val)
    let φ (r : Mask I B d) := g (P.sim c q (P.T.Z c a) y r)
    change μ.avg _ = μ.avg φ
    refine Eq.trans ?_ (Law.unif_perm (Equiv.addRight (P.offset c a.2)) φ)
    exact Law.avg_congr _ fun r => hg _ _ (P.simulate h u q a r)
  rw [reduce s,reduce t]
  refine P.T.conditional c (fun Z a => f s Z (P.G c a))
    (fun Z a => f t Z (P.G c a)) ?_
  intro Z
  rw [P.correct c (f s Z),P.correct c (f t Z)]
  exact congrArg ((Fintype.card F : ℝ) * ·) (hpad.hides hs (s-q) (t-q) (k Z))

end BitShare.Selector
end
end

/-! ## ShareRoute -/
section
/-! Formula implementation of both choices of every row. At total weight m
a monomial on S is false precisely when at least m+1-|S| other signals are true. -/
noncomputable section
open scoped Classical
namespace BitShare.Selector
open Scheme

variable {I C F D J B L : Type} {n m d : ℕ} [Fintype I] [DecidableEq I]
variable (H : Fin n → Scheme I)

def optionGate (m : ℕ) (s : Finset (Fin n)) (b : Bool) : Scheme I :=
  if b then threshold H s s.card else threshold H sᶜ (m+1-s.card)

def test (s u : Finset (Fin n)) : Bool := decide (s ⊆ u)

def gateShare (k : Posn I d) (S : Scheme I) : Scheme I :=
  k.elim S fun i => meet S (leaf i.1)

def route (m : ℕ) (d : ℕ) (u : D → Finset (Fin n)) (v : B → Finset (Fin n)) :
    Wire I D J B L d → Scheme I
  | .inl true => threshold H Finset.univ (m+1)
  | .inl false => threshold H Finset.univ m
  | .inr (.inl (i,b,_,_)) => optionGate H m (u i) b
  | .inr (.inr (k,i,b)) => gateShare k (optionGate H m (v i) b)

variable {H} {A : Set I} {U : Finset (Fin n)}
omit [DecidableEq I] in
lemma option_works (ha : A.Nonempty) (h : ∀ j, (H j).Works A (j ∈ U))
    (hu : U.card = m) (s : Finset (Fin n)) (b : Bool) :
    (optionGate H m s b).Works A (b = test s U) := by
  have hiff : s.card ≤ (U ∩ s).card ↔ s ⊆ U := by
    constructor
    · intro hp
      have he := Finset.eq_of_subset_of_card_le
        (show U ∩ s ⊆ s from Finset.inter_subset_right) hp
      exact he ▸ (show U ∩ s ⊆ U from Finset.inter_subset_left)
    · intro hp
      rw [Finset.inter_eq_right.mpr hp]
  cases b
  · refine (threshold_works ha U h sᶜ (m+1-s.card)).congr ?_
    have hs : U ∩ sᶜ = U \ s := by ext i; simp
    rw [hs]
    have hc := Finset.card_sdiff_add_card_inter U s
    simp [test,← hiff]
    omega
  · exact (threshold_works ha U h s s.card).congr (by simp [test,hiff])

omit [DecidableEq I] in
lemma gate_works (ha : A.Nonempty) {p : Prop} {S : Scheme I} (h : S.Works A p)
    (k : Posn I d) : (gateShare k S).Works A (Visible A k ∧ p) := by
  rcases k with _|⟨i,j⟩
  · exact h.congr (by simp [Visible])
  · exact (works_meet ha h (works_leaf i)).congr (by simp [Visible,and_comm])

omit [DecidableEq I] in
lemma weight_works (ha : A.Nonempty) (h : ∀ j, (H j).Works A (j ∈ U)) (k : ℕ) :
    (threshold H Finset.univ k).Works A (k ≤ U.card) := by
  simpa using threshold_works ha U h Finset.univ k

variable [Field F] [Fintype F] [Fintype C] [Fintype D] [Fintype B] [DecidableEq B]
  [DecidableEq C] [Fintype J] [DecidableEq J] [DecidableEq D] [Fintype L]

def Routed (S : C → Scheme I) (word : C → Finset (Fin n)) (m : ℕ)
    (H : Fin n → Scheme I) (R : Scheme I) :=
  ∀ (A : Set I) (U : Finset (Fin n)), A.Nonempty →
    (∀ i, (H i).Works A (i ∈ U)) →
    (m < U.card → R.Reads A) ∧ (U.card < m → R.Hides A) ∧
    ∀ c, word c = U →
      ((S c).Reads A → R.Reads A) ∧ ((S c).Hides A → R.Hides A)

theorem routed (P : Selector C I F D J B L d)
    (S : C → Scheme I) (word : C → Finset (Fin n))
    (hm : ∀ c, (word c).card = m) (hp : ∀ c, Padded (S c) d (P.ν c))
    (u : D → Finset (Fin n)) (v : B → Finset (Fin n))
    (hu : ∀ c i, P.left c i = test (u i) (word c))
    (hv : ∀ c i, P.right c i = test (v i) (word c)) :
    Routed S word m H (P.build (route H m d u v)) := by
  intro A U ha h
  have lo := weight_works ha h m
  have hi := weight_works ha h (m+1)
  refine ⟨fun hg => above (hi.1 hg),fun hg => below (lo.2 (by omega)) (hi.2 (by omega)),?_⟩
  intro c he
  subst U
  have hl : P.Layer (route H m d u v) A c := by
    refine ⟨lo.1 (hm c).ge,hi.2 (by rw [hm c]; omega),?_,?_⟩
    · intro i w j l
      rw [hu]
      exact option_works ha h (hm c) (u i) w
    · intro k b w
      rw [hv]
      exact gate_works ha (option_works ha h (hm c) (v b) w) k
  exact ⟨P.middle_reads hl _ (hp c),P.middle_hides hl _ (hp c)⟩

end BitShare.Selector
end
end

/-! ## ShareCost -/
section
/-! A quantitative bound for a selector. No multiplicative factor for the number
of words occurs in either the tape or the deliveries. -/
noncomputable section
open scoped Classical
namespace BitShare.Selector
open Scheme Rate BitShare.Tilt

variable {I C F D J B L : Type} {n m d : ℕ} [Fintype I] [DecidableEq I]

/-- N participants, d bits per participant, w a bound for either monomial row
count, h bits per field element. There are at most w+1 shift coordinates. -/
def tapeBits (N d w h : ℕ) : ℕ := 3 + (h * (w+1) + h * (w+1) * w) + w * (1+N*d)
def wireCount (N d w h : ℕ) : ℕ := 2 + ((w * (2 * ((w+1) * h))) + ((1+N*d) * (w*2)))
def threshCost (n : ℕ) (z : ℝ) := (8 * (((n+1 : ℕ) : ℝ)+1))^(Nat.clog 2 n + 1) * z
def budget (N n d w h : ℕ) (z : ℝ) :=
  1 + (tapeBits N d w h : ℝ) +
    (wireCount N d w h : ℝ) * (3 + threshCost n z + (1 + (N:ℝ)))

omit [DecidableEq I] in
lemma fits_thresh {H : Fin n → Scheme I} {z : ℝ} (hH : ∀ j, Fits (H j) z)
    (hz : 1 + Fintype.card I ≤ z) (s : Finset (Fin n)) {k : ℕ} (hk : k ≤ n+1) :
    Fits (threshold H s k) (threshCost n z) := by
  apply (fits_threshAux hH hz _ s k (Nat.le_pow_clog (by decide : 1 < 2) s.card) hk).mono
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_right₀ (by norm_cast; omega) <|
      Nat.add_le_add_right (Nat.clog_mono_right _ (by simpa using Finset.card_le_univ s)) _
  · linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

omit [DecidableEq I] in
lemma fits_route {H : Fin n → Scheme I} {z : ℝ} (hH : ∀ j, Fits (H j) z)
    (hz : 1 + Fintype.card I ≤ z) (hm : m ≤ n)
    (u : D → Finset (Fin n)) (v : B → Finset (Fin n)) (i : Wire I D J B L d) :
    Fits (route H m d u v i) (3 + threshCost n z + (1 + (Fintype.card I:ℝ))) := by
  have opt (s : Finset (Fin n)) (b : Bool) : Fits (optionGate H m s b) (threshCost n z) := by
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    unfold optionGate
    split <;> exact fits_thresh hH hz _ (by omega)
  have hc : threshCost n z ≤ 3 + threshCost n z + (1 + (Fintype.card I:ℝ)) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  rcases i with b|⟨i,w,j,l⟩|⟨k,i,b⟩
  · cases b <;> exact (fits_thresh hH hz _ (by omega)).mono hc
  · exact (opt _ _).mono hc
  · rcases k with _|⟨i',l⟩
    · exact (opt _ _).mono hc
    · exact fits_meet (opt _ _) (fits_leaf i')

variable [Field F] [Fintype F] [Fintype C] [Fintype D] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J] [DecidableEq D] [Fintype L]
variable {h w : ℕ}

omit [DecidableEq I] [DecidableEq B] [DecidableEq J] [DecidableEq D] in
lemma wire_count (hD : Fintype.card D ≤ w) (hB : Fintype.card B ≤ w)
    (hJ : Fintype.card J ≤ w+1) (hL : Fintype.card L ≤ h) :
    Fintype.card (Wire I D J B L d) ≤ wireCount (Fintype.card I) d w h := by
  simp only [Wire,Posn,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,wireCount]
  rw [Nat.add_comm (Fintype.card I * d)]
  gcongr

omit [Field F] in
lemma coin_count (hD : Fintype.card D ≤ w) (hB : Fintype.card B ≤ w)
    (hJ : Fintype.card J ≤ w+1) (hF : Fintype.card F ≤ 2^h) :
    3 * Fintype.card (Coins I F D J B d) ≤ 2 ^ tapeBits (Fintype.card I) d w h := by
  simp only [Coins,Tape,RSpace,Mask,Posn,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,ZMod.card,tapeBits]
  rw [Nat.add_comm (Fintype.card I * d)]
  rw [pow_add (2:ℕ) (3 + (h * (w+1) + h * (w+1) * w)),pow_add (2:ℕ) 3, pow_add (2:ℕ) (h*(w+1))]
  simp only [pow_mul]
  rw [← mul_assoc 3,← mul_assoc]
  have h₆ : 3 * 2 ≤ 2 ^ 3 := by decide
  gcongr <;> exact Nat.one_le_pow _ _ (by positivity)

omit [Fintype L] in
lemma coins_cost (P : Selector C I F D J B L d)
    (hD : Fintype.card D ≤ w) (hB : Fintype.card B ≤ w)
    (hJ : Fintype.card J ≤ w+1) (hF : Fintype.card F ≤ 2^h)
    (a : Coins I F D J B d) : -lg (P.law.w a) ≤ (tapeBits (Fintype.card I) d w h : ℝ) := by
  have hb : (3 * (Fintype.card (Coins I F D J B d) : ℝ))⁻¹ ≤ P.law.w a := by
    change _ ≤ (Fintype.card Bit : ℝ)⁻¹ * (P.T.law.w a.2.1 * (Fintype.card (Mask I B d) : ℝ)⁻¹)
    have hp := P.T.law_bound a.2.1
    rw [show Fintype.card (Coins I F D J B d) =
      Fintype.card Bit * (Fintype.card (Tape D J F) * Fintype.card (Mask I B d)) by
        rw [Fintype.card_prod,Fintype.card_prod]]
    push_cast
    calc
      _ = (Fintype.card Bit : ℝ)⁻¹ * ((3 * (Fintype.card (Tape D J F) : ℝ))⁻¹ *
          (Fintype.card (Mask I B d) : ℝ)⁻¹) := by simp only [mul_inv]; ring
      _ ≤ _ := by gcongr
  have hz : (0:ℝ) < Fintype.card (Coins I F D J B d) := by exact_mod_cast Fintype.card_pos
  have hh := lg_mono (by positivity) hb
  rw [lg,Real.logb_inv,← lg] at hh
  refine le_trans (b:=lg (3 * (Fintype.card (Coins I F D J B d) : ℝ))) (by linarith) ?_
  rw [← lg_pow_two (tapeBits (Fintype.card I) d w h)]
  exact lg_mono (by positivity) (by exact_mod_cast coin_count (I:=I) (d:=d) hD hB hJ hF)

lemma fits_build (P : Selector C I F D J B L d)
    (hD : Fintype.card D ≤ w) (hB : Fintype.card B ≤ w)
    (hJ : Fintype.card J ≤ w+1) (hL : Fintype.card L ≤ h) (hF : Fintype.card F ≤ 2^h)
    {H : Fin n → Scheme I} {z : ℝ} (hH : ∀ j, Fits (H j) z)
    (hz : 1 + Fintype.card I ≤ z) (hm : m ≤ n)
    (u : D → Finset (Fin n)) (v : B → Finset (Fin n)) :
    Fits (P.build (route H m d u v)) (budget (Fintype.card I) n d w h z) := by
  apply (fits_deliver _ _ P.assign (fits_route hH hz hm u v) (P.coins_cost hD hB hJ hF)).mono
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hz' : 0 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  unfold budget threshCost
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast wire_count (I:=I) (d:=d) hD hB hJ hL

end BitShare.Selector
end
end

/-! ## InputPad -/
section
noncomputable section
namespace BitShare
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem pad_one (S : Scheme I) (d : ℕ) (p : ℝ)
    (hd : ∀ i, Fintype.card (S.Share i) ≤ 2^d) (hp : ∀ a, p ≤ S.law.w a) :
    ∃ ν : (Bit × (I → Fin d → Bit)) → ℝ, Padded S d ν ∧ ∀ y, 0 < ν y → p/2 ≤ ν y := by
  classical
  have emb (i : I) : Nonempty (S.Share i ↪ (Fin d → Bit)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, Bit, ZMod.card] using hd i)
  let E := fun i => Classical.choice (emb i)
  let Y := Bit × (I → Fin d → Bit)
  let pack : Bit × S.Seed → Y := fun a => (a.1, fun i => E i (S.send a.1 a.2 i))
  let w (a : Bit × S.Seed) := S.law.w a.2 / 2
  let ν := fun y : Y => ∑ a with pack a = y, w a
  have hn (a) : 0 ≤ w a := (div_pos (S.law.pos a.2) (by norm_num : (0:ℝ) < 2)).le
  have hw (y : Y) (hy : 0 < ν y) : ∃ a, pack a = y ∧ w a ≤ ν y := by
    have hne : (univ.filter fun a => pack a = y).Nonempty := by
      by_contra! h
      simp [ν,h] at hy
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,(mem_filter.mp ha).2,single_le_sum (fun j _ => hn j) ha⟩
  have hf (g : Y → ℝ) : ∑ y, ν y * g y =
      ∑ b : Bit, S.law.avg (fun a => g (pack (b,a))) / 2 := by
    calc
      _ = ∑ a, w a * g (pack a) := by
        rw [← sum_fiberwise univ pack (fun a => w a * g (pack a))]
        refine sum_congr rfl fun y _ => ?_
        unfold ν
        rw [sum_mul]
        exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ => ?_
        simp only [w,Law.avg,sum_div]
        exact sum_congr rfl fun a _ => by ring
  refine ⟨ν,⟨fun y => sum_nonneg fun a _ => hn a, ?_, ?_, ?_⟩, ?_⟩
  · have h := hf (fun _ => 1)
    simpa [Bit,ZMod.card,nsmul_eq_mul] using h
  · intro A h y z hy hz he
    obtain ⟨⟨b,a⟩,rfl,_⟩ := hw y hy
    obtain ⟨⟨b',a'⟩,rfl,_⟩ := hw z hz
    exact h b b' a a' (funext fun i => (E i.val).injective (he i.val i.property))
  · intro A h s t g
    let ev (b : Bit) (v : S.View A) := g b (fun i => E i.val (v i))
    rw [hf (fun y => g (s+y.1) (fun i => y.2 i.val)),
        hf (fun y => g (t+y.1) (fun i => y.2 i.val))]
    refine Fintype.sum_equiv (Equiv.addLeft (s-t)) _ _ fun b => ?_
    change S.law.avg (fun a => ev (s+b) (S.view A b a)) / 2 =
      S.law.avg (fun a => ev (t+(s-t+b)) (S.view A (s-t+b) a)) / 2
    rw [show t + (s-t+b) = s+b by abel, h b (s-t+b) (ev (s+b))]
  · intro y hy
    obtain ⟨a,_,ha⟩ := hw y hy
    exact le_trans (div_le_div_of_nonneg_right (hp a.2) (by norm_num : (0:ℝ) ≤ 2)) ha

theorem pad {C : Type} (S : C → Scheme I) (d : ℕ) (p : ℝ)
    (hd : ∀ c i, Fintype.card ((S c).Share i) ≤ 2^d) (hp : ∀ c a, p ≤ (S c).law.w a) :
    ∃ ν : C → (Bit × (I → Fin d → Bit)) → ℝ, (∀ c, Padded (S c) d (ν c)) ∧
      ∀ c y, 0 < ν c y → p/2 ≤ ν c y := by
  choose ν hh hw using fun c => pad_one (S c) d p (hd c) (hp c)
  exact ⟨ν,hh,hw⟩

end BitShare
end
end

/-! ## InputRound -/
section
noncomputable section
namespace BitShare.Input
open Finset

private theorem integral_parts {Y : Type} [Fintype Y] (w : Y → ℝ) (M : ℕ)
    (hp : ∀ y, 0 ≤ w y) (ht : ∑ y, w y = M) :
    ∃ k : Y → ℕ, (∑ y, k y) = M ∧ (∀ y, |w y - k y| ≤ 1) ∧
      (∀ y, 0 < k y → 0 < w y) := by
  classical
  let l := fun y => ⌊w y⌋₊
  let s := univ.filter fun y => 0 < w y
  have hlo : (∑ y, l y) ≤ M := by
    have h : (∑ y, (l y : ℝ)) ≤ M := ht ▸ (sum_le_sum (s := univ)
      (fun y _ => show (l y : ℝ) ≤ w y from Nat.floor_le (hp y)))
    exact_mod_cast h
  have hhi : M ≤ (∑ y, l y) + s.card := by
    have h : (M : ℝ) ≤ ∑ y, ((l y : ℝ) + if y ∈ s then (1 : ℝ) else 0) := by
      rw [← ht]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : 0 < w y
      · rw [ite_eq_left (show y ∈ s from mem_filter.mpr ⟨mem_univ _,hy⟩)]
        exact le_of_lt (Nat.lt_floor_add_one _)
      have hw : w y = 0 := le_antisymm (le_of_not_gt hy) (hp _)
      simp [s,l,hw]
    rw [sum_add_distrib, ← sum_filter] at h
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  obtain ⟨t,hs,hc⟩ := Finset.exists_subset_card_eq (s:=s) (n:=M-∑ y, l y) (by omega)
  refine ⟨fun y => l y + if y ∈ t then 1 else 0, ?_, ?_, ?_⟩
  · rw [sum_add_distrib, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
    omega
  · intro y
    have hl : (l y : ℝ) ≤ w y := Nat.floor_le (hp _)
    have hu : w y < (l y : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only
    split <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  · intro y hy
    by_contra! hn
    have hw := le_antisymm hn (hp y)
    have ht' : y ∉ t := fun hy' => by simpa [s,hw] using hs hy'
    simp [ht',l,hw] at hy

private theorem sample {Y F : Type} [Fintype Y] [Fintype F]
    (w : Y → ℝ) (N : ℕ) (hn : 0 < N) (hp : ∀ y, 0 ≤ w y)
    (ht : ∑ y, w y = Fintype.card F) (hm : ∀ y, 0 < w y → 16 * (N : ℝ) ≤ w y) :
    ∃ (G : F → Y) (e : F → ℝ), (∑ a, e a) = 0 ∧
      (∀ a, |e a| * N ≤ 1/8) ∧
      (∀ g : Y → ℝ, ∑ a, (1 + e a) * g (G a) = ∑ y, w y * g y) ∧
      ∀ a, 0 < w (G a) := by
  classical
  obtain ⟨k,hk,ha,hpos⟩ := integral_parts w _ hp ht
  let T := (Σ y, Fin (k y))
  let b : F ≃ T := Fintype.equivOfCardEq (by simp [T,Fintype.card_sigma,hk])
  let v (y : Y) := w y / (k y : ℝ) - 1
  let G (a : F) := (b a).1
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hs (g : Y → ℝ) : (∑ a, (1 + v (G a)) * g (G a)) = ∑ y, w y * g y := by
    rw [Fintype.sum_equiv b _ (fun z => (1 + v z.1) * g z.1) (fun _ => rfl), Fintype.sum_sigma]
    refine sum_congr rfl fun y _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, v, add_sub_cancel]
    by_cases he : k y = 0
    · have hw : w y = 0 := by
        by_contra hne
        have hp' := hm y (lt_of_le_of_ne (hp y) (Ne.symm hne))
        have hb := (abs_le.mp (ha y)).2
        rw [he, Nat.cast_zero] at hb
        linarith
      simp [he,hw]
    have hne : (k y : ℝ) ≠ 0 := by exact_mod_cast he
    field_simp
  refine ⟨G, fun a => v (G a), ?_, ?_, hs, fun a => hpos _ (Nat.pos_of_ne_zero
    (by exact (Fin.pos (b a).2).ne'))⟩
  · have h := hs (fun _ => 1)
    simp only [mul_one, ht, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  · intro a
    let y := G a
    have hk' : 0 < k y := Fin.pos (b a).2
    have hkp : 0 < (k y : ℝ) := by exact_mod_cast hk'
    have hmn := hm y (hpos _ hk')
    have hb := ha y
    have hkN : (8:ℝ) * N ≤ k y := by linarith [(abs_le.mp hb).2]
    change |w y / (k y : ℝ) - 1| * N ≤ 1/8
    rw [div_sub_one hkp.ne', abs_div, abs_of_pos hkp, div_mul_eq_mul_div, div_le_iff₀ hkp]
    nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) N)]

theorem round {C F Y : Type} [Fintype C] [Nonempty C] [Fintype F] [Nonempty F] [Fintype Y]
    (ν : C → Y → ℝ) (hp : ∀ c y, 0 ≤ ν c y) (ht : ∀ c, ∑ y, ν c y = 1)
    (hm : ∀ c y, 0 < ν c y → 16 * (Fintype.card C : ℝ) ≤ Fintype.card F * ν c y) :
    ∃ (G : C → F → Y) (err : C → F → ℝ), (∀ c, ∑ a, err c a = 0) ∧
      (∀ c a, |err c a| * Fintype.card C ≤ 1/8) ∧
      (∀ c (g : Y → ℝ), ∑ a, (1 + err c a) * g (G c a) =
          Fintype.card F * ∑ y, ν c y * g y) ∧ ∀ c a, 0 < ν c (G c a) := by
  have hF : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  choose G e h₀ h₁ h₂ h₃ using fun c => sample (F:=F)
    (fun y => (Fintype.card F : ℝ) * ν c y) (Fintype.card C) Fintype.card_pos
    (fun y => mul_nonneg hF.le (hp c y)) (by rw [← mul_sum, ht, mul_one])
    (fun y h => hm c y (pos_of_mul_pos_right h hF.le))
  exact ⟨G,e,h₀,h₁,fun c g => by simpa only [mul_sum,mul_assoc] using h₂ c g,
    fun c a => pos_of_mul_pos_right (h₃ c a) hF.le⟩

end BitShare.Input
end
end

/-! ## InputSeed -/
section
open Finset Polynomial
noncomputable section
namespace BitShare.Input

theorem seed {C F : Type} [Fintype C] [Field F] [Fintype F]
    (h : Fintype.card C ≤ Fintype.card F) (n : ℕ) :
    ∃ A : C → (Fin n → F) →ₗ[F] F, ∀ (s : Finset C), s.card ≤ n →
      ∀ f : C → F, ∃ z, ∀ c ∈ s, A c z = f c := by
  classical
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le h
  let A : C → (Fin n → F) →ₗ[F] F := fun c =>
    { toFun := fun z => ∑ i, z i * (x c)^i.val
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc] }
  refine ⟨A, ?_⟩
  intro s hs f
  let P := Lagrange.interpolate s x f
  refine ⟨fun i => P.coeff i.val, ?_⟩
  intro c hc
  have hi : Set.InjOn x ↑s := x.injective.injOn
  have hp : P.natDegree < n := by
    by_cases hz : P = 0
    · rw [hz, natDegree_zero]
      exact lt_of_lt_of_le (card_pos.mpr ⟨_, hc⟩) hs
    exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt hz).mpr
      (Lagrange.degree_interpolate_lt f hi)) hs
  change (∑ i : Fin n, P.coeff i.val * (x c)^i.val) = _
  rw [← Finset.sum_range (f := fun i => P.coeff i * (x c)^i), ← eval_eq_sum_range' hp]
  exact Lagrange.eval_interpolate_at_node f hi hc

end BitShare.Input
end
end

/-! ## InputWord -/
section
namespace BitShare
abbrev Word (n m : ℕ) := ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n)))
end BitShare
end

/-! ## InputVectors -/
section
noncomputable section
namespace BitShare.Input
open Finset

/-- If there is a carry while adding a number to p^j - 1, Lucas' first
digit recursion kills the binomial coefficient. -/
theorem carry {p : ℕ} [Fact p.Prime] (j a : ℕ)
    (h : ¬ p ∣ (a+(p^j-1)).choose (p^j-1)) : p^j ∣ a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have hp := (Fact.out : p.Prime).pos
    have hpow : 1 ≤ p^j := by exact Nat.one_le_pow _ _ hp
    let m := p^j - 1
    have e : p^(j+1)-1 = (p-1) + p*m := by
      have he : p^j = m+1 := by unfold m; omega
      rw [pow_succ', he, mul_add, mul_one]
      omega
    rw [e] at h
    have hx := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=p) (n:=a+(p-1+p*m)) (k:=p-1+p*m)
    have hm : (p-1+p*m)%p = p-1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hd : (p-1+p*m)/p = m := by rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega), zero_add]
    rw [hm,hd] at hx
    have ha : p ∣ a := by
      by_contra he
      have ha' : a%p ≠ 0 := fun he' => he (Nat.dvd_of_mod_eq_zero he')
      have hu : a%p < p := Nat.mod_lt _ hp
      have hs : (a+(p-1+p*m))%p < p-1 := by
        rw [← add_assoc, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_of_lt (show p-1 < p by omega)]
        rw [show a%p + (p-1) = p + (a%p-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.choose_eq_zero_of_lt hs,zero_mul] at hx
      exact h (Nat.modEq_zero_iff_dvd.mp hx)
    obtain ⟨b,rfl⟩ := ha
    have hy : (p*b+(p-1+p*m))/p = b + m := by
      rw [show p*b+(p-1+p*m) = p-1+p*(b+m) by ring,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hy] at hx
    rw [pow_succ']
    refine mul_dvd_mul_left p (ih b ?_)
    intro hf
    exact h (Nat.modEq_zero_iff_dvd.mp (hx.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hf _))))

abbrev Coord (n r : ℕ) := Σ i : Fin (r+1), ↥(powersetCard i.val (univ : Finset (Fin n)))

variable {n : ℕ}
def evalV (F : Type) [Field F] (r : ℕ) (c : Finset (Fin n)) (i : Coord n r) : F :=
  if i.2.val ⊆ c then 1 else 0
def coeffU (F : Type) [Field F] (r : ℕ) (d : Finset (Fin n)) (i : Coord n r) : F :=
  if Disjoint i.2.val d then (r.choose i.1.val : F) else 0

theorem value (F : Type) [Field F] (r : ℕ) (c : Finset (Fin n)) (i : Coord n r) :
    evalV F r c i = 0 ∨ evalV F r c i = 1 := by unfold evalV; split <;> simp

theorem dot (F : Type) [Field F] (r : ℕ) (c d : Finset (Fin n)) :
    coeffU F r d ⬝ᵥ evalV F r c = (((c \ d).card + r).choose r : F) := by
  classical
  unfold dotProduct
  rw [Fintype.sum_sigma, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (c \ d).card.choose i * r.choose j)]
  push_cast
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  rw [Nat.choose_symm hr]
  let s := powersetCard i.val (univ : Finset (Fin n))
  let g (a : Finset (Fin n)) : F := if a ⊆ (c \ d) then (r.choose i.val : F) else 0
  have hh : (∑ a : ↥s, coeffU F r d ⟨i,a⟩ * evalV F r c ⟨i,a⟩) = ∑ a ∈ s, g a := by
    rw [Finset.sum_subtype s (p:=fun x => x ∈ s) (fun _ => Iff.rfl) g]
    refine sum_congr rfl fun a _ => ?_
    have iff' : a.val ⊆ c \ d ↔ a.val ⊆ c ∧ Disjoint a.val d := by
      simp only [Finset.disjoint_left,Finset.subset_iff,mem_sdiff]
      grind
    by_cases hc : a.val ⊆ c <;> by_cases hd : Disjoint a.val d <;>
      simp [coeffU, evalV, g, iff',hc,hd]
  change (∑ a : ↥s, coeffU F r d ⟨i,a⟩ * evalV F r c ⟨i,a⟩) = _
  rw [hh]
  unfold g
  rw [← sum_filter]
  have he : s.filter (fun a => a ⊆ c \ d) = powersetCard i.val (c \ d) := by
    ext a
    simp [s,mem_powersetCard, and_comm]
  rw [he, sum_const, card_powersetCard,nsmul_eq_mul]

theorem diagonal (F : Type) [Field F] (r : ℕ) (c : Finset (Fin n)) :
    coeffU F r c ⬝ᵥ evalV F r c = 1 := by simp [dot]

theorem matching (F : Type) [Field F] [CharP F 3] (j k : ℕ)
    (h : n < 2^j * 3^k) (c d : Finset (Fin n)) (he : c.card = d.card) (hne : c ≠ d) :
    coeffU F (3^k-1) d ⬝ᵥ evalV F (3^k-1) c = 0 ∨
      coeffU (ZMod 2) (2^j-1) d ⬝ᵥ evalV (ZMod 2) (2^j-1) c = 0 := by
  rw [dot,dot,CharP.cast_eq_zero_iff F 3,CharP.cast_eq_zero_iff (ZMod 2) 2]
  by_contra! hno
  have hdiv := ((show Nat.Coprime 2 3 by decide).pow j k).mul_dvd_of_dvd_of_dvd
    (carry j _ hno.2) (carry k _ hno.1)
  have hpos : 0 < (c \ d).card := by
    by_contra! hc
    have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (c \ d).card = 0))
    exact hne (eq_of_subset_of_card_le hs he.ge)
  have hl : (c \ d).card ≤ n := by simpa using card_le_univ (c \ d)
  exact (not_le_of_gt h) (le_trans (Nat.le_of_dvd hpos hdiv) hl)

end BitShare.Input
end
end

/-! ## InputSize -/
section
namespace BitShare.Input
open Finset

lemma coord_bound (n r : ℕ) : Fintype.card (Coord n r) ≤ (n+2)^r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  rw [← Finset.sum_range (f:=fun i => n.choose i)]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h : n.choose (r+1) ≤ n*(n+2)^r := by
      apply (Nat.choose_le_pow _ _).trans
      rw [pow_succ']
      gcongr
      omega
    apply (Nat.add_le_add ih h).trans
    rw [pow_succ', add_mul]
    omega

lemma clog_bound {b : ℕ} (hb : 1 < b) (v : ℕ) :
    b ^ Nat.clog b (v+1) ≤ b*(v+1) := by
  apply (Nat.pow_le_pow_right (show 0 < b by omega)
    ((Nat.clog_le_iff_le_pow hb).mpr (Nat.lt_pow_succ_log_self hb (v+1)).le)).trans
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (by omega))

theorem params {n v : ℕ} (hn : n ≤ v^2) :
    ∃ j k : ℕ, n < 2^j * 3^k ∧
      Fintype.card (Coord n (2^j-1)) ≤ (n+2)^(3*(v+1)) ∧
      Fintype.card (Coord n (3^k-1)) ≤ (n+2)^(3*(v+1)) := by
  refine ⟨Nat.clog 2 (v+1),Nat.clog 3 (v+1), ?_,?_,?_⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (v+1))
      (Nat.le_pow_clog (by decide : 1 < 3) (v+1)))
    nlinarith
  · apply (coord_bound _ _).trans
    have h := clog_bound (b:=2) (by decide) v
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · apply (coord_bound _ _).trans
    have h := clog_bound (b:=3) (by decide) v
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem weight {n m l : ℕ} {F : Type} [Fintype F] (hf : Fintype.card F = 3^(5+n+l)) :
    Fintype.card (Word n m) ≤ Fintype.card F ∧
    (16:ℝ) * Fintype.card (Word n m) ≤ Fintype.card F * ((2:ℝ)⁻¹^l/2) ∧
    Fintype.card F ≤ 2^(2*(5+n+l)) := by
  have hc : Fintype.card (Word n m) ≤ 2^n := by
    simpa [Word,card_powersetCard] using Nat.choose_le_two_pow n m
  have he : 2^(5+n+l) ≤ Fintype.card F := by rw [hf]; gcongr; norm_num
  refine ⟨hc.trans ((Nat.pow_le_pow_right (by decide) (by omega : n ≤ 5+n+l)).trans he),?_,?_⟩
  · have ht : (2:ℝ)^(5+n+l) ≤ Fintype.card F := by exact_mod_cast he
    have hc' : (Fintype.card (Word n m) : ℝ) ≤ 2^n := by exact_mod_cast hc
    rw [inv_pow]
    field_simp
    rw [pow_add,pow_add] at ht
    nlinarith [mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ 2^l)]
  · rw [hf, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _

end BitShare.Input
end

/-! ## ShareSelect -/
section
/-! Fully instantiated one-word selection over finite fields. -/
noncomputable section
open scoped Classical
namespace BitShare
open Selector Rate Input

variable {I : Type} [Fintype I] [DecidableEq I] {n m l d v : ℕ}

lemma word_card (c : Word n m) : c.val.card = m := (Finset.mem_powersetCard.mp c.property).2

lemma word_nonempty (h : m ≤ n) : Nonempty (Word n m) := by
  obtain ⟨s,hs,hs'⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin n)) (n:=m) (by simpa using h)
  exact ⟨s,Finset.mem_powersetCard.mpr ⟨hs,hs'⟩⟩

def firstCoord (n r : ℕ) : Coord n r :=
  ⟨⟨0,by omega⟩,∅,by simp⟩

def rowSet {n r : ℕ} (i : Coord n r) := i.2.val

private lemma eval_test (F : Type) [Field F] (r : ℕ)
    (c : Finset (Fin n)) (i : Coord n r) :
    evalV F r c i = if test (rowSet i) c then 1 else 0 := by
  by_cases h : i.2.val ⊆ c <;> simp [evalV,test,rowSet,h]

lemma book {F : Type} [Field F] [Fintype F] [CharP F 3]
    (S : Word n m → Scheme I) (hm : m ≤ n)
    (hp : ∀ c a, (2:ℝ)⁻¹ ^ l ≤ (S c).law.w a)
    (hd : ∀ c i, Fintype.card ((S c).Share i) ≤ 2^d)
    (hf : Fintype.card F = 3^(5+n+l)) (j k : ℕ) (hk : n < 2^j * 3^k) :
    ∃ P : Selector (Word n m) I F (Coord n (3^k-1))
        (Fin (Fintype.card (Coord n (3^k-1))+1)) (Coord n (2^j-1)) (Fin (2*(5+n+l))) d,
      (∀ c, Padded (S c) d (P.ν c)) ∧
      (∀ c i, P.left c i = test (rowSet i) c.val) ∧
      (∀ c i, P.right c i = test (rowSet i) c.val) := by
  let := word_nonempty hm
  obtain ⟨hc,hp',hb⟩ := Input.weight (m:=m) hf
  obtain ⟨ν,hν,hw⟩ := pad S d ((2:ℝ)⁻¹ ^ l) hd hp
  obtain ⟨G,err,h₀,h₁,h₂,h₃⟩ := Input.round (F:=F) ν
    (fun c => (hν c).nn) (fun c => (hν c).total)
    (fun c y hy => hp'.trans (mul_le_mul_of_nonneg_left (hw c y hy) (by positivity)))
  obtain ⟨A,ha⟩ := Input.seed hc (Fintype.card (Coord n (3^k-1))+1)
  let T : Tilt (Word n m) F (Coord n (3^k-1)) (Fin (Fintype.card (Coord n (3^k-1))+1)) :=
    { u := fun c => coeffU F (3^k-1) c.val
      v := fun c => evalV F (3^k-1) c.val
      diag := fun c => Input.diagonal _ _ _
      A := A
      onto := ha
      err := err
      zero := h₀
      small := h₁ }
  obtain ⟨bits⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card (Fin (2*(5+n+l)) → Bit) by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact hb)
  have hy (c : Word n m) :
      (fun i : Coord n (2^j-1) => chooseBit (test (rowSet i) c.val)) =
      evalV Bit (2^j-1) c.val := funext fun i => (eval_test _ _ _ i).symm
  refine ⟨{ T := T
            p := fun c => coeffU Bit (2^j-1) c.val
            left := fun c i => test (rowSet i) c.val
            right := fun c i => test (rowSet i) c.val
            matched := fun _ _ => eval_test _ _ _ _
            diag := ?_
            cross := ?_
            head := firstCoord _ _
            bits := bits
            G := G
            ν := ν
            pos := h₃
            correct := h₂ },hν,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro c
    rw [hy]
    exact Input.diagonal _ _ _
  · intro c e hne
    rw [hy]
    exact Input.matching F j k hk c.val e.val ((word_card c).trans (word_card e).symm)
      (fun he => hne (Subtype.ext he))

def selectCost (N n d l v : ℕ) (z : ℝ) :=
  Selector.budget N n d ((n+2)^(3*(v+1))) (2*(5+n+l)) z

set_option maxHeartbeats 1200000 in
theorem select (H : Fin n → Scheme I) (S : Word n m → Scheme I)
    (hm : m ≤ n) (hn : n ≤ v^2) (hp : ∀ c a, (2:ℝ)⁻¹ ^ l ≤ (S c).law.w a)
    (hd : ∀ c i, Fintype.card ((S c).Share i) ≤ 2^d)
    {z : ℝ} (hH : ∀ i, Fits (H i) z) (hz : 1 + Fintype.card I ≤ z) :
    ∃ R : Scheme I, Routed S Subtype.val m H R ∧
      Fits R (selectCost (Fintype.card I) n d l v z) := by
  obtain ⟨j,k,hjk,hj,hk⟩ := Input.params hn
  let F := GaloisField 3 (5+n+l)
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = 3^(5+n+l) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (by omega)
  obtain ⟨P,ha,hl,hr⟩ := book (F:=F) S hm hp hd hf j k hjk
  exact ⟨_, P.routed (H:=H) S Subtype.val word_card ha rowSet rowSet hl hr,
    P.fits_build hk hj (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin])
      (Input.weight (m:=m) hf).2.2 hH hz hm rowSet rowSet⟩

end BitShare
end
end

/-! ## ShareIterate -/
section
/-! A child cost C gives both inputs to selection at ceiling C, even when
different seeds produce the same shares. -/
noncomputable section
namespace BitShare
open Rate

variable {I : Type} [Fintype I] {S : Scheme I} {x : ℝ}

lemma Rate.Fits.parts (h : Fits S x) (a : S.Seed) :
    (∑ i, lg (Fintype.card (S.Share i))) ≤ x ∧ -lg (S.law.w a) ≤ x := by
  have ht : S.law.w a ≤ 1 :=
    (Finset.single_le_sum (f:=S.law.w) (fun i _ => (S.law.pos i).le)
      (Finset.mem_univ a)).trans_eq S.law.sum
  have hp : 0 ≤ ∑ i, lg (Fintype.card (S.Share i)) :=
    Finset.sum_nonneg fun i _ => lg_nat (share_pos S i)
  constructor <;> linarith only [h a,lg_mono (S.law.pos a) ht,lg_one,hp]

private lemma exp_ceil {a : ℝ} (ha : 0 < a) (h : lg a ≤ x) : a ≤ 2 ^ ⌈x⌉₊ := by
  have hh := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) ha).mp
    (h.trans (Nat.le_ceil x))
  rwa [Real.rpow_natCast] at hh

lemma Rate.Fits.share_card (h : Fits S x) (i : I) :
    Fintype.card (S.Share i) ≤ 2 ^ ⌈x⌉₊ := by
  have hu := (Finset.single_le_sum (f:=fun j => lg (Fintype.card (S.Share j)))
    (fun j _ => lg_nat (share_pos S j)) (Finset.mem_univ i)).trans
    (h.parts (seed_nonempty S).some).1
  exact_mod_cast exp_ceil (by exact_mod_cast share_pos S i) hu

lemma Rate.Fits.seed_mass (h : Fits S x) (a : S.Seed) :
    (2:ℝ)⁻¹ ^ ⌈x⌉₊ ≤ S.law.w a := by
  rw [inv_pow]
  have hu : lg (S.law.w a)⁻¹ ≤ x := by
    rw [lg,Real.logb_inv]
    exact (h.parts a).2
  have hh := exp_ceil (inv_pos.mpr (S.law.pos _)) hu
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (S.law.pos a)) hh

theorem select_fits [DecidableEq I] {n m v : ℕ} (H : Fin n → Scheme I)
    (S : Word n m → Scheme I) (hm : m ≤ n) (hn : n ≤ v^2) (hS : ∀ c, Fits (S c) x)
    {z : ℝ} (hH : ∀ i, Fits (H i) z) (hz : 1 + Fintype.card I ≤ z) :
    ∃ R : Scheme I, Selector.Routed S Subtype.val m H R ∧
      Fits R (selectCost (Fintype.card I) n ⌈x⌉₊ ⌈x⌉₊ v z) :=
  BitShare.select H S hm hn (fun c => (hS c).seed_mass)
    (fun c => (hS c).share_card) hH hz

end BitShare
end
end

/-! ## ShareFactor -/
section
/-! Linear cost in the largest child, with an explicit overhead for the entire
construction. The bound is intentionally loose. -/
noncomputable section
namespace BitShare
open Selector Rate

def scale (n v : ℕ) (z : ℝ) := ((n:ℝ)+2)^(3*(v+1)) * threshCost n z
def factor (n v : ℕ) (z : ℝ) := 256 * scale n v z ^ 4

lemma scale_bounds (n v : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (n:ℝ)+2 ≤ scale n v z ∧ z ≤ scale n v z ∧
    ((n:ℝ)+2)^(3*(v+1)) ≤ scale n v z ∧ threshCost n z ≤ scale n v z := by
  have h₁ : (n:ℝ)+2 ≤ ((n:ℝ)+2)^(3*(v+1)) :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by omega)
  have h₂ : z ≤ threshCost n z := by
    unfold threshCost
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have h₃ : 1 ≤ ((n:ℝ)+2)^(3*(v+1)) := by
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht := hz.trans h₂
  have hs := le_mul_of_one_le_right (le_trans zero_le_one h₃) ht
  have hu := le_mul_of_one_le_left (le_trans zero_le_one ht) h₃
  exact ⟨h₁.trans hs,h₂.trans hu,hs,hu⟩

lemma selectCost_linear {N n v : ℕ} {x z : ℝ} (hx : 1 ≤ x) (hz : 1 + N ≤ z) :
    selectCost N n ⌈x⌉₊ ⌈x⌉₊ v z ≤ factor n v z * x := by
  let a := scale n v z
  let w := ((n:ℝ)+2)^(3*(v+1))
  obtain ⟨hn,hz',hw,ht⟩ := scale_bounds n v (show 1 ≤ z by
    linarith [Nat.cast_nonneg (α:=ℝ) N])
  change (n:ℝ)+2 ≤ a at hn
  change z ≤ a at hz'
  change w ≤ a at hw
  change threshCost n z ≤ a at ht
  have hN := hz.trans hz'
  have ha : 1 ≤ a := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have ha' : 0 ≤ a := by linarith
  have hx' : 0 ≤ x := by linarith
  have hx₁ : a ≤ a*x := le_mul_of_one_le_right ha' hx
  have hx₂ : x ≤ a*x := le_mul_of_one_le_left hx' ha
  have hq : (⌈x⌉₊:ℝ) ≤ 2*x := by linarith [(Nat.ceil_lt_add_one hx').le]
  have hv : 1+(N:ℝ)*⌈x⌉₊ ≤ 3*a*x := by
    have hm : (N:ℝ)*⌈x⌉₊ ≤ a*(2*x) := by gcongr; linarith
    linarith
  have hu : w+1 ≤ 2*a := by linarith
  have hwp : 0 ≤ w := by unfold w; positivity
  have htp : 0 ≤ threshCost n z := by
    have hz₀ : 0 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    unfold threshCost
    positivity
  unfold selectCost Selector.budget tapeBits wireCount
  push_cast
  change 1 + (3 + (2*(5+(n:ℝ)+⌈x⌉₊)*(w+1) + 2*(5+(n:ℝ)+⌈x⌉₊)*(w+1)*w) +
    w*(1+(N:ℝ)*⌈x⌉₊)) + (2 + (w*(2*((w+1)*(2*(5+(n:ℝ)+⌈x⌉₊)))) +
    (1+(N:ℝ)*⌈x⌉₊)*(w*2))) * (3 + threshCost n z + (1+(N:ℝ))) ≤ 256*a^4*x
  have hh' : 2*(5+(n:ℝ)+⌈x⌉₊) ≤ 8*a*x := by
    have h₂ : 2 ≤ a := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hr : 2*x ≤ a*x := by gcongr
    linarith
  calc
    _ ≤ 1 + (3 + (8*a*x*(2*a) + 8*a*x*(2*a)*a) + a*(3*a*x)) +
          (2 + (a*(2*((2*a)*(8*a*x))) + (3*a*x)*(a*2))) * (3+a+a) := by
      gcongr
    _ ≤ _ := by
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 2 ≤ 4)) hx'
      have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 3 ≤ 4)) hx'
      have h₄ := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : (4:ℕ) ≠ 0)) hx'
      linarith only [h₂,h₃,h₄,ha,hx₁]

theorem select_linear {I : Type} [Fintype I] [DecidableEq I] {n m v : ℕ} {x z : ℝ}
    (H : Fin n → Scheme I) (S : Word n m → Scheme I) (hm : m ≤ n) (hn : n ≤ v^2)
    (hx : 1 ≤ x) (hS : ∀ c, Fits (S c) x)
    (hH : ∀ i, Fits (H i) z) (hz : 1 + Fintype.card I ≤ z) :
    ∃ R : Scheme I, Routed S Subtype.val m H R ∧ Fits R (factor n v z * x) := by
  obtain ⟨R,hr,hc⟩ := select_fits H S hm hn hS hH hz
  exact ⟨R,hr,hc.mono (selectCost_linear hx hz)⟩

end BitShare
end
end

/-! ## ShareLog -/
section
/-! The logarithm of the selector overhead at the padded block sizes. -/
noncomputable section
namespace BitShare
open Rate

variable {n k : ℕ} {z : ℝ}

lemma log_clog (hk : 0 < k) (hn : n ≤ 2 * block k) :
    (Nat.clog 2 n : ℝ) ≤ 18*k ∧ lg ((n:ℝ)+2) ≤ 18*k := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (n:ℝ) + 2 ≤ 1024*k^8 := by
    unfold block at hn
    have h : (n:ℝ) ≤ 2*(200*(k:ℝ)^6) := by exact_mod_cast hn
    linarith only [h,pow_le_pow_right₀ h₁ (by decide : 6 ≤ 8),
      show (1:ℝ) ≤ (k:ℝ)^8 from one_le_pow₀ h₁]
  have h₃ := lg_small hk (a:=(n:ℝ)+2) (by positivity) h₂
  have h₄ : (n:ℝ) + 2 ≤ 2^(18*k : ℕ) := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < (n:ℝ)+2)).mp
        (show lg ((n:ℝ)+2) ≤ ((18*k : ℕ):ℝ) by simpa using h₃)
    rwa [Real.rpow_natCast] at h
  have h₅ : n ≤ 2^(18*k) := by exact_mod_cast (by linarith : (n:ℝ) ≤ 2^(18*k : ℕ))
  exact ⟨by exact_mod_cast Nat.clog_le_of_le_pow h₅,h₃⟩

lemma log_threshold (hk : 0 < k) (hn : n ≤ 2 * block k) (hz : 0 < z) :
    lg (Selector.threshCost n z) ≤ 400*(k:ℝ)^4 + lg z := by
  obtain ⟨h₁,h₂⟩ := log_clog hk hn
  have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₄ : ((Nat.clog 2 n:ℝ)+1) ≤ 19*k := by linarith
  have h₅ : lg (8*((n:ℝ)+2)) ≤ 21*k := by
    rw [show (8:ℝ) = 2^3 by norm_num, lg_mul (by norm_num) (by positivity),lg_pow_two]
    push_cast
    linarith
  have h₆ := mul_le_mul h₄ h₅
    (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    (by positivity)
  unfold Selector.threshCost
  rw [lg_mul (by positivity) hz, lg,Real.logb_pow,← lg]
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  linarith only [h₆,pow_le_pow_right₀ h₃ (by decide : 2 ≤ 4),sq_nonneg (k:ℝ)]

lemma log_factor (hk : 0 < k) (hn : n ≤ 2 * block k) (hz : 0 < z) :
    lg (factor n (20*k^3) z) ≤ 6200*(k:ℝ)^4 + 4*lg z := by
  have h₁ := (log_clog hk hn).2
  have h₂ := log_threshold hk hn hz
  have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₄ : (3:ℝ)*(20*(k:ℝ)^3+1) ≤ 63*k^3 := by
    linarith [show (1:ℝ) ≤ (k:ℝ)^3 from one_le_pow₀ h₃]
  have h₅ := mul_le_mul h₄ h₁
    (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    (by positivity)
  have ht : 0 < Selector.threshCost n z := by unfold Selector.threshCost; positivity
  rw [factor,show (256:ℝ) = 2^8 by norm_num, lg_mul (by positivity) (by unfold scale; positivity),
      lg_pow_two,lg,Real.logb_pow,← lg, scale, lg_mul (by positivity) ht,lg,Real.logb_pow,← lg]
  push_cast
  linarith only [h₅,h₂,show (1:ℝ) ≤ (k:ℝ)^4 from one_le_pow₀ h₃]

end BitShare
end
end

/-! ## ShareStop -/
section
/-! Early termination, on either orientation of a projected block. -/
noncomputable section
open scoped Classical
namespace BitShare.Rate
open Scheme

variable {I : Type} [Fintype I] {k d a L : ℕ}

lemma lg_players (hk : 0 < k) (hI : Fintype.card I ≤ total k) :
    lg (1 + (Fintype.card I : ℝ)) ≤ 18*k := by
  have hs : (Fintype.card I : ℝ) ≤ 200*(k:ℝ)^8 := by exact_mod_cast hI
  exact lg_small hk (by positivity)
    (by linarith [show (1:ℝ) ≤ (k:ℝ)^8 from one_le_pow₀ (by exact_mod_cast hk)])

lemma players_gas (hk : 0 < k) (hI : Fintype.card I ≤ total k) :
    1 + (Fintype.card I : ℝ) ≤ gas 1000 k := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp
  have hh : (k:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast Nat.le_pow (a:=k) (by decide : 0 < 4)
  linarith [lg_players hk hI, Nat.cast_nonneg (α:=ℝ) k]

omit [Fintype I] in
lemma empty_or {S : Scheme I} {A : Set I} (h : A.Nonempty → S.Hides A) : S.Hides A := by
  rcases A.eq_empty_or_nonempty with h₀|h₀
  · subst A; exact S.hides_empty
  · exact h h₀

theorem wins_threshold (T : Scheme.Task I) (o : Bool) (J : Fin d → I) (hk : 0 < k)
    (hI : Fintype.card I ≤ total k) (hd : d ≤ block k)
    (ha : ∀ A ∈ side T o, (bits o J A).card = a)
    (hL : ∀ A ∈ side T (!o), (bits o J A).card = L) (hg : L < a) :
    wins T (gas 1000 k) := by
  let r := if o then min d L + 1 else d-L
  let H := fun j => leaf (J j)
  let S := threshold H Finset.univ r
  have hw (A : Set I) (h : A.Nonempty) : S.Works A (r ≤ (bits true J A).card) :=
    Selector.weight_works (U:=bits true J A) h (fun j => (works_leaf (J j)).congr (by simp)) r
  have hcompl (A : Set I) : (bits false J A).card + (bits true J A).card = d := by
    rw [show false = (!true) by rfl,bits_compl,Finset.card_compl,Fintype.card_fin]
    have := bits_le true J A
    omega
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro A h
    apply (hw A (T.nonempty A h)).1
    cases o
    · have h₁ := hL A h
      have h₂ := hcompl A
      simp only [r,Bool.false_eq_true,ite_false]
      omega
    · have h₁ := ha A h
      simp only [r,ite_true]
      omega
  · intro A h
    apply empty_or
    intro hne
    apply (hw A hne).2
    cases o
    · have h₁ := ha A h
      have h₂ := hcompl A
      simp only [r,Bool.false_eq_true,ite_false]
      omega
    · have h₁ := hL A h
      have h₂ := bits_le true J A
      simp only [r,ite_true]
      omega
  · have hr : r ≤ d+1 := by unfold r; split <;> omega
    apply (Selector.fits_thresh (H:=H) (fun j => fits_leaf (J j)) le_rfl Finset.univ hr).mono
    have h₁ := BitShare.log_threshold hk (n:=d) (by omega)
      (by positivity : 0 < 1+(Fintype.card I : ℝ))
    have h₂ := lg_players hk hI
    have hh : (k:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast Nat.le_pow (a:=k) (by decide : 0 < 4)
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by unfold Selector.threshCost; positivity)).mp
    linarith [Nat.cast_nonneg (α:=ℝ) k]

end BitShare.Rate
end
end

/-! ## RateContinue -/
section
/-! Applying the high-part selector inside a fixed pair of piece profiles.
The continuation need only handle coalitions with the designated extracted
positions, so its two projected family sizes satisfy the tree recurrence. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k R F : ℕ}
    {M : Bool → Set I} {C : ℝ} {D : Plan (block k)}
    {J : Fin (block k) → I} {x : Fin (block k+1)}

/-- Interface of the high-part construction, discharged by wins_high. -/
def HandlesHigh (I : Type) [Fintype I] (k : ℕ) : Prop :=
  ∀ {t z : ℕ} {c : ℝ} (T : Scheme.Task I) (o : Bool) (P : Profile (block k) t z (pieces k))
    (H : ∀ i, Fin (P.piece i).d → I),
    0 < k → Fintype.card I ≤ total k → t ≤ block k → (∀ i, (P.piece i).d ≤ k^3) →
    (∀ i, Painted (P.piece i)) →
    (∀ A ∈ side T o, ∀ i, (bits o (H i) A).card = (P.piece i).a) →
    (∀ A ∈ side T (!o), ∀ i, (bits o (H i) A).card = (P.piece i).L) →
    1 + (Fintype.card I:ℝ) ≤ c →
    (∀ w : (i : Fin (pieces k)) → Cube (P.piece i).d,
      (∀ i, (w i).card = cut (P.piece i).a) →
      wins (trim T o (fun A => ∀ i, w i ⊆ bits o (H i) A)) c) →
    wins T (gas 100000 k * P.candidates * c)

theorem high_cancel (k : ℕ) (C : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    gas 100000 k * n * (C / ((m*n:ℕ):ℝ)) = gas 100000 k * (C/m) := by
  rw [Nat.cast_mul]
  have hv : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem continue_high (high : HandlesHigh I k) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (go : Ready D J M R F C) (P : D.Choices (pieces k) x) (T : Scheme.Task I)
    (hlg : Ledger T M R F) (L : Fin (D.split x).l → I) (H : ∀ i, Fin (P.piece i).d → I)
    (cov : ∀ j, J j ∈ Set.range L ∨ J j ∈ region H)
    (low : ∀ A ∈ side T (!D.rev), (bits (!D.rev) L A).card = (D.split x).y)
    (hd : ∀ i, (P.piece i).d ≤ k^3) (hp : ∀ i, Painted (P.piece i))
    (ha : ∀ A ∈ side T D.rev, ∀ i, (bits D.rev (H i) A).card = (P.piece i).a)
    (hL : ∀ A ∈ side T (!D.rev), ∀ i, (bits D.rev (H i) A).card = (P.piece i).L) :
    wins T (gas 100000 k * (C / (D.split x).m)) := by
  have ht : (D.split x).t ≤ block k := by have := (D.split x).size; omega
  rw [← high_cancel k C (D.split x).pos P.candidates_pos]
  apply high T D.rev P H hk hI ht hd hp ha hL (go.child x P)
  intro w hw
  let f (A : Set I) := ∀ i, w i ⊆ bits D.rev (H i) A
  let V := trim T D.rev f
  have hsub (q : Bool) : side V q ⊆ side T q := fun _ h => (trim_mem.mp h).1
  have h₁ := (mark_low L low).restrict (hsub (!D.rev))
  have h₂ : Marked V D.rev (region H) P.completions :=
    mark_high P H w hw (fun A h => ha A (hsub _ h)) (fun _ h => (trim_mem.mp h).2 rfl)
  exact go.resume x P V _ ((hlg.trim D.rev f).extend P h₁ h₂) (extend_grows _ _ _ _)
    (fun j => extend_mem _ _ (cov j))

theorem counts_fixed (high : HandlesHigh I k) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (go : Ready D J M R F C) (T : Scheme.Task I) (hlg : Ledger T M R F)
    (L : Fin (D.split x).l → I)
    {d : Fin (pieces k) → ℕ} (H : ∀ i, Fin (d i) → I)
    (cov : ∀ j, J j ∈ Set.range L ∨ J j ∈ region H)
    (low : ∀ A ∈ side T (!D.rev), (bits (!D.rev) L A).card = (D.split x).y)
    (hd : ∀ i, d i ≤ k^3) (ht : ∑ i, d i = (D.split x).t)
    (hz : ∀ A ∈ side T (!D.rev), ∑ i, (bits (!D.rev) (H i) A).card = (D.split x).z)
    (a u : Fin (pieces k) → ℕ)
    (ha : ∀ A ∈ side T D.rev, ∀ i, (bits D.rev (H i) A).card = a i)
    (hu : ∀ A ∈ side T (!D.rev), ∀ i, (bits D.rev (H i) A).card = u i) :
    wins T (gas 100000 k * (C / (D.split x).m)) := by
  have hC := go.split x
  have hbase : 1 ≤ C / (D.split x).m :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hC
  have hdb (i) : d i ≤ block k := by
    have ht' : (D.split x).t ≤ block k := by have := (D.split x).size; omega
    exact (single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ i)).trans (ht.trans_le ht')
  by_cases hn : (side T (!D.rev)).Nonempty
  case neg =>
    exact (wins_trivial T _ hn).mono
      (hC.trans (le_mul_of_one_le_left (by linarith) (gas_ge _)))
  obtain ⟨B,hB⟩ := hn
  have hcap (i) : u i ≤ d i := (hu B hB i).symm.trans_le (bits_le _ _ _)
  have sum : ∑ i, u i ≤ (D.split x).t - (D.split x).z := by
    have hpart (i) : u i + (bits (!D.rev) (H i) B).card = d i := by
      rw [← hu B hB i,bits_compl,card_compl,Fintype.card_fin]
      have := bits_le D.rev (H i) B
      omega
    have he := sum_congr (s₁ := univ) rfl (fun i _ => hpart i)
    rw [sum_add_distrib,ht,hz B hB] at he
    omega
  by_cases ok : ∀ i, a i ≤ u i
  · have hb : 0 < block k := by unfold block; positivity
    choose m hm hc hp using fun i => paint hb (ok i) (hcap i) (hdb i)
    let P : D.Choices (pieces k) x :=
      ⟨fun i => ⟨d i,a i,u i,m i,ok i,hcap i,hdb i,hm i,hc i⟩,ht,sum⟩
    exact continue_high high hk hI go P T hlg L H cov low hd hp ha hu
  · push Not at ok
    obtain ⟨i,hi⟩ := ok
    apply (wins_threshold T D.rev (H i) hk hI (hdb i) (fun A h => ha A h i)
      (fun A h => hu A h i) hi).mono
    exact (gas_th k).trans (le_mul_of_one_le_right (by unfold gas; positivity) hbase)

end
end BitShare.Rate
end

/-! ## InputSplit -/
section
noncomputable section
open scoped Classical
namespace BitShare.Rate
open Finset

private theorem left_part {b l t : ℕ} (e : Cube b ≃o Cube l × Cube t) :
    ∃ u : Fin l → Fin b, ∀ (s : Cube b) (j : Fin l), j ∈ (e s).1 ↔ u j ∈ s := by
  have h (j : Fin l) : IsAtom (({j},∅) : Cube l × Cube t) := by
    refine ⟨by simp [Prod.ext_iff], ?_⟩
    rintro ⟨a,b'⟩ hl
    rw [lt_iff_le_not_ge,Prod.mk_le_mk,Prod.mk_le_mk] at hl
    have hz : b' = ∅ := le_bot_iff.mp hl.1.2
    subst b'
    have hh : a < ({j} : Cube l) := lt_iff_le_not_ge.mpr
      ⟨hl.1.1, fun h' => hl.2 ⟨h',le_rfl⟩⟩
    rw [(Finset.isAtom_singleton j).2 _ hh]
    rfl
  choose u hu using fun j => Finset.isAtom_iff.mp ((e.symm.isAtom_iff _).mpr (h j))
  refine ⟨u,fun s j => ?_⟩
  have ht : e.symm ({j},∅) ≤ s ↔ (({j},∅):Cube l × Cube t) ≤ e s := e.symm_apply_le
  rw [hu j,Prod.le_def] at ht
  simpa using ht.symm

theorem realize {b l t : ℕ} {I : Type} (J : Fin b → I) (e : Cube b ≃o Cube l × Cube t) :
    ∃ (L : Fin l → I) (H : Fin t → I),
      (∀ o A, e (bits o J A) = (bits o L A,bits o H A)) ∧
      (∀ i, (∃ j, L j = J i) ∨ (∃ j, H j = J i)) := by
  obtain ⟨u,hu⟩ := left_part e
  obtain ⟨v,hv⟩ := left_part (e.trans OrderIso.prodComm)
  change ∀ s j, j ∈ (e s).2 ↔ v j ∈ s at hv
  refine ⟨J ∘ u,J ∘ v, ?_, ?_⟩
  · intro o A
    apply Prod.ext
    · ext j
      simp [hu]
    · ext j
      simp [hv]
  · intro i
    by_contra! h
    have h1 : (e {i}).1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h.1 j (congrArg J (mem_singleton.mp ((hu _ _).mp hj)))
    have h2 : (e {i}).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h.2 j (congrArg J (mem_singleton.mp ((hv _ _).mp hj)))
    have he : e {i} = ⊥ := Prod.ext h1 h2
    have he' := e.injective (he.trans e.map_bot.symm)
    exact Finset.singleton_ne_empty i he'

theorem subdivision {k t : ℕ} {I : Type} (J : Fin t → I) (ht : t ≤ block k) :
    ∃ (d : Fin (pieces k) → ℕ) (H : ∀ i, Fin (d i) → I),
      (∀ i, d i ≤ k^3) ∧ ∑ i, d i = t ∧
      (∀ o A, ∑ i,(bits o (H i) A).card = (bits o J A).card) ∧
      ∀ i, ∃ u v, H u v = J i := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin t) (β:=Fin (pieces k) × Fin (k^3)) (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact ht.trans_eq (by unfold block pieces; ring))
  let p (x : Fin t) := (a x).1
  let D (i) := {x // p x = i}
  let d (i) := Fintype.card (D i)
  let e : (Σ i,Fin (d i)) ≃ Fin t :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin (D i)).symm).trans (Equiv.sigmaFiberEquiv p)
  refine ⟨d, fun i x => J (e ⟨i,x⟩), ?_, ?_, ?_, ?_⟩
  · intro i
    let f : D i → Fin (k^3) := fun x => (a x.val).2
    have hi : Function.Injective f := fun x y h => Subtype.ext (a.injective
      (Prod.ext (x.property.trans y.property.symm) h))
    simpa [d] using Fintype.card_le_of_injective f hi
  · simpa [Fintype.card_sigma] using Fintype.card_congr e
  · intro o A
    let f : Fin t → ℕ := fun x => if (if o then J x ∈ A else J x ∉ A) then 1 else 0
    have he := e.sum_comp f
    rw [Fintype.sum_sigma] at he
    simpa only [bits,Finset.card_filter,f] using he
  · intro i
    obtain ⟨⟨u,v⟩,h⟩ := e.surjective i
    exact ⟨u,v,congrArg J h⟩

end BitShare.Rate
end
end

/-! ## RateBlock -/
section
/-! Assemble an entire block from gates. No observer profile is exposed
to the price or to the choice of the biased split. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k R F : ℕ}
    {M : Bool → Set I} {C : ℝ} {D : Plan (block k)}
    {J : Fin (block k) → I} {x : Fin (block k+1)}

theorem all_counts (high : HandlesHigh I k) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (go : Ready D J M R F C) (T : Scheme.Task I) (hlg : Ledger T M R F)
    (L : Fin (D.split x).l → I) (U : Fin (D.split x).t → I)
    (cov : ∀ j, J j ∈ Set.range L ∨ J j ∈ Set.range U)
    (low : ∀ A ∈ side T (!D.rev), (bits (!D.rev) L A).card = (D.split x).y)
    (top : ∀ A ∈ side T (!D.rev), (bits (!D.rev) U A).card = (D.split x).z) :
    wins T (menu k (C / (D.split x).m)) := by
  have hb : (D.split x).t ≤ block k := by have := (D.split x).size; omega
  obtain ⟨d,H,hd,ht,hsub,hpart⟩ := subdivision U hb
  have cover (j) : J j ∈ Set.range L ∨ J j ∈ region H := by
    rcases cov j with h|⟨i,h⟩
    · exact Or.inl h
    · obtain ⟨u,v,he⟩ := hpart i
      exact Or.inr ⟨u,v,he.trans h⟩
  let test (a : Counts k) (A : Set I) := ∀ i, (bits D.rev (H i) A).card = (a i).val
  have all (A : Set I) : ∃ a : Counts k, test a A := by
    have bd (i) : d i ≤ block k :=
      (single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ i)).trans (ht.trans_le hb)
    exact ⟨fun i => ⟨_,Nat.lt_succ_of_le ((bits_le D.rev (H i) A).trans (bd i))⟩,fun _ => rfl⟩
  have hc : 1 ≤ gas 100000 k * (C/(D.split x).m) :=
    one_le_mul_of_one_le_of_one_le (gas_ge _) ((le_add_of_nonneg_right
      (Nat.cast_nonneg _)).trans (go.split x))
  apply wins_cover T (!D.rev) test (one_le_mul_of_one_le_of_one_le (gate_ge k) hc)
    (fun A _ => all A)
  intro u
  apply wins_cover _ D.rev test hc (fun A _ => all A)
  intro a
  have hinc {o : Bool} {A : Set I}
      (h : A ∈ side (trim (trim T (!D.rev) (test u)) D.rev (test a)) o) : A ∈ side T o :=
    (trim_mem.mp (trim_mem.mp h).1).1
  apply counts_fixed high hk hI go _ ((hlg.trim _ (test u)).trim _ (test a))
    L H cover (fun A h => low A (hinc h)) hd ht
    (fun A h => (hsub _ A).trans (top A (hinc h))) (fun i => (a i).val) (fun i => (u i).val)
  · exact fun _ h => (trim_mem.mp h).2 rfl
  · exact fun _ h => (trim_mem.mp (trim_mem.mp h).1).2 rfl

theorem split_gate (high : HandlesHigh I k) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (go : Ready D J M R F C) (T : Scheme.Task I) (hlg : Ledger T M R F)
    (x : Fin (block k+1)) (wt : ∀ A ∈ side T (!D.rev), (bits (!D.rev) J A).card = x.val) :
    wins T (3*menu k C) := by
  obtain ⟨f,hf⟩ := (D.split x).cover
  let test (j : Fin (D.split x).m) (A : Set I) :=
    row _ (D.split x).y (f j (bits (!D.rev) J A)).1 ∧
    row _ (D.split x).z (f j (bits (!D.rev) J A)).2
  have hex : ∀ A ∈ side T (!D.rev), ∃ j, test j A :=
    fun A h => hf _ (wt A h)
  have hm := (D.split x).pos
  let : NeZero (D.split x).m := ⟨hm.ne'⟩
  have hc := menu_ge k ((le_add_of_nonneg_right
    (Nat.cast_nonneg _)).trans (go.split x))
  apply (wins_cover T (!D.rev) test hc hex ?_).mono
  · rw [Fintype.card_fin,menu_cancel k C hm]
  intro j
  obtain ⟨L,U,he,hcov⟩ := realize J (f j)
  have eq (A : Set I) (h : A ∈ side (trim T (!D.rev) (test j)) (!D.rev)) :
      (bits (!D.rev) L A).card = (D.split x).y ∧ (bits (!D.rev) U A).card = (D.split x).z := by
    have ha : test j A := (trim_mem.mp h).2 rfl
    unfold test at ha
    rw [he] at ha
    exact ha
  exact all_counts high hk hI go _ (hlg.trim _ _) L U hcov
    (fun A h => (eq A h).1) (fun A h => (eq A h).2)

theorem block_gate (high : HandlesHigh I k) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (go : Ready D J M R F C) (T : Scheme.Task I) (hlg : Ledger T M R F) :
    wins T (aux k * C) := by
  let test (x : Fin (block k+1)) (A : Set I) := (bits (!D.rev) J A).card = x.val
  have hc : 1 ≤ C := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans go.base
  have h₁ := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 3 by norm_num) (menu_ge k hc)
  rw [← aux_cancel]
  apply wins_cover T (!D.rev) test h₁
  · exact fun A _ => ⟨⟨_,Nat.lt_succ_of_le (bits_le (!D.rev) J A)⟩,rfl⟩
  intro x
  exact split_gate high hk hI go _ (hlg.trim _ _) x (fun _ h => (trim_mem.mp h).2 rfl)

end
end BitShare.Rate
end

/-! ## InputMarks -/
section
noncomputable section
namespace BitShare.Mark
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

def marks (L : Finset (A → Bool)) :=
  (univ : Finset (A × Bool)).filter fun p => ∃ w ∈ L, w p.1 = p.2

def pick (o : Bool) (L : Finset (A → Bool)) := if o then marks L else (marks L)ᶜ

omit [DecidableEq A] in
@[simp] theorem mem (L : Finset (A → Bool)) (a : A) (b : Bool) :
    (a,b) ∈ marks L ↔ ∃ w ∈ L, w a = b := by simp [marks]

@[simp] theorem pick_empty (o : Bool) : pick o (∅ : Finset (A → Bool)) =
    (if o then ∅ else univ) := by
  have h : marks (∅ : Finset (A → Bool)) = ∅ := by ext ⟨a,b⟩; simp
  simp [pick,h]

omit [DecidableEq A] in
theorem singleton (w : A → Bool) :
    (marks {w}).card = Fintype.card A := by
  let e : A ↪ A × Bool := ⟨fun a => (a,w a),fun _ _ h => congrArg Prod.fst h⟩
  have he : marks {w} = univ.map e := by
    ext ⟨a,b⟩
    simp only [mem, mem_singleton, exists_eq_left, mem_map,mem_univ,true_and]
    change w a = b ↔ ∃ i, (i,w i) = (a,b)
    simp
  rw [he,card_map,card_univ]

theorem pick_singleton (o : Bool) (w : A → Bool) :
    (pick o {w}).card = Fintype.card A := by
  cases o <;> simp [pick,card_compl,singleton,Fintype.card_prod]
  omega

theorem pick_inj (o : Bool) : Function.Injective (fun w : A → Bool => pick o {w}) := by
  intro w v h
  have hh : marks {w} = marks {v} := by
    cases o <;> simpa [pick] using h
  funext a
  have hw : (a,w a) ∈ marks {v} := hh ▸ (show (a,w a) ∈ marks {w} by simp)
  simpa [eq_comm] using hw

theorem multiple {L : Finset (A → Bool)} (h : 1 < L.card) :
    Fintype.card A < (pick true L).card ∧ (pick false L).card < Fintype.card A := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hxy
  have hlt : marks {x} ⊂ marks L := by
    refine ⟨?_,fun h' => ?_⟩
    · rintro ⟨b,p⟩ hp
      exact (mem _ _ _).mpr ⟨x,hx,by simpa using hp⟩
    · exact ha (by simpa using h' ((mem L a (y a)).mpr ⟨y,hy,rfl⟩))
  have hc := card_lt_card hlt
  rw [singleton] at hc
  have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  simp [pick,card_compl,Fintype.card_prod]
  omega

end BitShare.Mark
end
end

/-! ## SharePick -/
section
/-! For one fine bucket the source needs at least one word. The opposing side
has at most one. Both orientations use the same unmodified continuation schemes. -/
noncomputable section
open scoped Classical
namespace BitShare.Rate
open Scheme Mark

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
variable {t k : ℕ} {C : ℝ}

omit [DecidableEq I] in
lemma wins_trim_mono (T : Scheme.Task I) (o : Bool) {f g : Set I → Prop}
    (h : ∀ A ∈ side T o, g A → f A) (hw : wins (trim T o f) C) :
    wins (trim T o g) C := by
  obtain ⟨S,hs,hc⟩ := hw
  refine ⟨S,⟨?_,?_⟩,hc⟩
  · intro A ha
    refine hs.1 A ⟨ha.1,?_⟩
    intro he
    subst o
    exact h A ha.1 (ha.2 rfl)
  · intro A ha
    refine hs.2 A ⟨ha.1,?_⟩
    intro he
    subst o
    exact h A ha.1 (ha.2 rfl)

lemma pick_many {L : Finset (X → Bool)} (hl : L.Nonempty) :
    Fintype.card X ≤ (pick true L).card ∧ (pick false L).card ≤ Fintype.card X := by
  by_cases h : 1 < L.card
  · exact ⟨(multiple h).1.le,(multiple h).2.le⟩
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp
    (show L.card = 1 by have := Finset.one_le_card.mpr hl; omega)
  simp [pick_singleton]

lemma pick_few {L : Finset (X → Bool)} (hl : L.card ≤ 1) :
    (pick true L).card ≤ Fintype.card X ∧ Fintype.card X ≤ (pick false L).card := by
  rcases L.eq_empty_or_nonempty with h|h
  · subst L
    simp [Fintype.card_prod]; omega
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hl (Finset.one_le_card.mpr h))
  simp [pick_singleton]

lemma pick_single {o : Bool} {L : Finset (X → Bool)} (h : L.Nonempty)
    (he : (pick o L).card = Fintype.card X) : ∃ w, L = {w} := by
  apply Finset.card_eq_one.mp
  have := Finset.one_le_card.mpr h
  by_contra h'
  obtain ⟨h₁,h₂⟩ := multiple (show 1 < L.card by omega)
  cases o <;> omega

omit [DecidableEq I] in
private lemma picked_child (T : Scheme.Task I) (o : Bool) (L : Set I → Finset (X → Bool))
    (hL : ∀ A ∈ side T o, (L A).Nonempty)
    (hC : 1 + (Fintype.card I : ℝ) ≤ C)
    (child : ∀ w, wins (trim T o (fun A => L A = {w})) C)
    (u : Finset (X × Bool)) (hu : u.card = Fintype.card X) :
    wins (trim T o (fun A => pick o (L A) = u)) C := by
  by_cases h : ∃ w, pick o {w} = u
  · obtain ⟨w,rfl⟩ := h
    apply wins_trim_mono T o _ (child w)
    intro A ha he
    obtain ⟨v,hv⟩ := pick_single (o:=o) (hL A ha) (by rw [he,hu])
    rw [hv] at he
    rw [hv,pick_inj o he]
  · refine (wins_trivial _ o ?_).mono hC
    rintro ⟨A,ha⟩
    obtain ⟨ha,he⟩ := trim_mem.mp ha
    obtain ⟨v,hv⟩ := pick_single (o:=o) (hL A ha) (by rw [he rfl,hu])
    exact h ⟨v,by rw [← hv,he rfl]⟩

theorem wins_bucket (T : Scheme.Task I) (o : Bool) (L : Set I → Finset (X → Bool))
    (H : (X × Bool) → Scheme I)
    (hw : ∀ A : Set I, A.Nonempty → ∀ i, (H i).Works A (i ∈ pick o (L A)))
    (hH : ∀ i, Fits (H i) (gas 1000 k))
    (hk : 0 < k) (hI : Fintype.card I ≤ total k) (ht : t ≤ block k) (hx : Fintype.card X = t)
    (hL : ∀ A ∈ side T o, (L A).Nonempty)
    (hs : ∀ A ∈ side T (!o), (L A).card ≤ 1)
    (hC : 1 + (Fintype.card I : ℝ) ≤ C)
    (child : ∀ w, wins (trim T o (fun A => L A = {w})) C) :
    wins T (BitShare.factor (2*t) (20*k^3) (gas 1000 k) * C) := by
  let e : (X × Bool) ≃ Fin (2*t) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,hx,Fintype.card_bool,mul_comm])
  let U (A : Set I) := (pick o (L A)).map e.toEmbedding
  have hc (c : Word (2*t) t) : wins (trim T o (fun A => U A = c.val)) C := by
    apply wins_trim_mono T o _
      (picked_child T o L hL hC child (c.val.map e.symm.toEmbedding)
        (by rw [Finset.card_map,word_card,hx]))
    intro A _ he
    rw [← he]
    ext j
    simp [U]
  choose S hs' hS using hc
  have ht₂ : 2*t ≤ (20*k^3)^2 := by
    unfold block at ht
    rw [show (20*k^3)^2 = 2*(200*k^6) by ring]
    omega
  have hz := players_gas hk hI
  obtain ⟨R,hr,hcost⟩ := select_linear (fun j => H (e.symm j)) S (by omega) ht₂
    (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)] : 1 ≤ C)
    hS (fun i => hH _) hz
  have hh (A : Set I) (ha : A.Nonempty) (j : Fin (2*t)) :
      (H (e.symm j)).Works A (j ∈ U A) := by
    apply (hw A ha _).congr
    rw [Finset.mem_map]
    exact ⟨fun h => ⟨_,h,e.apply_symm_apply j⟩,
      by rintro ⟨i,hi,he⟩; change e i = j at he; subst j; simpa⟩
  refine ⟨R,⟨?_,?_⟩,hcost⟩
  · intro A ha
    have hu : t ≤ (U A).card := by
      unfold U
      rw [Finset.card_map,← hx]
      cases o
      · exact (pick_few (hs A ha)).2
      · exact (pick_many (hL A ha)).1
    have h := hr A (U A) (T.nonempty A ha) (hh A (T.nonempty A ha))
    rcases hu.eq_or_lt with he|hl
    · let c : Word (2*t) t :=
        ⟨U A,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he.symm⟩⟩
      exact (h.2.2 c rfl).1 ((hs' c).1 A ⟨ha,fun _ => rfl⟩)
    · exact h.1 hl
  · intro A ha
    apply empty_or
    intro hn
    have hu : (U A).card ≤ t := by
      unfold U
      rw [Finset.card_map,← hx]
      cases o
      · exact (pick_many (hL A ha)).2
      · exact (pick_few (hs A ha)).1
    have h := hr A (U A) hn (hh A hn)
    rcases hu.eq_or_lt with he|hl
    · let c : Word (2*t) t :=
        ⟨U A,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩⟩
      exact (h.2.2 c rfl).2 ((hs' c).2 A ⟨ha,fun _ => rfl⟩)
    · exact h.2.1 hl

end BitShare.Rate
end
end

/-! ## InputProduct -/
section
noncomputable section
namespace BitShare.Mark
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {D : J → Type}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

def productList (L : ∀ j, Finset (D j → Bool)) : Finset ((Σ j, D j) → Bool) :=
  univ.filter fun w => ∀ j, (fun x => w ⟨j,x⟩) ∈ L j

@[simp] theorem mem_productList (L : ∀ j, Finset (D j → Bool)) (w : (Σ j,D j) → Bool) :
    w ∈ productList L ↔ ∀ j, (fun x => w ⟨j,x⟩) ∈ L j := by simp [productList]

abbrev Allowed (i : (Σ j, D j) × Bool) (j : J) :=
  {w : D j → Bool // ∀ x, (⟨j,x⟩ : Σ l,D l) = i.1 → w x = i.2}

theorem factor (L : ∀ j, Finset (D j → Bool)) (i : (Σ j, D j) × Bool) :
    i ∈ marks (productList L) ↔ ∀ j, ∃ w : Allowed i j, w.val ∈ L j := by
  rcases i with ⟨⟨k,t⟩,b⟩
  rw [mem]
  constructor
  · rintro ⟨w,hw,he⟩ j
    exact ⟨⟨fun x => w ⟨j,x⟩,fun x h => (congrArg w h).trans he⟩, (mem_productList _ _).mp hw j⟩
  · intro h
    choose w hw using h
    exact ⟨fun z => (w z.1).val z.2, (mem_productList _ _).mpr hw, (w k).property t rfl⟩

def signals (o : Bool) (r : ∀ j, (D j → Bool) → Scheme I)
    (i : (Σ j, D j) × Bool) : Scheme I :=
  if o then Scheme.allOf fun j => Scheme.anyOf fun w : Allowed i j => r j w.val
  else Scheme.anyOf fun j => Scheme.allOf fun w : Allowed i j => r j w.val

theorem works (o : Bool) (r : ∀ j, (D j → Bool) → Scheme I) (L : ∀ j, Finset (D j → Bool))
    {A : Set I} (ha : A.Nonempty)
    (hr : ∀ j w, (r j w).Works A (if o then w ∈ L j else w ∉ L j))
    (i : (Σ j,D j) × Bool) : (signals o r i).Works A (i ∈ pick o (productList L)) := by
  cases o
  · simp only [signals, Bool.false_eq_true,ite_false,pick,mem_compl,factor] at hr ⊢
    exact (Scheme.works_any fun j => Scheme.works_all ha fun w : Allowed i j =>
      hr j w.val).congr (by push Not; rfl)
  · simp only [signals,ite_true,pick,factor] at hr ⊢
    exact Scheme.works_all ha fun j => Scheme.works_any fun w : Allowed i j => hr j w.val

private theorem common {V : Type} [Fintype V] [DecidableEq V] (T : V → Scheme I)
    {k c : ℝ} (hk : (Fintype.card V : ℝ) ≤ k) (hc : 0 ≤ c)
    (ht : ∀ v, Rate.Fits (T v) c) :
    Rate.Fits (Scheme.allOf T) (1+(Fintype.card I:ℝ)+k+k*c) ∧
    Rate.Fits (Scheme.anyOf T) (1+(Fintype.card I:ℝ)+k+k*c) := by
  have h : (∑ _ : V, c) ≤ k*c := by simpa using mul_le_mul_of_nonneg_right hk hc
  exact ⟨(Rate.fits_all T ht).mono (by linarith),
    (Rate.fits_any T ht).mono (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V), Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])⟩

theorem fits (o : Bool) (r : ∀ j, (D j → Bool) → Scheme I)
    (c : ℝ) (d : ℕ) (hd : ∀ j, Fintype.card (D j) ≤ d) (hc : 0 ≤ c)
    (hr : ∀ j w, Rate.Fits (r j w) c) (i : (Σ j,D j) × Bool) :
    Rate.Fits (signals o r i) (1 + (Fintype.card I : ℝ) + Fintype.card J +
      Fintype.card J * (1 + Fintype.card I + 2^d + 2^d*c)) := by
  have hw j : (Fintype.card (Allowed i j) : ℝ) ≤ 2^d := by
    have h : Fintype.card (Allowed i j) ≤ Fintype.card (D j → Bool) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_fun,Fintype.card_bool] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) (hd j))
  have inner (j) := common (fun w : Allowed i j => r j w.val) (hw j) hc (fun w => hr _ _)
  cases o
  · exact (common _ le_rfl (by positivity) (fun j => (inner j).1)).2
  · exact (common _ le_rfl (by positivity) (fun j => (inner j).2)).1
end BitShare.Mark
end
end

/-! ## InputPaint -/
section
noncomputable section
open scoped Classical
namespace BitShare.Rate
open Finset
variable {I : Type} {d k : ℕ}

def unpack (w : Fin d → Bool) : Cube d := univ.filter fun i => w i

@[simp] theorem mem_unpack (w : Fin d → Bool) (i : Fin d) : i ∈ unpack w ↔ w i := by simp [unpack]

theorem unpack_injective : Function.Injective (@unpack d) := by
  intro f g h
  funext i
  have he : (f i = true) ↔ (g i = true) := by rw [← mem_unpack, ← mem_unpack, h]
  exact Bool.eq_iff_iff.mpr he

theorem unpack_surjective : Function.Surjective (@unpack d) := by
  intro s
  exact ⟨fun i => decide (i ∈ s), by ext i; simp⟩

def localList (W : Finset (Cube d)) (o : Bool) (J : Fin d → I) (A : Set I) :=
  univ.filter fun w => unpack w ∈ W ∧ unpack w ⊆ bits o J A

@[simp] theorem mem_localList (W : Finset (Cube d)) (o : Bool) (J : Fin d → I) (A : Set I)
    (w : Fin d → Bool) :
    w ∈ localList W o J A ↔ unpack w ∈ W ∧ unpack w ⊆ bits o J A := by simp [localList]

variable [Fintype I]

private theorem local_gate (W : Finset (Cube d)) (o : Bool) (J : Fin d → I)
    (w : Fin d → Bool) {l : ℕ} (hd : d ≤ l) :
    ∃ S : Scheme I, (∀ A : Set I, A.Nonempty →
      S.Works A (if o then w ∈ localList W o J A else w ∉ localList W o J A)) ∧
      Fits S (1 + Fintype.card I + (l:ℝ) + l*(1+Fintype.card I)) := by
  by_cases hw : unpack w ∈ W
  · let T := fun i : ↥(unpack w) => Scheme.leaf (J i.val)
    have hcard : (Fintype.card ↥(unpack w) : ℝ) ≤ l := by
      rw [Fintype.card_coe]
      exact_mod_cast (show (unpack w).card ≤ d by simpa using card_le_univ (unpack w)).trans hd
    have hsum : (∑ _ : ↥(unpack w), ((1:ℝ) + Fintype.card I)) ≤ l*(1+Fintype.card I) := by
      simpa only [sum_const, card_univ,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard
        (by positivity : (0:ℝ) ≤ 1 + Fintype.card I)
    cases o
    · refine ⟨Scheme.anyOf T, ?_, (fits_any T (fun _ => fits_leaf _)).mono
        (by linarith [Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])⟩
      intro A _
      apply (Scheme.works_any (S:=T) (fun i => Scheme.works_leaf (J i.val))).congr
      simp [hw,Finset.subset_iff]
    · refine ⟨Scheme.allOf T,?_,(fits_all T (fun _ => fits_leaf _)).mono (by linarith)⟩
      intro A ha
      apply (Scheme.works_all (S:=T) ha (fun i => Scheme.works_leaf (J i.val))).congr
      simp [hw,Finset.subset_iff]
  · cases o
    · refine ⟨Scheme.replicate I, ?_, (fits_replicate I).mono ?_⟩
      · intro A ha
        exact ⟨fun _ => Scheme.replicate_reads ha, fun h => (h (by simp [hw])).elim⟩
      · have hl : 0 ≤ (l:ℝ)*(1+Fintype.card I) := by positivity
        linarith [Nat.cast_nonneg (α:=ℝ) l]
    · let T : Empty → Scheme I := fun _ => Scheme.replicate I
      refine ⟨Scheme.anyOf T,?_,(fits_any T (fun _ => fits_replicate I)).mono ?_⟩
      · intro A _
        exact ⟨fun h => by simp [hw] at h,fun _ => Scheme.any_hides T (fun i => nomatch i)⟩
      · simp only [Fintype.sum_empty]
        linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I),Nat.cast_nonneg (α:=ℝ) l, show (0:ℝ) ≤ l*(1+Fintype.card I) by positivity]

private theorem mark_cost {R x l c : ℝ} {a b : ℕ} (hr : 2 ≤ R)
    (hx : x ≤ R^a) (hl : l ≤ R^a) (hl' : 0 ≤ l) (hc : c ≤ R^b) :
    1 + x + l + l*c ≤ R^(a+b+2) := by
  have h : 1 ≤ R := by linarith
  have h₁ : 1 ≤ R^a := one_le_pow₀ h
  have h₂ : 1 ≤ R^b := one_le_pow₀ h
  have h₃ := (mul_le_mul_of_nonneg_left hc hl').trans (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [pow_add R (a+b) 2, pow_add R a b]
  have ht : R^a ≤ R^a * R^b := le_mul_of_one_le_right (by positivity) h₂
  have h₄ : (4:ℝ) ≤ R^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ R^a*R^b by positivity)]

theorem signal_exists {D : Fin (pieces k) → ℕ} (o : Bool)
    (J : ∀ i, Fin (D i) → I) (W : ∀ i, Finset (Cube (D i))) (hk : 0<k)
    (hI : Fintype.card I ≤ total k) (hd : ∀ i, D i ≤ k^3) :
    ∃ H : ((Σ i, Fin (D i)) × Bool) → Scheme I,
      (∀ A : Set I, A.Nonempty → ∀ j, (H j).Works A (j ∈ Mark.pick o
        (Mark.productList (fun i => localList (W i) o (J i) A)))) ∧
      ∀ j, Fits (H j) (gas 1000 k) := by
  choose r hr hcost using fun i w => local_gate (W i) o (J i) w (hd i)
  refine ⟨Mark.signals o r, fun A ha j => Mark.works o r _ ha (fun i w => hr i w A ha) j, ?_⟩
  intro i
  apply (Mark.fits o r _ (k^3) (fun i => by simpa using hd i) (by positivity) hcost i).mono
  let R : ℝ := 2^(k^4)
  have ke : 1 ≤ k^4 := Nat.one_le_pow _ _ hk
  have hR : 2 ≤ R := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ke
  have hkR : (k:ℝ) ≤ R := by
    have h : k ≤ k^4 := Nat.le_self_pow (by decide) _
    unfold R
    exact_mod_cast (show k ≤ 2^(k^4) from h.trans (Nat.lt_two_pow_self.le))
  have h16 : (total k:ℝ) ≤ R^16 := by
    unfold total
    push_cast
    rw [show 16=8+8 by rfl, pow_add]
    have h : (200:ℝ) ≤ R^8 := by
      apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 8)
      norm_num
    exact mul_le_mul h (pow_le_pow_left₀ (by positivity) hkR _) (by positivity) (by positivity)
  have hn : (Fintype.card I:ℝ) ≤ R^16 := (Nat.cast_le.mpr hI).trans h16
  have hp : (Fintype.card (Fin (pieces k)):ℝ) ≤ R^16 := by
    rw [Fintype.card_fin]
    apply le_trans _ h16
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_right hk (by decide : 3 ≤ 8)))
  have hL : ((k^3:ℕ):ℝ) ≤ R^16 := by
    push_cast
    exact (pow_le_pow_left₀ (by positivity) hkR _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hD : (2:ℝ)^(k^3) ≤ R^16 := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ R) (by decide : 1 ≤ 16))
    rw [pow_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hk (by decide))
  have hs : 1 + (Fintype.card I:ℝ) ≤ R^17 := by
    rw [show 17=16+1 by rfl, pow_succ]
    nlinarith [show 1 ≤ R^16 from one_le_pow₀ (by linarith)]
  have he := mark_cost hR hn hp (by positivity)
    (mark_cost hR hn hD (by positivity) (mark_cost hR hn hL (by positivity) hs))
  apply he.trans
  unfold gas R
  rw [← pow_mul,show 1000*(k:ℝ)^4 = ((k^4*1000 : ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by decide))

end BitShare.Rate
end
end

/-! ## ShareColor -/
section
/-! Simultaneous extraction on all pieces and the three nested choices. -/
noncomputable section
open scoped Classical
namespace BitShare.Rate.High

variable {I : Type} {b t z p : ℕ}
abbrev Paints (P : Profile b t z p) := ∀ i,
  Paint b (P.piece i).d (P.piece i).a (P.piece i).L (P.piece i).m
abbrev Color (P : Profile b t z p) := (i : Fin p) → Fin (P.piece i).m
abbrev Label (b p : ℕ) := Fin p → Fin (b+2)
abbrev Fine (b p : ℕ) := Fin p → Fin (4*(4*(b+2))^2)
abbrev Dom (P : Profile b t z p) := Σ i, Fin (P.piece i).d
abbrev Parts (P : Profile b t z p) (I : Type) := ∀ i, Fin (P.piece i).d → I

variable (P : Profile b t z p) (B : Paints P) (o : Bool) (J : Parts P I)

def bucket (c : Color P) (r : Label b p) (u : Fine b p) (i : Fin p) :=
  ((B i).S (c i)).filter fun w => (B i).H (c i) (r i) w = u i

def words (c : Color P) (r : Label b p) (u : Fine b p) (A : Set I) :
    Finset (Dom P → Bool) :=
  Mark.productList fun i => localList (bucket P B c r u i) o (J i) A

def extract (w : Dom P → Bool) (i : Fin p) : Cube (P.piece i).d :=
  unpack fun a => w ⟨i,a⟩

lemma in_words (c : Color P) (r : Label b p) (u : Fine b p) (A : Set I)
    (w : Dom P → Bool) :
    w ∈ words P B o J c r u A ↔
      ∀ i, (extract P w i ∈ (B i).S (c i) ∧ (B i).H (c i) (r i) (extract P w i) = u i) ∧
        extract P w i ⊆ bits o (J i) A := by
  simp only [words,Mark.mem_productList,mem_localList,bucket,Finset.mem_filter,extract]

lemma hit {A : Set I} (h : ∀ i, (bits o (J i) A).card = (P.piece i).a) :
    ∃ c : Color P, ∀ r : Label b p, ∃ u : Fine b p, (words P B o J c r u A).Nonempty := by
  choose c w hw hs using fun i => (B i).hit ⟨bits o (J i) A,h i⟩
  choose f hf using fun i => unpack_surjective (w i)
  let g : Dom P → Bool := fun i => f i.1 i.2
  have he (i) : extract P g i = w i := hf i
  refine ⟨c,fun r => ⟨fun i => (B i).H (c i) (r i) (w i),g,?_⟩⟩
  apply (in_words _ _ _ _ _ _ _ _ _).mpr
  intro i
  rw [he]
  exact ⟨⟨hw i,rfl⟩,hs i⟩

lemma sparse {A : Set I} (h : ∀ i, (bits o (J i) A).card = (P.piece i).L) (c : Color P) :
    ∃ r : Label b p, ∀ u : Fine b p, (words P B o J c r u A).card ≤ 1 := by
  choose r hr using fun i => (B i).inject (c i) ⟨bits o (J i) A,h i⟩
  refine ⟨r,fun u => Finset.card_le_one.mpr ?_⟩
  intro w hw v hv
  rw [in_words] at hw hv
  funext ⟨i,a⟩
  have he : extract P w i = extract P v i :=
    hr i ⟨(hw i).1.1,(hw i).2⟩ ⟨(hv i).1.1,(hv i).2⟩
      ((hw i).1.2.trans (hv i).1.2.symm)
  exact congrFun (unpack_injective he) a

lemma dom_card : Fintype.card (Dom P) = t := by
  simp only [Dom,Fintype.card_sigma,Fintype.card_fin,P.size]

lemma color_card : Fintype.card (Color P) = P.candidates := by
  simp only [Color,Fintype.card_pi,Fintype.card_fin,Profile.candidates]

variable [Fintype I] {C : ℝ}

lemma restrict_wins {U T : Scheme.Task I} (h : ∀ q A, A ∈ side U q → A ∈ side T q)
    (ht : wins T C) : wins U C := by
  obtain ⟨S,hs,hc⟩ := ht
  exact ⟨S,⟨fun A ha => hs.1 A (h true A ha),fun A ha => hs.2 A (h false A ha)⟩,hc⟩

lemma continue_word (T U : Scheme.Task I) (c : Color P) (r : Label b p) (u : Fine b p)
    (h : ∀ q A, A ∈ side U q → A ∈ side T q)
    (hC : 1 + (Fintype.card I : ℝ) ≤ C)
    (hc : ∀ w : (i : Fin p) → Cube (P.piece i).d, (∀ i, (w i).card = cut (P.piece i).a) →
      wins (trim T o (fun A => ∀ i, w i ⊆ bits o (J i) A)) C)
    (w : Dom P → Bool) :
    wins (trim U o (fun A => words P B o J c r u A = {w})) C := by
  by_cases ht : ∃ A, w ∈ words P B o J c r u A
  · obtain ⟨_,hw⟩ := ht
    rw [in_words] at hw
    have hs (i : Fin p) := (B i).size (c i) _ (hw i).1.1
    apply restrict_wins _ (hc (extract P w) hs)
    intro q A ha
    obtain ⟨ha,hA⟩ := trim_mem.mp ha
    refine trim_mem.mpr ⟨h q A ha,?_⟩
    intro he i
    have hm : w ∈ words P B o J c r u A := by rw [hA he]; simp
    exact ((in_words _ _ _ _ _ _ _ _ _).mp hm i).2
  · refine (wins_trivial _ o ?_).mono hC
    rintro ⟨A,ha⟩
    obtain ⟨_,he⟩ := trim_mem.mp ha
    exact ht ⟨A,by rw [he rfl]; simp⟩

end BitShare.Rate.High
end
end

/-! ## ShareExpense -/
section
/-! Hashing tuple counts, label tuple counts and the cost of selection. -/
noncomputable section
namespace BitShare.Rate.High
variable {k t : ℕ}

abbrev Hashes (k : ℕ) := Label (block k) (pieces k)
abbrev Labels (k : ℕ) := Fine (block k) (pieces k)

lemma hash_log (hk : 0 < k) : lg (Fintype.card (Hashes k)) ≤ 3600*(k:ℝ)^4 := by
  have hb := (log_clog hk (n:=block k) (by omega)).2
  unfold Hashes Label
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,
    lg,Real.logb_pow,← lg]
  unfold pieces
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (k:ℝ)^3 by positivity)]

lemma label_log (hk : 0 < k) : lg (Fintype.card (Labels k)) ≤ 8400*(k:ℝ)^4 := by
  have hb := (log_clog hk (n:=block k) (by omega)).2
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : lg 4 = 2 := by simpa [show (2:ℝ)^2 = 4 by norm_num] using lg_pow_two 2
  have h₃ : lg (4*(4*((block k:ℝ)+2))^2) ≤ 42*k := by
    rw [lg_mul (by norm_num) (by positivity),
      show lg ((4*((block k:ℝ)+2))^2) = (2:ℕ) * lg (4*((block k:ℝ)+2)) from Real.logb_pow _ _ _]
    rw [lg_mul (by norm_num) (by positivity),h₂]
    push_cast
    linarith
  unfold Labels Fine
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,lg,Real.logb_pow,← lg]
  unfold pieces
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (k:ℝ)^3 by positivity)]

lemma select_ge (k t : ℕ) :
    1 ≤ BitShare.factor (2*t) (20*k^3) (gas 1000 k) := by
  have h₁ : 1 ≤ gas 1000 k := Real.one_le_rpow (by norm_num) (by positivity)
  have h₂ := h₁.trans (scale_bounds (2*t) (20*k^3) h₁).2.1
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₂)

lemma selection_log (hk : 0 < k) (ht : t ≤ block k) :
    lg (BitShare.factor (2*t) (20*k^3) (gas 1000 k)) ≤ 10200*(k:ℝ)^4 := by
  have h₁ : lg (gas 1000 k) = 1000*(k:ℝ)^4 :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have h₂ : 0 < gas 1000 k := by unfold gas; positivity
  linarith only [h₁,log_factor hk (n:=2*t) (by omega) h₂]

lemma gate_ge {J : Type} [Fintype J] [Nonempty J] {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ 3*(Fintype.card J:ℝ)*C :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (by exact_mod_cast Fintype.card_pos)) hC

lemma nested_bound (hk : 0 < k) (ht : t ≤ block k) {C : ℝ} (hC : 1 ≤ C) (b : ℕ) :
    3 * (b:ℝ) * (3 * (Fintype.card (Hashes k):ℝ) * (3 * (Fintype.card (Labels k):ℝ) *
      (BitShare.factor (2*t) (20*k^3) (gas 1000 k) * C))) ≤ gas 100000 k * b * C := by
  have hp : 0 < BitShare.factor (2*t) (20*k^3) (gas 1000 k) :=
    lt_of_lt_of_le zero_lt_one (select_ge _ _)
  have h₁ : 0 < (Fintype.card (Hashes k):ℝ) := by exact_mod_cast Fintype.card_pos
  have h₂ : 0 < (Fintype.card (Labels k):ℝ) := by exact_mod_cast Fintype.card_pos
  have h₃ : lg 27 ≤ 5 := by
    have h := lg_mono (by norm_num) (show (27:ℝ) ≤ 2^5 by norm_num)
    rw [lg_pow_two] at h
    norm_num at h
    exact h
  let h := (Fintype.card (Hashes k):ℝ)
  let u := (Fintype.card (Labels k):ℝ)
  let f := BitShare.factor (2*t) (20*k^3) (gas 1000 k)
  have hc : 27*h*u*f ≤ gas 100000 k := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by unfold h u f; positivity)).mp
    change lg (27*h*u*f) ≤ 100000*(k:ℝ)^4
    unfold h u f
    rw [lg_mul (by positivity) hp,lg_mul (by positivity) h₂,lg_mul (by positivity) h₁]
    linarith only [h₃,hash_log hk,label_log hk,selection_log hk ht,
      show (1:ℝ) ≤ (k:ℝ)^4 from one_le_pow₀ (by exact_mod_cast hk)]
  calc
    _ = 27*h*u*f*b*C := by unfold h u f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by linarith)

end BitShare.Rate.High
end
end

/-! ## ShareHigh -/
section
/-! One complete high part. On the source side use a covering color, every
labeling, and a covering fine tuple. On the observing side use every color,
a separating labeling, and every fine tuple. -/
noncomputable section
open scoped Classical
namespace BitShare.Rate
open High

set_option maxHeartbeats 1500000 in
theorem wins_high {I : Type} [Fintype I] [DecidableEq I] {k t z : ℕ} {C : ℝ}
    (T : Scheme.Task I) (o : Bool) (P : Profile (block k) t z (pieces k))
    (J : ∀ i, Fin (P.piece i).d → I) (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (ht : t ≤ block k) (hd : ∀ i, (P.piece i).d ≤ k^3)
    (hp : ∀ i, Painted (P.piece i))
    (ha : ∀ A ∈ side T o, ∀ i, (bits o (J i) A).card = (P.piece i).a)
    (hL : ∀ A ∈ side T (!o), ∀ i, (bits o (J i) A).card = (P.piece i).L)
    (hC : 1 + (Fintype.card I : ℝ) ≤ C)
    (hc : ∀ w : (i : Fin (pieces k)) → Cube (P.piece i).d,
      (∀ i, (w i).card = cut (P.piece i).a) →
      wins (trim T o (fun A => ∀ i, w i ⊆ bits o (J i) A)) C) :
    wins T (gas 100000 k * P.candidates * C) := by
  let B : Paints P := fun i => (hp i).some
  let L := words P B o J
  let first (c : High.Color P) (A : Set I) := ∀ r, ∃ u, (L c r u A).Nonempty
  let second (c : High.Color P) (r : Hashes k) (A : Set I) :=
    ∀ u, (L c r u A).card ≤ 1
  let third (c : High.Color P) (r : Hashes k) (u : Labels k) (A : Set I) :=
    (L c r u A).Nonempty
  let S c := trim T o (first c)
  let V c r := trim (S c) (!o) (second c r)
  let U c r u := trim (V c r) o (third c r u)
  let x := BitShare.factor (2*t) (20*k^3) (gas 1000 k) * C
  have h₁ : 1 ≤ C := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le (select_ge _ _) h₁
  let : Nonempty (High.Color P) := ⟨fun i => ⟨0,(P.piece i).pos⟩⟩
  have hw (c : High.Color P) (r : Hashes k) (u : Labels k) : wins (U c r u) x := by
    obtain ⟨H,hH,hH'⟩ := signal_exists (D:=fun i => (P.piece i).d)
      o J (bucket P B c r u) hk hI hd
    refine wins_bucket (U c r u) o (L c r u) H hH hH' hk hI ht (dom_card P) ?_ ?_ hC ?_
    · intro A h
      exact (trim_mem.mp h).2 rfl
    · intro A h
      exact (trim_mem.mp (trim_mem.mp h).1).2 rfl u
    · exact continue_word P B o J T (U c r u) c r u
        (fun _ _ h => (trim_mem.mp (trim_mem.mp (trim_mem.mp h).1).1).1) hC hc
  have hv (c : High.Color P) (r : Hashes k) :
      wins (V c r) (3*(Fintype.card (Labels k):ℝ)*x) := by
    apply wins_cover (V c r) o (third c r) hx _ (hw c r)
    intro A h
    exact (trim_mem.mp (trim_mem.mp h).1).2 rfl r
  have hs (c : High.Color P) : wins (S c) (3*(Fintype.card (Hashes k):ℝ)*
      (3*(Fintype.card (Labels k):ℝ)*x)) := by
    apply wins_cover (S c) (!o) (second c) (High.gate_ge hx) _ (hv c)
    intro A h
    exact sparse P B o J (hL A (trim_mem.mp h).1) c
  apply (wins_cover T o first (High.gate_ge (High.gate_ge hx))
    (fun A h => hit P B o J (ha A h)) hs).mono
  rw [color_card]
  exact nested_bound hk ht h₁ _

end BitShare.Rate
end
end

/-! ## RateExecution -/
section
/-! Realization of a priced tree by an actual finite sharing scheme. -/
namespace BitShare.Rate
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {k n R F : ℕ}

abbrev Row (I : Type) (k : ℕ) := Fin (block k) → I

def Sweeps (M : Bool → Set I) (W : Fin n → Row I k) :=
  ∀ i, i ∈ M false ∨ i ∈ M true ∨ ∃ j s, W j s = i

theorem Sweeps.after {M N : Bool → Set I} {W : Fin (n+1) → Row I k}
    (h : Sweeps M W) (old : ∀ q, M q ⊆ N q)
    (new : ∀ i, W 0 i ∈ N false ∨ W 0 i ∈ N true) :
    Sweeps N (fun j => W j.succ) := by
  intro i
  rcases h i with a|a|⟨j,s,rfl⟩
  · exact Or.inl (old _ a)
  · exact Or.inr (Or.inl (old _ a))
  cases j using Fin.cases with
  | zero =>
    rcases new s with a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
  | succ j => exact Or.inr (Or.inr ⟨j,s,rfl⟩)

abbrev Policy (k n : ℕ) := Tree (block k) (pieces k) n

def Allows (t : Policy k n) (R F : ℕ) (B : ℝ) :=
  ∀ c, Charge (aux k) (terminalFactor k) t R F c → c ≤ B

variable {B : ℝ} {D : Plan (block k)}
    {next : ∀ x, D.Choices (pieces k) x → Policy k n}

theorem aux_pos (k : ℕ) : 0 < aux k := lt_of_lt_of_le zero_lt_one (aux_ge k)

theorem stop_bound (h : Allows (.node D next) R F B)
    {m : ℕ} (hm : 0 < m) (hc : lg m ≤ cap (block k) (pieces k)) :
    1+(total k:ℝ) ≤ (B / aux k) / m := by
  have hb := h _ (Charge.stop (k := m)
    (C := aux k * m * (terminalFactor k*(1+R+F)))
    (by have := aux_pos k; unfold terminalFactor; positivity) hm hc le_rfl)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (aux_pos k)]
  apply le_trans _ hb
  have he : 1+(total k:ℝ) ≤ terminalFactor k := by
    unfold terminalFactor
    nlinarith [Nat.cast_nonneg (α := ℝ) (total k)]
  have hg : 1 ≤ 1+(R:ℝ)+F := by
    linarith [Nat.cast_nonneg (α := ℝ) R,Nat.cast_nonneg (α := ℝ) F]
  have h₁ := mul_le_mul_of_nonneg_left
    (he.trans (le_mul_of_one_le_right (by unfold terminalFactor; positivity) hg))
    (show 0 ≤ aux k*m by have := aux_pos k; positivity)
  linarith only [h₁]

theorem child_bound (h : Allows (.node D next) R F B)
    (x : Fin (block k+1)) (P : D.Choices (pieces k) x) :
    Allows (next x P) (R*D.columns P) (F*D.rows P) (B / aux k / D.branches P) := by
  intro c hc
  have hp : (0:ℝ) < D.branches P := by exact_mod_cast D.branches_pos P
  have hb := h _ (Charge.step x P hc
    (C := aux k * (D.branches P) * c)
    (mul_pos (mul_pos (aux_pos _) hp) hc.pos) le_rfl)
  rw [le_div_iff₀ hp,le_div_iff₀ (aux_pos k)]
  linarith only [hb]

variable [Fintype I] [DecidableEq I]

theorem handles (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : HandlesHigh I k :=
  fun T o P H => wins_high T o P H

theorem execute (hk : 0 < k) (hI : Fintype.card I ≤ total k)
    (t : Policy k n) (T : Scheme.Task I) (M : Bool → Set I) (W : Fin n → Row I k)
    (full : Sweeps M W) (ledger : Ledger T M R F) (cost : Allows t R F B) :
    wins T B := by
  induction t generalizing T M R F B with
  | leaf =>
    have done (i) : i ∈ M false ∨ i ∈ M true := by
      rcases full i with h|h|⟨j,_⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact j.elim0
    obtain ⟨hR,hF⟩ := ledger.terminal done
    obtain ⟨S,C,hs,hc,hcharge⟩ := terminal_charge (b := block k) (p := pieces k)
      T (M false) hR hF (aux k)
    have hZ : (Fintype.card I+3:ℝ)^2 ≤ terminalFactor k :=
      pow_le_pow_left₀ (by positivity) (add_le_add (by exact_mod_cast hI) le_rfl) _
    have hC : Charge (aux k) (terminalFactor k)
        (Tree.leaf (b := block k) (p := pieces k)) R F C := by
      cases hcharge with
      | leaf hpos hu =>
        exact .leaf hpos (hu.trans (mul_le_mul_of_nonneg_right hZ (by positivity)))
    exact ⟨S,hs,hc.mono (cost _ hC)⟩
  | node D next ih =>
    have hi : 1+(Fintype.card I:ℝ) ≤ 1+total k :=
      add_le_add le_rfl (by exact_mod_cast hI)
    have go : Ready D (W 0) M R F (B / aux k) := by
      refine ⟨?_,?_,?_,?_⟩
      · have hh := stop_bound cost (m := 1) (by decide)
          (by simpa using cap_nonneg (block k) (pieces k))
        simpa using hi.trans hh
      · exact fun x => hi.trans (stop_bound cost (D.split x).pos (branch_bound _ _))
      · exact fun x P => hi.trans (stop_bound cost (D.branches_pos P) (D.branch_cap P))
      · intro x P A N led hN hnew
        exact ih x P A N _ (full.after hN hnew) led (child_bound cost x P)
    apply (block_gate (handles I k) hk hI go T ledger).mono
    rw [mul_div_cancel₀ _ (aux_pos k).ne']

end
end BitShare.Rate
end

/-! ## RateUniversal -/
section
/-! Initial and terminal conditions for arbitrary finite player sets. A
surjection from the padded array repeats a few coordinates. The ledger
only requires that every player occur at least once. -/
namespace BitShare.Rate
open Filter
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k : ℕ}

theorem schedule [Nonempty I] (hI : Fintype.card I ≤ total k) :
    ∃ W : Fin (k^2) → Row I k, Sweeps (fun _ => ∅) W := by
  have h : Fintype.card I ≤ Fintype.card (Fin (k^2) × Fin (block k)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm,block_total]
    exact hI
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun i j => Function.invFun e (i,j),?_⟩
  intro u
  exact Or.inr (Or.inr ⟨(e u).1,(e u).2,Function.leftInverse_invFun e.injective u⟩)

theorem realize_budget [Nonempty I] (hI : Fintype.card I ≤ total k) (hk : 0 < k)
    (T : Scheme.Task I) (t : Policy k (k^2)) {B : ℝ}
    (h : ∀ c, Charge (aux k) (terminalFactor k) t 1 1 c → c + total k ≤ B) :
    ∃ S : Scheme I, S.Solves T ∧ (padded S:ℝ) ≤ B := by
  obtain ⟨W,hW⟩ := schedule hI
  have hh : Allows t 1 1 (B-total k) := fun c hc => le_sub_iff_add_le.mpr (h c hc)
  have hl : Ledger T (fun _ => ∅) 1 1 := by intro o; simpa [quota] using Marked.start T o
  obtain ⟨S,hs,hc⟩ := execute hk hI t T _ W hW hl hh
  have hI' : (Fintype.card I:ℝ) ≤ total k := by exact_mod_cast hI
  exact ⟨S,hs,by linarith only [hI',hc.padded_le]⟩

/-- The padded total share bound is uniform over disjoint designated tasks. -/
theorem universal {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ T : Scheme.Task I, ∃ S : Scheme I,
        S.Solves T ∧ (padded S:ℝ) ≤ (2:ℝ)^((0.464+ε)*n) := by
  filter_upwards [rate (show (0:ℝ) ≤ 200000 by norm_num) he,
    eventually_ge_atTop (1 : ℕ)] with n hn hn'
  intro I _ hI T
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,hkn,_,hh⟩ := hn
  obtain ⟨t,ht⟩ := hh (aux k) (aux_ge k) (lg_aux (by omega))
  exact realize_budget (hI.trans_le hkn) (by omega) T t ht

end
end BitShare.Rate
end

/-! ## ShareOutput -/
section
/-! Conversion to fixed-length binary shares with deterministic reconstruction
and equality of all probabilities of entire coalition transcripts. -/
noncomputable section
open scoped Classical
namespace BitShare
open Rate

variable {I : Type} [Fintype I]

def Binary (T : Scheme.Task I) (M : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (w : I → ℕ)
    (send : Bit → Ω → (i : I) → Fin (w i) → Bit),
    (∑ i, w i) = M ∧
    (∀ A ∈ T.P, ∃ decode : ((i : A) → Fin (w i.val) → Bit) → Bit,
      ∀ s a, decode (fun i => send s a i.val) = s) ∧
    (∀ A ∈ T.F, ∀ (s t : Bit) (v : (i : A) → Fin (w i.val) → Bit),
      (∑ a, if (fun i : A => send s a i.val) = v then μ.w a else 0) =
        ∑ a, if (fun i : A => send t a i.val) = v then μ.w a else 0)

omit [Fintype I] in
private lemma code_space (S : Scheme I) (i : I) :
    Fintype.card (S.Share i) ≤ Fintype.card
      (Fin ⌈lg (Fintype.card (S.Share i))⌉₊ → Bit) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hp : (0:ℝ) < Fintype.card (S.Share i) := by exact_mod_cast share_pos S i
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mp
    (Nat.le_ceil (lg (Fintype.card (S.Share i))))
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

theorem Scheme.Solves.binary {T : Scheme.Task I} {S : Scheme I}
    (h : S.Solves T) : Binary T (padded S) := by
  let w i := ⌈lg (Fintype.card (S.Share i))⌉₊
  let E (i : I) : S.Share i ↪ (Fin (w i) → Bit) :=
    (Function.Embedding.nonempty_of_card_le (code_space S i)).some
  let send := fun s a i => E i (S.send s a i)
  refine ⟨S.Seed,inferInstance,S.law,w,send,rfl,?_,?_⟩
  · intro A ha
    let Read (v : (i : A) → Fin (w i.val) → Bit) (s : Bit) :=
      ∃ a, (fun i : A => send s a i.val) = v
    refine ⟨fun v => if hv : ∃ s, Read v s then hv.choose else 0,?_⟩
    intro s a
    let v := fun i : A => send s a i.val
    have hv : ∃ t, Read v t := ⟨s,a,rfl⟩
    change (if h' : ∃ t, Read v t then h'.choose else 0) = s
    rw [dite_eq_left hv]
    obtain ⟨b,hb⟩ := hv.choose_spec
    exact h.1 A ha _ _ b a (funext fun i => (E i.val).injective (congrFun hb i))
  · intro A ha s t v
    have eq := h.2 A ha s t
      (fun x => if (fun i : A => E i.val (x i)) = v then 1 else 0)
    change (∑ a, S.law.w a * (if (fun i : A => send s a i.val) = v then 1 else 0)) =
      (∑ a, S.law.w a * (if (fun i : A => send t a i.val) = v then 1 else 0)) at eq
    simpa only [mul_ite,mul_one,mul_zero] using eq

theorem Rate.wins.binary {T : Scheme.Task I} {c : ℝ} (h : wins T c) :
    ∃ M, Binary T M ∧ (M:ℝ) ≤ c + Fintype.card I := by
  obtain ⟨S,hs,hc⟩ := h
  exact ⟨_,hs.binary,hc.padded_le⟩

end BitShare
end
end

/-! ## RateMain -/
section
/-! Perfect binary sharing for every monotone policy that rejects the
empty coalition. The threshold on the player count is independent of the
choice of policy and of the finite player type. -/
namespace BitShare.Rate
open Filter
noncomputable section

def taskOf {I : Type} (P : Set I → Prop) (hm : Monotone P) (h₀ : ¬ P ∅) : Scheme.Task I where
  P := {A | P A}
  F := {A | ¬ P A}
  nonempty A ha := Set.nonempty_iff_ne_empty.mpr (fun h => h₀ (h ▸ (show P A from ha)))
  sep _ ha _ hb h := hb (hm h ha)

theorem binary_task {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ T : Scheme.Task I, ∃ M : ℕ, Binary T M ∧ (M:ℝ) ≤ (2:ℝ)^((0.464+ε)*n) := by
  filter_upwards [universal he] with n hn
  intro I _ hI T
  obtain ⟨S,hs,hp⟩ := hn I hI T
  exact ⟨_,hs.binary,hp⟩

theorem binary_policy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ (P : Set I → Prop) (hm : Monotone P) (h₀ : ¬ P ∅),
        ∃ M : ℕ, Binary (taskOf P hm h₀) M ∧ (M:ℝ) ≤ (2:ℝ)^((0.464+ε)*n) := by
  filter_upwards [binary_task he] with n hn
  exact fun I _ hI P hm h₀ => hn I hI (taskOf P hm h₀)

end
end BitShare.Rate
end

#print axioms BitShare.Scheme.Task.terminal_solves
#print axioms BitShare.Color.cover
#print axioms BitShare.Color.hash
#print axioms BitShare.Tilt.centered
#print axioms BitShare.Tilt.conditional
#print axioms BitShare.Selector.middle_hides
#print axioms BitShare.Selector.middle_reads
#print axioms BitShare.Selector.routed
#print axioms BitShare.Selector.fits_build
#print axioms BitShare.pad
#print axioms BitShare.Input.round
#print axioms BitShare.Input.seed
#print axioms BitShare.Input.matching
#print axioms BitShare.Input.diagonal
#print axioms BitShare.Input.params
#print axioms BitShare.Input.weight
#print axioms BitShare.select
#print axioms BitShare.select_fits
#print axioms BitShare.select_linear
#print axioms BitShare.log_factor
#print axioms BitShare.Rate.wins_threshold
#print axioms BitShare.Rate.realize
#print axioms BitShare.Rate.subdivision
#print axioms BitShare.Mark.multiple
#print axioms BitShare.Mark.pick_inj
#print axioms BitShare.Rate.wins_bucket
#print axioms BitShare.Mark.works
#print axioms BitShare.Mark.fits
#print axioms BitShare.Rate.signal_exists
#print axioms BitShare.Rate.High.continue_word
#print axioms BitShare.Rate.wins_high
#print axioms BitShare.Rate.universal
#print axioms BitShare.Scheme.Solves.binary
#print axioms BitShare.Rate.wins.binary
#print axioms BitShare.Rate.local_weighted
#print axioms BitShare.Rate.accumulated
#print axioms BitShare.Rate.rate
#print axioms BitShare.Rate.execute
#print axioms BitShare.Rate.binary_task
#print axioms BitShare.Rate.binary_policy
