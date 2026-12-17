module
public import Coin13.Growing
public import Coin13.Grid
public import Coin13.SampleMean

@[expose] public section

/-! Implementing the prefix law by rational comparisons.
When ρ = 4⁻ᵏ we have 2ρ^(1+1/k) = ρ/2. -/
namespace Coin13.Prefix
open Growing

def chooseIndex (k L : ℕ) (r : ℚ) : ℕ :=
  Nat.findGreatest (fun j => (j:ℚ)^k * (1-r)^(k+1) ≤ ((L:ℚ)-j)^k * (r/2)^k) L

noncomputable section

def weight (k : ℕ) (r : ℝ) := (r/2) / ((1-r)^order k + r/2)

theorem identity {k : ℕ} (hk : 1 ≤ k) :
    2 * prob 4 k ^ order k = prob 4 k / 2 := by
  have hρ := (prob_bounds (by decide : 1 < 4) hk).1
  rw [order, Real.rpow_add hρ, Real.rpow_one]
  have hpow : prob 4 k ^ (k:ℝ)⁻¹ = 1/4 := by
    unfold prob
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ (by positivity : (k:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  rw [hpow]
  ring

theorem interval (k : ℕ) {r : ℝ} (h : 0 < r) (h' : r ≤ 1) :
    0 < weight k r ∧ weight k r ≤ 1 := by
  have h0 := sub_nonneg.mpr h'
  have hv : 0 ≤ (1-r)^order k := by positivity
  unfold weight
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

theorem threshold {k L j : ℕ} (hk : 1 ≤ k) (hj : j ≤ L)
    {r : ℚ} (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) ≤ 1) :
    (j:ℚ)^k * (1-r)^(k+1) ≤ ((L:ℚ)-j)^k * (r/2)^k ↔
    j ≤ ⌊weight k r * L⌋₊ := by
  have h0 := sub_nonneg.mpr hr'
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have hj' : (j:ℝ) ≤ L := by exact_mod_cast hj
  have hw := (interval k hr hr').1
  have hpow : ((1-(r:ℝ))^order k)^k = (1-(r:ℝ))^(k+1) := by
    rw [← Real.rpow_mul_natCast h0, order, add_mul, one_mul, inv_mul_cancel₀ hk0,
      ← Real.rpow_natCast _ (k+1), Nat.cast_add, Nat.cast_one]
  rw [← Rat.cast_le (K:=ℝ), Nat.le_floor_iff (by positivity)]
  push_cast
  rw [← hpow, ← mul_pow, ← mul_pow,
    pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (sub_nonneg.mpr hj') (by positivity)) (by omega)]
  unfold weight
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem exact_index {k L : ℕ} (hk : 1 ≤ k) {r : ℚ}
    (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) ≤ 1) :
    chooseIndex k L r = ⌊weight k r * L⌋₊ := by
  have hu := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg L) (interval k hr hr').2)
  unfold chooseIndex
  apply Nat.findGreatest_eq_iff.mpr
  exact ⟨hu, fun _ => (threshold hk hu hr hr').2 le_rfl,
    fun _ hj hle h => hj.not_ge ((threshold hk hle hr hr').1 h)⟩

/-- Total error for an entire length-m prefix, for any payoff in [-1,1]. -/
theorem stability {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (m : ℕ) (f : List Bool → ℝ) (hf : ∀ l, |f l| ≤ 1) :
    |Bexp p m f - Bexp q m f| ≤ 2 * m * |p-q| := by
  induction m generalizing f with
  | zero => simp [Bexp]
  | succ m ih =>
    let f0 := fun l => f (false :: l)
    let f1 := fun l => f (true :: l)
    have h0 := ih f0 (fun _ => hf _)
    have h1 := ih f1 (fun _ => hf _)
    have ht : |Bexp q m f1 - Bexp q m f0| ≤ 2 :=
      (abs_sub _ _).trans (by
        have hu := isMean_Bexp hq hq' m
        linarith only [hu.abs_le_const (f:=f1) (fun l => hf (true :: l)), hu.abs_le_const (f:=f0) (fun l => hf (false :: l))])
    have h2 : Bexp p (m+1) f - Bexp q (m+1) f =
        (1-p) * (Bexp p m f0 - Bexp q m f0) + p * (Bexp p m f1 - Bexp q m f1)
        + (p-q) * (Bexp q m f1 - Bexp q m f0) := by
      rw [Bexp_succ, Bexp_succ]
      unfold f0 f1
      ring
    rw [h2]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add_left (abs_add_le _ _) _) ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg hp,
      Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left ht (abs_nonneg (p-q))]

theorem implementation {k L : ℕ} (hk : 1 ≤ k) (hL : 0 < L) {r : ℚ}
    (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) ≤ 1)
    (m : ℕ) (f : List Bool → ℝ) (hf : ∀ l, |f l| ≤ 1) :
    |Bexp (weight k r) m f - Bexp ((chooseIndex k L r:ℝ) / L) m f| ≤
      2 * m * (1 / L) := by
  obtain ⟨hw, hw'⟩ := interval k hr hr'
  have h := Grid.level_bounds 2 hL (weight k r)
  unfold Grid.level at h
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, abs_of_pos hw] at h
  rw [exact_index hk hr hr']
  refine (stability hw.le hw' h.1 (h.2.1.trans hw') m f hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  linarith only [h.2.2]

end
end Coin13.Prefix
