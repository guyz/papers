module
public import Coin13.SampleSecurity
public import Coin13.Prefix
public import Coin13.LargeParties

@[expose] public section

/-! Exact integer budgets for the sampled tests and the accumulated moment loss. -/
namespace Coin13.Sampling.Cost
open Growing
noncomputable section

def a (k : ℕ) : ℝ := contr (order k) (prob 4 k) 2
def theta (k : ℕ) := Prefix.weight k (prob 4 k)
def samples (k L : ℕ) := (4 * 4^k * L)^2

theorem setup {k : ℕ} (hk : 1 ≤ k) :
    0 < a k ∧ a k ≤ 1 - prob 4 k / 2 ∧ a k < 1 ∧
    0 ≤ theta k ∧ theta k ≤ 1 ∧
    (1-prob 4 k)^order k = a k * (1-theta k) ∧
    2 * prob 4 k ^ order k = a k * theta k := by
  obtain ⟨h,h'⟩ := prob_bounds (by decide : 1 < 4) hk
  have ha : a k ≤ 1 - prob 4 k / 2 :=
    (Growing.contraction (by decide : 1 < 4) hk (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).2
  have he : a k = (1-prob 4 k)^order k + prob 4 k / 2 := by
    unfold a contr
    rw [Prefix.identity hk]
  have ha0 : 0 < a k := by
    rw [he]
    have : 0 < 1-prob 4 k := by linarith
    positivity
  have ht := Prefix.interval k h h'.le
  have hu : a k * theta k = prob 4 k / 2 := by
    unfold theta Prefix.weight
    rw [← he, mul_div_cancel₀ _ ha0.ne']
  refine ⟨ha0,ha,by linarith,ht.1.le,ht.2,?_,(Prefix.identity hk).trans hu.symm⟩
  rw [mul_sub,hu]
  linarith

theorem empirical {k L : ℕ} (hL : 0 < L) :
    4 / Real.sqrt (samples k L) = prob 4 k * (1/L) := by
  unfold samples prob
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  field_simp

theorem polynomial {n r k : ℕ} (hn : 2 * count 4 k (width r) + 3 ≤ n) (L : ℕ) :
    samples k L ≤ (n * L)^2 := by
  have hw : 1 ≤ width r := Nat.succ_pos _
  have h : 4 * 4^k ≤ count 4 k (width r) := Nat.le_mul_of_pos_right _ hw
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L (by omega : 4 * 4^k ≤ n)) _

theorem geometric {k L : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hL : 0 < L)
    (hε : 0 ≤ ε) (m : ℕ) :
    Sbound (a k) (2 * order k * prob 4 k * ε + 4 / Real.sqrt (samples k L)) m ≤
      a k ^ m + 8 * ε + 2 * (1/L) := by
  obtain ⟨ha0,ha,ha',_⟩ := setup hk
  have hp := (order_bounds hk).2
  have hρ := (prob_bounds (by decide : 1 < 4) hk).1
  have hpp : 0 < order k := lt_trans zero_lt_one (order_bounds hk).1
  rw [empirical hL,add_assoc (a k ^ m)]
  refine le_trans (Sbound_le ha0.le ha' (by positivity) _) (add_le_add_right ?_ _)
  apply (div_le_iff₀ (by linarith : 0 < 1-a k)).2
  have h1 := mul_le_mul_of_nonneg_left (show prob 4 k / 2 ≤ 1-a k by linarith)
    (show 0 ≤ 8*ε + 2*(1/L) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hp (show 0 ≤ prob 4 k * ε by positivity)
  linarith only [h1,h2]

theorem accumulated {k L r : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hL : 0 < L)
    (hr : 1 ≤ r) (hε : 0 ≤ ε) :
    Sbound (a k) (2 * order k * prob 4 k * ε + 4 / Real.sqrt (samples k L))
      (count 4 k (width r)) ≤ 1/(r:ℝ)^2 + 8 * ε + 2 * (1/L) := by
  have ha := setup hk
  have hc := residual (width r) (by decide : 1 < 4) ha.1.le ha.2.1
    (by positivity : (0:ℝ) < r) (width_upper r)
  exact (geometric hk hL hε _).trans (by linarith only [hc])

end
end Coin13.Sampling.Cost
