module
public import Coin13.Growing

@[expose] public section

/-! Choosing the moment order in the two large-party regimes. -/
namespace Coin13.Growing
open Filter Topology
noncomputable section

def width (r : ℕ) := Nat.log 2 r + 1
def steps (r q : ℕ) := Nat.log 2 r / q + 1

theorem width_upper (r : ℕ) : (r:ℝ) ≤ 2 ^ width r := by
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le

theorem step_fit (r : ℕ) {q : ℕ} (hq : 0 < q) :
    width r ≤ q * steps r q := Nat.lt_mul_div_succ _ hq

theorem steps_grow (q : ℕ) (hq : 0 < q) : Tendsto (fun r => steps r q) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(q*b))] with r hr
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have h1 := step_fit r hq
  exact Nat.le_of_mul_le_mul_left (show q*b ≤ q*steps r q by
    unfold width at h1
    omega) hq

/-- The party cost is linear in the binary length of r for each fixed k. -/
theorem fit_fixed {r B n k : ℕ} (hn : (8*B^k+3) * width r ≤ n) :
    2 * count B k (width r) + 3 ≤ n := by
  unfold count
  have hw : 1 ≤ width r := Nat.succ_pos _
  refine le_trans ?_ hn
  nlinarith only [hw]

theorem fit_power {α : ℝ} (hα : 0 < α) {B : ℕ} (hB : 1 < B) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, (r:ℝ)^α ≤ n →
      2 * count B (steps r q) (width r) + 3 ≤ n := by
  let u := (2:ℝ)^α
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) hα
  have hb : (1:ℝ) < B := by exact_mod_cast hB
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hu).eventually (eventually_gt_atTop (B:ℝ)))).exists
  let D := u^q
  have hd : (B:ℝ) < D := hq'
  have hd0 : 0 < D := by linarith
  let c := (8*(q:ℝ)+3)*D
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (show (1:ℝ) < D / B from (one_lt_div (by positivity)).2 hd)).comp (steps_grow q hq)
  refine ⟨q, hq, ?_⟩
  filter_upwards [ht.eventually_lt_const (show 0 < 1/c by positivity),
    eventually_ge_atTop 1] with r hr hr1
  intro n hn
  let k := steps r q
  have hk : 1 ≤ k := Nat.succ_pos _
  have hu0 : 0 < u := by linarith
  have hsmall : (k:ℝ) / (D / B)^k ≤ 1 / c := by
    simpa only [Function.comp_apply, pow_one] using hr.le
  have hmul : ((8*(q:ℝ)+3) * k * (B:ℝ)^k) * D ≤ D^k := by
    rw [div_pow, div_div_eq_mul_div] at hsmall
    have hx := (div_le_div_iff₀ (by positivity : 0 < D^k) hc).mp hsmall
    unfold c at hx
    linarith only [hx]
  have hbig : D^k ≤ (r:ℝ)^α * D := by
    have hqr : q * (Nat.log 2 r / q) ≤ Nat.log 2 r := Nat.mul_div_le _ _
    have hlow : (2:ℝ)^(q * (Nat.log 2 r / q)) ≤ (r:ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hqr).trans
        (Nat.pow_log_le_self 2 (by omega : r ≠ 0))
    unfold k steps
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hd0.le
    unfold D u
    rw [← pow_mul, ← Real.rpow_mul_natCast (by norm_num), mul_comm α,
        Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlow hα.le
  have hwidth := step_fit r hq
  have hkB : 1 ≤ k*B^k := Nat.mul_pos hk (by positivity)
  have hsize : 2 * count B k (width r) + 3 ≤ (8*q+3)*k*B^k := by
    unfold count
    have h1 := Nat.mul_le_mul_left (8 * B^k) hwidth
    change 8 * B^k * width r ≤ 8 * B^k * (q*k) at h1
    nlinarith only [h1, hkB]
  have hcost := (le_of_mul_le_mul_right (hmul.trans hbig) hd0).trans hn
  exact hsize.trans (by exact_mod_cast hcost)

/-- A comparison uniform over the cost constant, at fixed power growth. -/
theorem step_loss {r q : ℕ} (hr : 1 ≤ r) (hq : 0 < q) :
    ((2:ℝ)^q)⁻¹ * (r:ℝ)^(-(1:ℝ)/2) ≤ (r:ℝ)^(-order (steps r q)/2) := by
  let k := steps r q
  have hk : 1 ≤ k := Nat.succ_pos _
  have hk0 : 0 < (k:ℝ) := by positivity
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h0 := (width_upper r).trans (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (step_fit r hq))
  rw [pow_mul] at h0
  have h1 := Real.rpow_le_rpow (by positivity) h0 (inv_nonneg.mpr hk0.le)
  change (r:ℝ)^(k:ℝ)⁻¹ ≤ ((2^q:ℝ)^k)^((k:ℝ)⁻¹) at h1
  rw [← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ hk0.ne', Real.rpow_one] at h1
  have he : -order k / 2 = -((k:ℝ)⁻¹ / 2) + -1/2 := by
    unfold order
    ring
  change _ ≤ (r:ℝ)^(-order k / 2)
  rw [he, Real.rpow_add (by positivity), Real.rpow_neg (by positivity)]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hr1
    (by linarith [inv_pos.mpr hk0] : (k:ℝ)⁻¹ / 2 ≤ (k:ℝ)⁻¹)).trans h1
end
end Coin13.Growing
