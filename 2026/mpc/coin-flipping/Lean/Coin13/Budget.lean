module
public import Coin13.Asymptotic
public import Coin13.SecurityParameter
public import Coin13.Grid
public import Coin13.EfficientMoment

@[expose] public section

/-! Polynomial enumeration in the logarithmic range. -/
namespace Coin13.Budget
open Filter Topology Growing Prefactor
noncomputable section

theorem grid {p : ℝ} (hp : 1 ≤ p) {L : ℕ} (hL : 0 < L) :
    Approx p (1/L) (Grid.rounded p L) :=
  ⟨fun x hx => (Grid.bounds hp hL x hx).1, fun x hx => (Grid.bounds hp hL x hx).2⟩

/-- Rational choices of p suffice, with numerator j+1 and denominator j+2
for the exponent of the signed power. -/
def ord (j : ℕ) : ℝ := 1 + ((j:ℝ)+1)/((j:ℝ)+2)

theorem rational {α : ℝ} (hα : 2 < α) :
    ∃ j : ℕ, 1 < ord j ∧ ord j < 2 ∧ LogRange.a (ord j) < (2:ℝ)^(-2/α) := by
  have ha : LogRange.a 2 = 1/2 := by
    unfold LogRange.a contr
    norm_num [Real.rpow_ofNat]
  have hc : Continuous LogRange.a := by
    unfold LogRange.a contr
    apply Continuous.add
    · exact Real.continuous_const_rpow (by norm_num)
    · exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp
        (continuous_const.sub continuous_id)).mul
        (Real.continuous_const_rpow (by norm_num : (1:ℝ)/2 ≠ 0))
  have h0 : 0 < α := by linarith
  have hb : LogRange.a 2 < (2:ℝ)^(-2/α) := by
    rw [ha, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((lt_div_iff₀ h0).2 (by linarith))
  have hv : Tendsto (fun j : ℕ => (j:ℝ) + 2) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with j hj
      linarith
  have ht : Tendsto ord atTop (𝓝 2) := by
    have hl : Tendsto (fun j : ℕ => 2 - 1 / ((j:ℝ)+2)) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hv))
    have heq : (fun j : ℕ => 2 - 1 / ((j:ℝ)+2)) = ord := by
      funext j
      unfold ord
      field_simp
      ring
    rwa [← heq]
  obtain ⟨j,hj⟩ := (((hc.tendsto 2).comp ht).eventually_lt_const hb).exists
  refine ⟨j, ?_, ?_, hj⟩
  · unfold ord
    exact lt_add_of_pos_right _ (by positivity)
  · unfold ord
    have := (div_lt_one (show 0 < (j:ℝ)+2 by positivity)).2
      (by linarith : (j:ℝ)+1 < (j:ℝ)+2)
    linarith

def budget (n r b : ℕ) := min n (width r * b)
def size (n r b : ℕ) := (budget n r b - 3) / 2

theorem fits_log {n r b : ℕ} (hn : 3 ≤ n) (hb : 3 ≤ b) :
    2 * size n r b + 3 ≤ n := by
  have h : 1 ≤ width r := Nat.succ_pos _
  have : 3 ≤ width r * b := hb.trans (Nat.le_mul_of_pos_left b h)
  unfold size budget
  omega

theorem covers {n r b : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : α ≤ b)
    (hn : (r:ℝ)^α ≤ (2:ℝ)^n) :
    (r:ℝ)^α ≤ (2:ℝ)^budget n r b := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold budget
  rcases le_total n (width r * b) with h | h
  · rwa [min_eq_left h]
  rw [min_eq_right h, pow_mul]
  have h1 := Real.rpow_le_rpow_of_exponent_le hr' hα
  rw [Real.rpow_natCast] at h1
  exact h1.trans (pow_le_pow_left₀ (by positivity) (width_upper r) b)

theorem polynomial {n r b : ℕ} (hr : 1 ≤ r) :
    2 ^ size n r b ≤ (2*r)^b := by
  have hm : size n r b ≤ width r*b := by unfold size budget; omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
  rw [pow_mul]
  have h : 2 ^ width r ≤ 2*r := by
    rw [width, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega : r ≠ 0))
  exact Nat.pow_le_pow_left h b

/-- For the explicit rate use the floor of log r; the constant factor lost
by this rounding disappears in the asymptotic estimate. -/
def anchor (r : ℕ) := (7 * Nat.log 2 r + 1)/2 + 5

theorem anchor_rounds (r : ℕ) : rounds (anchor r) = (2:ℝ)^Nat.log 2 r := by
  have : j (anchor r) = Nat.log 2 r := by unfold j anchor; omega
  rw [rounds, this]

theorem explicit_fit {n r : ℕ} (h : 7 * Nat.log 2 r + 10 ≤ 2*n) :
    2 * labels (anchor r) + 3 ≤ n ∧ 2 ^ labels (anchor r) ≤ r^2 ∨ r = 0 := by
  by_cases h0 : r = 0
  · exact Or.inr h0
  have h1 := fits (show 5 ≤ anchor r by unfold anchor; omega)
  refine Or.inl ⟨h1.trans (by unfold anchor; omega), ?_⟩
  have hx : labels (anchor r) ≤ Nat.log 2 r * 2 := by unfold labels j anchor; omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ h0) _

theorem explicit_decay :
    Tendsto (fun r : ℕ => (r:ℝ)^((4:ℝ)/5) * aStar^labels (anchor r)) atTop (𝓝 0) := by
  have hg : Tendsto anchor atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2^b)] with r hr
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
    unfold anchor
    omega
  have h := (decay contraction.1 contraction.2.1 contraction.2.2).comp hg
  have hu := h.const_mul ((2:ℝ)^((4:ℝ)/5))
  rw [mul_zero] at hu
  have ha := contraction.1
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hu
  apply Eventually.of_forall
  intro r
  change _ ≤ (2:ℝ)^((4:ℝ)/5) * (rounds (anchor r)^((4:ℝ)/5) * aStar^labels (anchor r))
  rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by unfold rounds; positivity), anchor_rounds]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have hw := width_upper r
  rwa [width, pow_succ, mul_comm] at hw
end
end Coin13.Budget
