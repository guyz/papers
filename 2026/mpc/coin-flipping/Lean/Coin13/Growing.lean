module
public import Coin13.Operational

@[expose] public section

/-! Uniform estimates as the moment order tends to one. -/
namespace Coin13.Growing
open Filter Topology
noncomputable section

def order (k : ℕ) : ℝ := 1 + (k:ℝ)⁻¹
def prob (B k : ℕ) : ℝ := ((B:ℝ)^k)⁻¹
def count (B k J : ℕ) : ℕ := 4 * B^k * J

theorem order_bounds {k : ℕ} (hk : 1 ≤ k) : 1 < order k ∧ order k ≤ 2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold order
  constructor
  · exact lt_add_of_pos_right _ (inv_pos.mpr (by linarith))
  · linarith [inv_le_one_of_one_le₀ h]

theorem prob_bounds {B k : ℕ} (hB : 1 < B) (hk : 1 ≤ k) :
    0 < prob B k ∧ prob B k < 1 := by
  have hb : (1:ℝ) < B := by exact_mod_cast hB
  have hb' := one_lt_pow₀ hb (show k ≠ 0 by omega)
  exact ⟨by unfold prob; positivity, inv_lt_one_of_one_lt₀ hb'⟩

theorem contraction {B k : ℕ} {C : ℝ} (hB : 1 < B) (hk : 1 ≤ k)
    (hC : 0 ≤ C) (hc : 2*C ≤ B) :
    0 ≤ contr (order k) (prob B k) C ∧
    contr (order k) (prob B k) C ≤ 1 - prob B k / 2 := by
  obtain ⟨hρ, hρ'⟩ := prob_bounds hB hk
  have hp := (order_bounds hk).1
  have hb : (0:ℝ) < B := by positivity
  have h1 := Real.rpow_le_self_of_le_one (by linarith : 0 ≤ 1-prob B k)
    (by linarith) hp.le
  have h2 : prob B k ^ order k = prob B k * (B:ℝ)⁻¹ := by
    rw [order, Real.rpow_add hρ, Real.rpow_one]
    congr 1
    unfold prob
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hb.le,
      mul_inv_cancel₀ (by positivity : (k:ℝ) ≠ 0), Real.rpow_one]
  have h3 : C * (B:ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hb (by norm_num)]
    linarith
  have h4 : 0 ≤ 1 - prob B k := by linarith
  unfold contr
  constructor
  · positivity
  · rw [h2]
    linarith only [h1, mul_le_mul_of_nonneg_left h3 hρ.le]

theorem residual {B k : ℕ} (J : ℕ) {a R : ℝ} (hB : 1 < B)
    (ha0 : 0 ≤ a) (ha : a ≤ 1 - prob B k / 2)
    (hr : 0 < R) (hR : R ≤ 2^J) :
    a ^ count B k J ≤ 1 / R^2 := by
  have hb : (0:ℝ) < B := by positivity
  have hρ : 0 < prob B k := by unfold prob; positivity
  have h1 : a * (1 + prob B k / 2) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1+prob B k/2),
      sq_nonneg (prob B k)]
  have h2 : 3/2 ≤ (1 + prob B k / 2)^(B^k) := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ prob B k / 2) (B^k)
    have h' : ((B^k:ℕ):ℝ) * (prob B k / 2) = 1/2 := by
      rw [Nat.cast_pow, prob]
      field_simp
    linarith
  have h3 : a^(B^k) ≤ 2/3 := by
    have h := pow_le_pow_left₀ (by positivity) h1 (B^k)
    rw [mul_pow, one_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left h2 (pow_nonneg ha0 (B^k))]
  have h4 : a^(4 * B^k) * (2:ℝ)^2 ≤ 1 := by
    rw [mul_comm 4, pow_mul]
    linarith only [pow_le_pow_left₀ (by positivity) h3 4]
  apply (le_div_iff₀ (by positivity : 0 < R^2)).2
  have h5 := pow_le_pow_left₀ (by positivity) h4 J
  rw [mul_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm 2 J, pow_mul (2:ℝ) J] at h5
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2)
    (pow_nonneg ha0 (count B k J))) h5

theorem coefficient {p ρ a : ℝ} (hp : p ≤ 2) (hρ : 0 < ρ) (ha : a ≤ 1 - ρ/2) :
    max 1 (2*p*ρ/(1-a)) ≤ (8:ℝ) := by
  refine max_le (by norm_num) ((div_le_iff₀ (by linarith : 0 < 1-a)).2 ?_)
  nlinarith

theorem lower {p R : ℝ} (hp : p ≤ 2) (hR : 0 < R) :
    (1/2304:ℝ) * R ^ (-p / 2) ≤ (48 * Real.sqrt R) ^ (-p) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hR.le, show (1:ℝ)/2 * -p = -p/2 by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (1/2304:ℝ) = (48:ℝ)^(-(2:ℝ)) := by
                      rw [Real.rpow_neg (by norm_num)]
                      norm_num [Real.rpow_ofNat]
    _ ≤ (48:ℝ)^(-p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The uniform finite inequality. The protocol hypothesis here ranges over
all static suppression strategies, and does not require sampling. -/
theorem finite {n k J : ℕ} (hk : 1 ≤ k) (hn : 2 * count 4 k J + 3 ≤ n)
    {T : Fin n → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] {Msg : Type*}
    (P : Protocol (Fin n) T Msg) (hr : 1 ≤ P.r) (hR : (P.r:ℝ) ≤ 2^J)
    {e δ : ℝ} (hs : P.FailStopSecure e δ) :
    (1/2304:ℝ) * (P.r:ℝ) ^ (-(order k)/2) ≤
      1 / (P.r:ℝ)^2 + 8 * (4*e+((P.r:ℝ)+1)*δ) := by
  obtain ⟨hp, hp'⟩ := order_bounds hk
  obtain ⟨hρ,hρ'⟩ := prob_bounds (by decide : 1 < 4) hk
  let C := (2:ℝ)^(2-order k)
  have hC : 0 < C := by unfold C; positivity
  have hC2 : 2 * C ≤ (↑(4:ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 2-order k ≤ 1)
    rw [Real.rpow_one] at h
    norm_num
    exact mul_le_mul_of_nonneg_left h (by norm_num) |>.trans (by norm_num)
  obtain ⟨ha0,ha⟩ := contraction (by decide : 1 < 4) hk hC.le hC2
  have h1 := hs.secure.paths_bound hr hp hρ.le hρ' hC.le (scalarIneq_two_rpow hp hp')
    (by linarith) (count 4 k J) (by simpa using hn)
  have h2 := coefficient hp' hρ ha
  have h3 := hs.secure.epsOf_nonneg (⟨0,by omega⟩ : Fin n)
  have h4 : 0 < (P.r:ℝ) := by positivity
  exact (lower hp' h4).trans (h1.trans (add_le_add
    (residual J (by decide : 1 < 4) ha0 ha h4 hR) (mul_le_mul_of_nonneg_right h2 h3)))

end
end Coin13.Growing
