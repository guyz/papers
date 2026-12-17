module
public import Coin13.Asymptotic

@[expose] public section

/-! Explicit large-party consequences, with the disagreement loss retained. -/
namespace Coin13.Growing
open Filter
noncomputable section

/-- The security hypothesis ranges over concrete suppression strategies. -/
def attainable (n r : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), P.r = r ∧ P.FailStopSecure e δ

theorem absorb {R p E : ℝ} (hr : 4608 ≤ R) (hp : p ≤ 2)
    (h : 1/2304 * R^(-p/2) ≤ 1/R^2 + 8*E) :
    1/36864 * R^(-p/2) ≤ E := by
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : R⁻¹ ≤ R^(-p/2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h2 : 4608 * (1 / R^2) ≤ R⁻¹ := by
    field_simp
    exact hr
  linarith only [h1,h2,h]

theorem finite_rate {n r k : ℕ} {e δ : ℝ} (hr : 4608 ≤ r)
    (hk : 1 ≤ k) (hn : 2 * count 4 k (width r) + 3 ≤ n)
    (h : attainable n r e δ) :
    1/36864 * (r:ℝ)^(-order k/2) ≤ 4*e+((r:ℝ)+1)*δ := by
  obtain ⟨T,Msg,ft,ne,P,rfl,hs⟩ := h
  exact absorb (by exact_mod_cast hr) (order_bounds hk).2
    (finite hk hn P (by omega) (width_upper _) hs)

/-- For every fixed power of r the factor in the lower bound is constant. -/
theorem polynomial {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, (r:ℝ)^α ≤ n →
    ∀ e δ : ℝ, attainable n r e δ →
      c * (r:ℝ)^(-(1:ℝ)/2) ≤ 4*e+((r:ℝ)+1)*δ := by
  obtain ⟨q,hq,hfit⟩ := fit_power hα (by decide : 1 < 4)
  refine ⟨1/36864 * ((2:ℝ)^q)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4608, hfit] with r hr hf
  intro n hn e δ ha
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (step_loss (by omega : 1 ≤ r) hq)
    (by norm_num : (0:ℝ) ≤ 1/36864))
      (finite_rate hr (Nat.succ_pos _) (hf n hn) ha)

/-- Every fixed exponent loss is available above some multiple of log r. -/
theorem superlogarithmic {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ r : ℕ, 4608 ≤ r → ∀ n : ℕ, M * width r ≤ n →
    ∀ e δ : ℝ, attainable n r e δ →
      1/36864 * (r:ℝ)^(-(1:ℝ)/2-η) ≤ 4*e+((r:ℝ)+1)*δ := by
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hη
  let k := j + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have h1 : (k:ℝ)⁻¹ < η := by simpa [k,one_div] using hj
  refine ⟨8*4^k+3, ?_⟩
  intro r hr n hn e δ ha
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  refine le_trans ?_ (finite_rate hr hk (fit_fixed hn) ha)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by unfold order; linarith)

end
end Coin13.Growing
