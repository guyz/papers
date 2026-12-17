module
public import Coin13.Operational

@[expose] public section

/-! The security parameter and the sequence of round counts. -/
namespace Coin13.Operational
open Filter Topology Prefactor
noncomputable section

/-- Nonnegative negligible error as a function of the security parameter. -/
def negligible (f : ℕ → ℝ) : Prop :=
  (∀ᶠ l in atTop, 0 ≤ f l) ∧
  ∀ k : ℕ, Tendsto (fun l : ℕ => (l : ℝ)^k * f l) atTop (𝓝 0)

theorem roundBound (n : ℕ) : rounds n ≤ ((2^n : ℕ) : ℝ) := by
  unfold rounds
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  unfold j
  omega

theorem negligible_substitution (η δ : ℕ → ℝ) (hη : negligible η) (hd : negligible δ) :
    Tendsto (fun n => rounds n * (4 * η (2^n) + (rounds n + 1) * δ (2^n))) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz := (((hη.2 1).comp hN).const_mul 4).add (((hd.2 2).comp hN).const_mul 2)
  rw [mul_zero, mul_zero, zero_add] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [hN.eventually hη.1, hN.eventually hd.1] with n hn hδ
    have hr : 0 < rounds n := by unfold rounds; positivity
    positivity
  · filter_upwards [hN.eventually hη.1, hN.eventually hd.1] with n hn hδ
    dsimp only [Function.comp_apply] at *
    have hr : 1 ≤ rounds n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have h1 := roundBound n
    have h2 : rounds n * (rounds n + 1) ≤ 2 * ((2^n : ℕ) : ℝ)^2 := by
      have := mul_le_mul h1 (show rounds n + 1 ≤ 2 * ((2^n : ℕ) : ℝ) by linarith)
        (by linarith) (by positivity)
      linarith only [this]
    linarith only [mul_le_mul_of_nonneg_right h1 hn, mul_le_mul_of_nonneg_right h2 hδ]

/-- Substitution l = 2^n reaches every sufficiently large n. -/
theorem securityParameter (F η δ : ℕ → ℝ) (hη : negligible η) (hd : negligible δ)
    (family : ∀ᶠ l : ℕ in atTop,
      existsProtocol (Nat.log 2 l) (F (Nat.log 2 l) / rounds (Nat.log 2 l) + η l) (δ l)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  have hN : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hd0 : Tendsto δ atTop (𝓝 0) := by simpa using hd.2 0
  apply exponential F (fun n => η (2^n)) (fun n => δ (2^n)) (hN.eventually hη.1) _
    (negligible_substitution η δ hη hd)
  · filter_upwards [hN.eventually family] with n hn
    simpa only [Nat.log_pow (by decide : 1 < 2)] using hn
  · exact hN.eventually (hd.1.and (hd0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))))

end
end Coin13.Operational
