module
public import Coin13.ThresholdRates

@[expose] public section

/-! The prefactor for threshold experiments with explicit polynomial precision. -/
namespace Coin13.Threshold
open Filter Topology Prefactor Operational
noncomputable section

def precision (l r : ℕ) := (r*(l+1))^3

def familyAt (l n : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), (P.r:ℝ) = rounds n ∧
    ∀ hn : 5 ≤ n, secureAt (fits hn) (8/5) 2 5 (precision l P.r) P e δ

theorem loss {r l : ℕ} (hr : 1 ≤ r) :
    1/(2 * (precision l r:ℝ)) ≤ 1/((l:ℝ)+1)^3 := by
  unfold precision
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_pow,← mul_assoc]
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact le_mul_of_one_le_left (by positivity) (by linarith only [one_le_pow₀ (n:=3) hr1])

theorem negligible_grid :
    Tendsto (fun n : ℕ => rounds n * (1/((((2^n : ℕ):ℝ)+1)^3))) atTop (𝓝 0) := by
  have hJ : Tendsto (fun n : ℕ => (↑(2^n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  have hN : Tendsto (fun n : ℕ => (↑(2^n:ℕ):ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hJ
  have ht : Tendsto (fun n : ℕ => ((((2^n:ℕ):ℝ)+1)^2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hN).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold rounds; positivity) ?_ ht
  apply Eventually.of_forall
  intro n
  have hr : rounds n ≤ (↑(2^n:ℕ):ℝ)+1 := by linarith only [roundBound n]
  refine le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  field_simp
  exact le_rfl

/-- Security for only the explicit lists, with l = 2^n in the proof.
No bound on any unlisted stopping rule is required. -/
theorem exponential (F η δ : ℕ → ℝ) (hη : negligible η) (hd : negligible δ)
    (family : ∀ᶠ l : ℕ in atTop,
      familyAt l (Nat.log 2 l) (F (Nat.log 2 l) / rounds (Nat.log 2 l) + η l + 1/((l:ℝ)+1)^3) (δ l)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  let noise := fun n => (4 * η (2^n) + (rounds n + 1) * δ (2^n)) + 5*(1/((((2^n : ℕ):ℝ)+1)^3))
  have small : Tendsto (fun n => rounds n * noise n) atTop (𝓝 0) := by
    have ht := (negligible_substitution η δ hη hd).add (negligible_grid.const_mul 5)
    rw [mul_zero, zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    unfold noise
    ring
  have hN : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hd0 : Tendsto δ atTop (𝓝 0) := by simpa using hd.2 0
  have h1 := hN.eventually (hd0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)))
  rw [show cStar / 128 = cStar / 32 / 4 by ring]
  apply necessary F (fun n => F n / rounds n) noise (C:=1)
    (div_pos cStar_pos (by norm_num)) Coin13.contraction.1 Coin13.contraction.2.1
    Coin13.contraction.2.2 small
  · filter_upwards [hN.eventually family,h1,eventually_ge_atTop 5,hN.eventually hd.1,
      hN.eventually hη.1] with n hn hδ h5 hd' hη'
    simp only [Nat.log_pow (by decide : 1 < 2)] at hn
    obtain ⟨T,Msg,ft,ne,P,hr,hP⟩ := hn
    have hpr : 1 ≤ P.r := by
      have hu : 1 ≤ (P.r:ℝ) := hr.symm ▸ one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      exact_mod_cast hu
    have h := effRate (fits h5) P hpr
      (show 0 < precision (2^n) P.r by unfold precision; positivity) (hP h5) hδ
    rw [hr] at h
    have h2 : 0 ≤ noise n := by unfold noise rounds; positivity
    unfold noise at *
    linarith only [h,h2,pow_nonneg Coin13.contraction.1 (labels n), loss (l:=2^n) hpr]
  · filter_upwards [hN.eventually hd.1,hN.eventually hη.1] with n hn hu
    exact le_add_of_nonneg_right (by unfold noise rounds; positivity)

end
end Coin13.Threshold
