module
public import Adaptive.Ideal

/-! Statistical distance for a randomized adversary. A mixture over
fixed adversary coins may use arbitrary real weights. The output can
include the coins themselves and the joint party outputs. -/
@[expose] public section
noncomputable section
namespace CRTActive.Replay.System
open Finset

variable {Ω W C : Type} [Fintype Ω] [Fintype C] {lam : ℕ}

def frequency (f : Ω → W) (accept : W → Prop) [DecidablePred accept] : ℝ :=
  ((univ.filter fun w => accept (f w)).card : ℝ) / (Fintype.card Ω : ℝ)

theorem frequencyBound {f g : Ω → W} (h : TV lam f g)
    (test : W → Prop) [inst : DecidablePred test] :
    |frequency f test - frequency g test| ≤ 1 / (2:ℝ)^lam := by
  let a := (univ.filter fun w => test (f w)).card
  let b := (univ.filter fun w => test (g w)).card
  have e : 2^lam * ((a-b)+(b-a)) ≤ Fintype.card Ω := h test
  have u : (2:ℝ)^lam * |(a:ℝ)-b| ≤ Fintype.card Ω := by
    rcases le_total b a with ba | ab
    · rw [Nat.sub_eq_zero_of_le ba,add_zero] at e
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ba)),← Nat.cast_sub ba]
      exact_mod_cast e
    · rw [Nat.sub_eq_zero_of_le ab,zero_add] at e
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ab)),← Nat.cast_sub ab]
      exact_mod_cast e
  unfold frequency
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card Ω)]
  by_cases hv : Fintype.card Ω = 0
  · rw [hv,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact u

def mixture (weight : C → ℝ) (f : C → Ω → W) (test : W → Prop) [DecidablePred test] : ℝ :=
  ∑ i, weight i * frequency (f i) test

theorem randomized {f g : C → Ω → W} (h : ∀ i, TV lam (f i) (g i))
    (weight : C → ℝ) (nonneg : ∀ i, 0 ≤ weight i) (mass : ∑ i, weight i = 1)
    (test : W → Prop) [DecidablePred test] :
    |mixture weight f test - mixture weight g test| ≤ 1 / (2:ℝ)^lam := by
  unfold mixture
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i, weight i * (1 / (2:ℝ)^lam) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg i)]
      exact mul_le_mul_of_nonneg_left (frequencyBound (h i) test) (nonneg i)
    _ = _ := by rw [← sum_mul,mass,one_mul]

end CRTActive.Replay.System
