module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The exponential prefactor from the real-valued two-block path estimate. -/
namespace Coin13.Prefactor
open Filter Topology
noncomputable section

def j (n : ℕ) := (2 * (n - 5)) / 7
def labels (n : ℕ) := (7 * j n + 3) / 4
def rounds (n : ℕ) : ℝ := 2 ^ j n

theorem fits {n : ℕ} (hn : 5 ≤ n) : 2 * labels n + 3 ≤ n := by
  unfold labels j
  omega

theorem power (n : ℕ) (p : ℝ) :
    rounds n ^ p = (2:ℝ) ^ ((j n:ℝ) * p) :=
  (Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm

theorem growth (n : ℕ) :
    (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ 2 * rounds n ^ ((1:ℝ)/5) := by
  rw [power]
  have h : 2 * n ≤ 7 * j n + 17 := by unfold j; omega
  have hc : 2 * (n:ℝ) ≤ 7 * (j n:ℝ) + 17 := by exact_mod_cast h
  calc
    _ ≤ (2:ℝ) ^ (1 + (j n:ℝ) * ((1:ℝ)/5)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]

theorem decay {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (h : (2:ℝ)^16*a^35 < 1) :
    Tendsto (fun n => rounds n ^ ((4:ℝ)/5) * a ^ labels n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => j n / 20) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨70*b+5,fun n hn => by dsimp [j]; omega⟩
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).comp ht
  have h1 : Tendsto (fun n => (2:ℝ)^16 * (2^16*a^35)^(j n / 20)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h0.const_mul ((2:ℝ)^16)
  apply squeeze_zero' _ _ h1
  · exact Eventually.of_forall (fun n => by dsimp [rounds]; positivity)
  · apply Eventually.of_forall
    intro n
    let k := j n / 20
    have hk : j n ≤ 20*k + 19 := by dsimp [k]; omega
    have hk' : (j n:ℝ) ≤ 20*(k:ℝ)+19 := by exact_mod_cast hk
    have hx : rounds n ^ ((4:ℝ)/5) ≤ (2:ℝ) ^ (16 + 16*k) := by
      rw [power, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    have hy : a ^ labels n ≤ a ^ (35*k) :=
      pow_le_pow_of_le_one ha ha' (by dsimp [labels,k]; omega)
    calc
      _ ≤ 2^(16+16*k)*a^(35*k) := mul_le_mul hx hy (by positivity) (by positivity)
      _ = _ := by rw [pow_add, pow_mul, pow_mul, mul_pow]; change
                    (2:ℝ)^16 * ((2:ℝ)^16)^k * (a^35)^k = 2^16 * ((2^16)^k*(a^35)^k)
                  ring

/-- The last step uses only the finite path inequality, the claimed upper
bound and a negligible additive error after multiplication by the rounds. -/
theorem necessary (F bias noise : ℕ → ℝ) {c C a : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (h : (2:ℝ)^16*a^35 < 1)
    (small : Tendsto (fun n => rounds n * noise n) atTop (𝓝 0))
    (paths : ∀ᶠ n in atTop, c * rounds n ^ (-(4:ℝ)/5) ≤
      bias n + C * (a^labels n + noise n))
    (upper : ∀ᶠ n in atTop, bias n ≤ F n / rounds n + noise n) :
    ∀ᶠ n : ℕ in atTop, c/4 * (2:ℝ)^(2*(n:ℝ)/35) ≤ F n := by
  have hz : Tendsto (fun n => C*(rounds n ^ ((4:ℝ)/5) * a ^ labels n)) atTop (𝓝 0) := by
    simpa using (decay ha ha' h).const_mul C
  have hn : Tendsto (fun n => (C+1)*(rounds n * noise n)) atTop (𝓝 0) := by
    simpa using small.const_mul (C+1)
  filter_upwards [paths, upper, hz.eventually_lt_const (show 0 < c/4 by positivity),
    hn.eventually_lt_const (show 0 < c/4 by positivity)] with n hp hu hd he
  have h1 : 1 ≤ rounds n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hr : 0 < rounds n := by linarith
  have h2 : 1 ≤ rounds n ^ ((1:ℝ)/5) := Real.one_le_rpow h1 (by norm_num)
  have hp' : rounds n ^ (-(4:ℝ)/5) * rounds n = rounds n ^ ((1:ℝ)/5) := by
    calc
      _ = rounds n ^ (-(4:ℝ)/5) * rounds n ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  have ha2 : rounds n ^ ((4:ℝ)/5) * rounds n ^ ((1:ℝ)/5) = rounds n := by
    rw [← Real.rpow_add hr]; norm_num
  have hb := mul_le_mul_of_nonneg_right hp hr.le
  rw [mul_assoc, hp'] at hb
  have hi := mul_le_mul_of_nonneg_right hu hr.le
  rw [add_mul, div_mul_cancel₀ _ hr.ne'] at hi
  have hd' := mul_le_mul_of_nonneg_right hd.le (by positivity : 0 ≤ rounds n ^ ((1:ℝ)/5))
  have hw := congrArg (fun z => C*z*a^labels n) ha2
  have hw' := mul_le_mul_of_nonneg_left h2 hc.le
  have hg := mul_le_mul_of_nonneg_left (growth n) hc.le
  linarith only [hb,hi,hd',he,hw,hw',hg]

end
end Coin13.Prefactor
