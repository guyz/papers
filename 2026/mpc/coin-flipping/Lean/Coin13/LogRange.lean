module
public import Coin13.Main

@[expose] public section

/-! The logarithmic regime for finite protocols. We write r^α ≤ 2^n to
avoid rounding logarithms. Neither the alphabet nor the tape sizes are fixed. -/
namespace Coin13.LogRange
open Filter Topology
noncomputable section

def a (p : ℝ) := contr p (1/2) (2 ^ (2-p))

theorem choose {α : ℝ} (hα : 2 < α) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ a p < (2:ℝ) ^ (-2 / α) := by
  have ha : a 2 = 1 / 2 := by
    unfold a contr
    norm_num [Real.rpow_ofNat]
  have hc : Continuous a := by
    unfold a contr
    apply Continuous.add
    · exact Real.continuous_const_rpow (by norm_num)
    · exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp
        (continuous_const.sub continuous_id)).mul
        (Real.continuous_const_rpow (by norm_num : (1:ℝ)/2 ≠ 0))
  have h0 : 0 < α := by linarith
  have hb : a 2 < (2:ℝ) ^ (-2/α) := by
    rw [ha, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      ((lt_div_iff₀ h0).2 (by linarith))
  have ht : Tendsto a (𝓝[<] (2:ℝ)) (𝓝 (a 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 2)
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] (2:ℝ), 1 < x :=
    (lt_mem_nhds (by norm_num : (1:ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] (2:ℝ), x < 2 := self_mem_nhdsWithin
  exact (h1.and (h2.and (ht.eventually_lt_const hb))).exists

theorem residual {α R A : ℝ} {n : ℕ} (hα : 2 < α) (hR : 0 < R)
    (hA : 0 ≤ A) (ha : A ≤ (2:ℝ)^(-2/α)) (hn : R^α ≤ (2:ℝ)^n) :
    R * A^((n-3)/2) ≤ 4 := by
  have h0 : 0 < α := by linarith
  have h1 := Real.rpow_le_rpow (by positivity) hn (show 0 ≤ 1/α by positivity)
  rw [← Real.rpow_mul hR.le, mul_one_div_cancel h0.ne', Real.rpow_one,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at h1
  let m := (n-3)/2
  have hc : (n:ℝ) ≤ 2 * (m:ℝ) + 4 := by
    exact_mod_cast (show n ≤ 2*m+4 by unfold m; omega)
  calc
    _ ≤ (2:ℝ)^((n:ℝ)*(1/α)) * ((2:ℝ)^(-2/α))^m :=
      mul_le_mul h1 (pow_le_pow_left₀ hA ha _) (pow_nonneg hA _) (by positivity)
    _ = (2:ℝ)^(((n:ℝ)-2*m)/α) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_iff₀ h0).2 (by linarith))
    _ = _ := by norm_num [Real.rpow_ofNat]

/-- Above every logarithmic threshold α > 2, there is a fixed improvement η > 0
over inverse-round bias, up to the loss from fixed-cutoff disagreement. -/
theorem logarithmic {α : ℝ} (hα : 2 < α) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 3 ≤ n →
      R ^ α ≤ (2:ℝ)^n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r:ℝ) = R →
        ∀ e δ : ℝ, P.Secure e δ → c * R ^ (-1 + η) ≤ 4 * e + (R + 1) * δ := by
  obtain ⟨p,hp,hp',ha⟩ := choose hα
  have hα0 : 0 < α := by linarith
  have ha0 : 0 ≤ a p := by
    unfold a contr
    have : 0 < 1 - (1:ℝ)/2 := by norm_num
    positivity
  have ha1 : a p < 1 := ha.trans
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hα0))
  let K := max 1 (2 * p * (1/2) / (1 - a p))
  let H := (48:ℝ)^(-p)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hH : 0 < H := by dsimp [H]; positivity
  have hη : 0 < 1 - p/2 := by linarith
  refine ⟨1 - p/2, H / (2*K), hη, by positivity, ?_⟩
  have hb := (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (8/H))
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with R hbig hR
  intro n hn hnr T inst ne Msg P hr e δ hs
  have hR0 : 0 < R := by linarith
  have hpR : 1 ≤ P.r := by exact_mod_cast (hR.trans_eq hr.symm)
  let m := (n-3)/2
  have hnm : 2*m+3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; unfold m; omega
  have h := hs.paths_bound hpR hp (ρ:=1/2) (by norm_num) (by norm_num)
    (C:=(2:ℝ)^(2-p)) (by positivity) (scalarIneq_two_rpow hp hp'.le) ha1 m hnm
  change (48 * Real.sqrt P.r)^(-p) ≤ a p ^ m + K * (4 * e + ((P.r:ℝ)+1)*δ) at h
  rw [hr, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hR0.le, show 1/(2:ℝ)* -p = -1+(1-p/2) by ring] at h
  have h1 : R * a p ^ m ≤ 4 := residual hα hR0 ha0 ha.le hnr
  have h2 : 8 ≤ R ^ (1-p/2) * H := (div_le_iff₀ hH).mp hbig
  have h3 : R * R ^ (-1+(1-p/2)) = R ^ (1-p/2) := by
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h4 : 2 * a p ^ m ≤ H * R ^ (-1+(1-p/2)) := by
    apply le_of_mul_le_mul_left _ hR0
    rw [mul_left_comm R H, h3]
    linarith only [h1, h2]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2*K by positivity)).mpr
  change H * R ^ (-1+(1-p/2)) ≤ a p ^ m + K * (4 * e + (R+1)*δ) at h
  linarith only [h, h4]

end
end Coin13.LogRange
