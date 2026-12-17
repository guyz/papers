module
public import Coin13.SamplingCost

@[expose] public section

/-! A numerical constant uniform over all moment orders and sample sizes. -/
namespace Coin13.Sampling.Cost
open Growing
noncomputable section

theorem fromCap {p ε δ H R W u z : ℝ}
    (hR : 1 ≤ R) (hp1 : 1 < p) (hp2 : p ≤ 2) (hH : Real.sqrt R ≤ H)
    (hH2 : H ≤ 2 * Real.sqrt R) (hu : u ≤ z) (hw : 0 ≤ W) (hW : W ≤ z)
    (hε : ε ≤ z) (hδ : δ ≤ z)
    (hc : 1/4 ≤ 5 * ε + δ + 2 * H * (ε + W^(1/p) + u) +
      2 * R * (W^(1/p) + u) / H) :
    1/16384 * R^(-p/2) ≤ z := by
  have hR0 : 0 < R := by linarith
  have hp : 0 < p := by linarith
  have hs : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hH0 : 0 < H := by linarith
  have hz : 0 ≤ z := hw.trans hW
  have h128 : 0 < 128 * Real.sqrt R := by positivity
  have lower : 1/16384 * R^(-p/2) ≤ (128 * Real.sqrt R)^(-p) := by
    rw [Real.sqrt_eq_rpow,Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hR0.le,show (1:ℝ)/2 * -p = -p/2 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      (1/16384:ℝ) = (128:ℝ)^(-(2:ℝ)) := by
        rw [Real.rpow_neg (by norm_num)]; norm_num [Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply le_trans lower
  by_cases h : z ≤ 1
  · let V := z^(1/p)
    have hv0 : 0 ≤ V := by unfold V; positivity
    have hzv : z ≤ V := by
      rcases hz.eq_or_lt with hh|hh
      · exact hh ▸ hv0
      exact (Real.rpow_one z).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hh h
        ((div_le_one hp).mpr hp1.le))
    have hWV : W^(1/p) ≤ V := Real.rpow_le_rpow hw hW (by positivity)
    have h1 : 2*H*(ε+W^(1/p)+u) ≤ 2*(2*Real.sqrt R)*(V+V+V) := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith : ε+W^(1/p)+u ≤ V+V+V)
        (by positivity : 0 ≤ 2*H)) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2*R*(W^(1/p)+u)/H ≤ 2 * Real.sqrt R*(V+V) := by
      rw [div_le_iff₀ hH0]
      have e : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hR0.le).symm
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith : W^(1/p)+u ≤ V+V)
        (by positivity : 0 ≤ 2*R)) ?_
      have h2' := mul_le_mul_of_nonneg_left hH
        (show 0 ≤ 2 * Real.sqrt R * (V+V) by positivity)
      linarith only [h2',congrArg (fun a => a*V) e]
    have h3 : V ≤ Real.sqrt R*V := le_mul_of_one_le_left hv0 hs
    have h4 : (128*Real.sqrt R)⁻¹ ≤ V := by
      rw [inv_le_iff_one_le_mul₀ h128]
      linarith only [hc,h1,h2,h3,hε,hδ,hzv]
    rw [Real.rpow_neg h128.le,← Real.inv_rpow h128.le]
    refine le_trans (Real.rpow_le_rpow (by positivity) h4 hp.le) ?_
    rw [show V = z^(1/p) by rfl,← Real.rpow_mul hz, one_div, inv_mul_cancel₀ hp.ne',
      Real.rpow_one]
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 128*Real.sqrt R)
      (by linarith : -p ≤ 0)).trans (le_of_not_ge h)

theorem absorb {R p e δ v : ℝ} (hr : 32768 ≤ R) (hp : p ≤ 2)
    (hd : 0 ≤ δ) (hv : 0 ≤ v)
    (h : 1/16384 * R^(-p/2) ≤ 1/R^2 + 8*(2*e+(R+1)*δ+v)+2*v) :
    1/524288 * R^(-p/2) ≤ e+(R+1)*δ+v := by
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : R⁻¹ ≤ R^(-p/2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h2 : 32768 * (1 / R^2) ≤ R⁻¹ := by
    field_simp
    exact hr
  linarith only [h1,h2,h,mul_nonneg (by linarith : 0 ≤ R+1) hd,hv]

end
end Coin13.Sampling.Cost
