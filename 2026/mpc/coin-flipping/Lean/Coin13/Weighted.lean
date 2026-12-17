module
public import Coin13.SampleBridge
public import Coin13.Growing

@[expose] public section

/-! The positive cut of a weighted signed power uses only rational comparisons.
Negating the input gives the other sign. -/
namespace Coin13.Sampling.Bridge
open Growing

def index (k L : ℕ) (w x : ℚ) : ℕ :=
  Nat.findGreatest (fun j => (j:ℚ)^k ≤ (w*L)^k * max x 0) L

theorem comparison {k : ℕ} (hk : 1 ≤ k) {w x : ℚ} (hw : 0 ≤ (w:ℝ)) (j L : ℕ) :
    (j:ℚ)^k ≤ (w*L)^k * max x 0 ↔
    j ≤ ⌊max ((w:ℝ)*phi (order k) x) 0 * L⌋₊ := by
  have he : max ((w:ℝ)*phi (order k) x) 0 =
      (w:ℝ)*(max (x:ℝ) 0)^((k:ℝ)⁻¹) := by
    unfold phi order
    rw [add_sub_cancel_left]
    rcases lt_trichotomy (x:ℝ) 0 with hh|hh|hh
    · rw [Real.sign_of_neg hh, max_eq_right hh.le, Real.zero_rpow (by positivity), mul_zero,
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))]
    · rw [hh, Real.sign_zero, zero_mul, mul_zero, max_self, Real.zero_rpow (by positivity), mul_zero]
    · rw [Real.sign_of_pos hh, one_mul, abs_of_pos hh, max_eq_left hh.le, max_eq_left (by positivity)]
  have hp : ((max (x:ℝ) 0)^((k:ℝ)⁻¹))^k = max (x:ℝ) 0 := by
    rw [← Real.rpow_mul_natCast (by positivity),
      inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0), Real.rpow_one]
  rw [he, ← Rat.cast_le (K:=ℝ), Nat.le_floor_iff (by positivity)]
  push_cast
  rw [mul_right_comm (w:ℝ) _ (L:ℝ), ← hp, ← mul_pow]
  rw [pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega), hp]

theorem weighted {k L : ℕ} (hk : 1 ≤ k) {w x : ℚ} (hw : 0 ≤ (w:ℝ))
    (hw' : (w:ℝ) ≤ 1) (hx : |(x:ℝ)| ≤ 1) :
    (index k L w x : ℝ)/L = cut L ((w:ℝ)*phi (order k) x) := by
  have hb : max ((w:ℝ)*phi (order k) x) 0 ≤ 1 :=
    max_le (le_trans (le_abs_self _) (by
      rw [abs_mul, abs_of_nonneg hw]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (abs_phi_le_one (order_bounds hk).1.le hx))) zero_le_one
  have hu := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg L) hb)
  have he : index k L w x = ⌊max ((w:ℝ)*phi (order k) x) 0 * L⌋₊ := by
    unfold index
    apply Nat.findGreatest_eq_iff.mpr
    exact ⟨hu, fun _ => (comparison hk hw _ _).2 le_rfl,
      fun _ hj _ h => hj.not_ge ((comparison hk hw _ _).1 h)⟩
  rw [he,cut]

end Coin13.Sampling.Bridge
