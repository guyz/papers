module
public import Coin13.Scalar
public import Coin13.Polynomial

@[expose] public section

namespace Coin13.Roots
noncomputable section

def root (u : ℝ) := Real.sign u * |u| ^ ((1:ℝ)/5)

theorem powers (u : ℝ) : root u ^ 5 = u ∧ root u ^ 8 = |u| ^ ((8:ℝ)/5) ∧
    root u ^ 3 = phi ((8:ℝ)/5) u := by
  unfold root phi
  simp only [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg u)]
  norm_num
  rcases lt_trichotomy u 0 with hu | hu | hu
  · norm_num [Real.sign_of_neg hu, abs_of_neg hu]
  · subst u; norm_num
  · simp [Real.sign_of_pos hu, abs_of_pos hu]

theorem scaled (x y : ℝ) :
    (x^5 + y^5)^8 ≤ (x^8 + 8/5*x^3*y^5 + 31/25*y^8)^5 := by
  have h := both x y
  unfold diff at h
  have e : (25*x^8 + 40*x^3*y^5 + 31*y^8)^5 =
      25^5 * (x^8 + 8/5*x^3*y^5 + 31/25*y^8)^5 := by
    rw [← mul_pow]
    congr 1
    ring
  rw [e] at h
  exact le_of_mul_le_mul_left (sub_nonneg.mp h) (by norm_num : (0:ℝ) < 25^5)

theorem scalar : ScalarIneq ((8:ℝ)/5) (31/25) := by
  intro u v
  obtain ⟨a,b,c⟩ := powers u
  obtain ⟨d,e,_⟩ := powers v
  have hp := scaled (root u) (root v)
  rw [a,b,c,d,e] at hp
  apply (show Odd 5 from ⟨2,rfl⟩).pow_le_pow.mp
  rw [← Real.rpow_mul_natCast (abs_nonneg _), show (8:ℝ)/5*(↑(5:ℕ)) = ↑(8:ℕ) by norm_num,
      Real.rpow_natCast, (show Even 8 from ⟨4,rfl⟩).pow_abs]
  exact hp

theorem factor :
    let a := (1-(2:ℝ)/5)^((8:ℝ)/5) + (31/25:ℝ)*(2/5:ℝ)^((8:ℝ)/5)
    0 ≤ a ∧ a ≤ 1 ∧ 2^16*a^35 < 1 := by
  have h₁ : (1-(2:ℝ)/5)^((8:ℝ)/5) ≤ 4417/10000 := by
    apply (show Odd 5 from ⟨2,rfl⟩).pow_le_pow.mp
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ 1-(2:ℝ)/5),
        show (8:ℝ)/5*(↑(5:ℕ)) = ↑(8:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have h₂ : (2/5:ℝ)^((8:ℝ)/5) ≤ 2309/10000 := by
    apply (show Odd 5 from ⟨2,rfl⟩).pow_le_pow.mp
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2/5:ℝ)),
        show (8:ℝ)/5*(↑(5:ℕ)) = ↑(8:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  intro a
  have h₃ : 0 ≤ a := by
    dsimp [a]
    have : 0 ≤ 1-(2:ℝ)/5 := by norm_num
    positivity
  have h₄ : a ≤ 7284/10000 := by dsimp [a]; linarith
  refine ⟨h₃, by linarith, ?_⟩
  calc
    2^16*a^35 ≤ 2^16*((7284:ℝ)/10000)^35 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃ h₄ 35) (by norm_num)
    _ < 1 := by norm_num

end
end Coin13.Roots
