import Mathlib

namespace Approximate

theorem stopping (v m δ η : ℝ) (lo : 0 ≤ η) (hi : η ≤ 1)
    (bound : |v| ≤ δ + 8*m*η + η^2) :
    |v| ≤ δ + (8*m+1)*η := by nlinarith

/-- Entry in a singular basis. The factor for the larger singular value
is bounded even when the value is arbitrarily close to zero. -/
theorem clip (a c d P η : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ P) (he : 0 ≤ η) (h : |a| ≤ P*(c+d)+η) :
    ∃ t : ℝ, |t| ≤ 2*P ∧ |a - max c d*t| ≤ η := by
  obtain ⟨w, hw, hr⟩ : ∃ w : ℝ, |w| ≤ P*(c+d) ∧ |a-w| ≤ η := by
    have hn : 0 ≤ P*(c+d) := by positivity
    rw [abs_le] at h
    by_cases h₁ : P*(c+d) < a
    · exact ⟨P*(c+d), le_of_eq (abs_of_nonneg hn), abs_le.mpr ⟨by linarith, by linarith⟩⟩
    by_cases h₂ : a < -(P*(c+d))
    · exact ⟨-(P*(c+d)), by rw [abs_neg, abs_of_nonneg hn],
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨a, abs_le.mpr ⟨by linarith, by linarith⟩, by simpa⟩
  have H : |w| ≤ 2*P*max c d := by
    have hcd : c+d ≤ 2*max c d := by linarith [le_max_left c d, le_max_right c d]
    linarith [mul_le_mul_of_nonneg_left hcd hp]
  rcases (le_max_of_le_left hc : 0 ≤ max c d).eq_or_lt with hz | hz
  · have hw0 : w = 0 := abs_nonpos_iff.mp (by simpa [← hz] using H)
    exact ⟨0, by simpa using hp, by simpa [hw0] using hr⟩
  refine ⟨w / max c d, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact H
  · rwa [mul_div_cancel₀ _ hz.ne']

/-- Multiply the signed stopping difference by 1+r to clear denominators. -/
theorem release (n c d p q g k z r : ℝ)
    (centered : n-c*q-p*d+p*q=g+k+z) :
    r*n + (p*q-r*(k+p*(d-q))) - r*c*q - (p*q+r*g) = r*z := by
  linear_combination r * centered

theorem refuse (a z s : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) (hs : 0 ≤ s) :
    |a*(s*z)| ≤ s*|z| := by
  rw [abs_mul, abs_mul, abs_of_nonneg lo, abs_of_nonneg hs]
  exact mul_le_of_le_one_left (by positivity) hi

theorem survival (s : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1-s)^t*s = 1-(1-s)^T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

end Approximate

#print axioms Approximate.stopping
#print axioms Approximate.clip
#print axioms Approximate.release
#print axioms Approximate.refuse
#print axioms Approximate.survival
