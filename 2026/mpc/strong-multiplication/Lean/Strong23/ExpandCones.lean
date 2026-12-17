module
public import Strong23.ExpandFourier

/-! A pointwise Fourier comparison for the two cones of nonzero frequencies.
For each shear and its inverse the small frequencies have disjoint images in
the opposite cone. The translation cost controls the remaining frequencies. -/
@[expose] public section
noncomputable section
namespace Strong23
namespace Expand
open Fintype ZMod
variable {L : ℕ} [NeZero L]

theorem sector (a b : ZMod L) (ha : a ≠ 0) (hb : |b.valMinAbs| ≤ |a.valMinAbs|)
    (hs : 10 * |a.valMinAbs| ≤ (L : ℤ)) :
    |a.valMinAbs| < |(b + 3*a).valMinAbs| ∧
    |a.valMinAbs| < |(b - 3*a).valMinAbs| ∧
    (0 < a.valMinAbs ↔ 0 < (b + 3*a).valMinAbs) ∧
    ¬(0 < a.valMinAbs ↔ 0 < (b - 3*a).valMinAbs) := by
  have hn := mt a.valMinAbs_eq_zero.mp ha
  rw [abs_eq_max_neg, abs_eq_max_neg] at hb
  rw [abs_eq_max_neg] at hs
  have hp : (b + 3*a).valMinAbs = b.valMinAbs + 3*a.valMinAbs := by
    apply (valMinAbs_spec _ _).2
    exact ⟨by simp, by omega, by omega⟩
  have hm : (b - 3*a).valMinAbs = b.valMinAbs - 3*a.valMinAbs := by
    apply (valMinAbs_spec _ _).2
    exact ⟨by simp, by omega, by omega⟩
  rw [hp, hm]
  simp only [abs_eq_max_neg]
  omega

theorem distanceCost (x y : ℂ) : 3*‖x‖^2 ≤ 4*‖y‖^2 + 12*‖y - x‖^2 := by
  have h := norm_le_norm_sub_add x y
  rw [norm_sub_rev] at h
  have h₂ := pow_le_pow_left₀ (norm_nonneg x) h 2
  linarith [sq_nonneg (‖y‖ - 3 * ‖y - x‖)]

theorem phaseCost (x : ℂ) (a : ZMod L) (ha : (L : ℤ) < 10 * |a.valMinAbs|) :
    3*‖x‖^2 ≤ 21*‖stdAddChar a * x - x‖^2 := by
  rw [← sub_one_mul, norm_mul, mul_pow]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) (phase_lower a ha) 2
  have h' : 3 ≤ 21 * ‖stdAddChar a - 1‖^2 := by linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

def part (F : Vec L → ℂ) (s : Finset (Vec L)) := ∑ k ∈ s, ‖F k‖^2

theorem coneOne (F : Vec L → ℂ) (s d : Finset (Vec L)) (p : Equiv.Perm (Vec L))
    (c : Vec L → ZMod L)
    (h : ∀ k ∈ s, 10 * |(c k).valMinAbs| ≤ (L : ℤ) → p k ∈ d) :
    3 * part F s ≤ 4 * part F d + 12 * change F p + 21 * phaseChange F c := by
  have e (u : Finset (Vec L)) : part F u = ∑ k, if k ∈ u then ‖F k‖^2 else 0 := by
    simp [part]
  rw [e s, e d, ← Equiv.sum_comp p (fun k => if k ∈ d then ‖F k‖^2 else 0)]
  simp only [change, phaseChange, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h₁ : 0 ≤ 4 * (if p k ∈ d then ‖F (p k)‖^2 else 0) := by
    split <;> positivity
  have h₂ : 0 ≤ 12*‖F (p k) - F k‖^2 := by positivity
  have h₃ : 0 ≤ 21*‖stdAddChar (c k) * F k - F k‖^2 := by positivity
  by_cases hk : k ∈ s
  · rw [ite_eq_left hk]
    rcases le_or_gt (10 * |(c k).valMinAbs|) (L : ℤ) with hc | hc
    · rw [ite_eq_left (h k hk hc)]
      exact (distanceCost _ _).trans (le_add_of_nonneg_right h₃)
    · exact (phaseCost _ _ hc).trans (le_add_of_nonneg_left (add_nonneg h₁ h₂))
  · rw [ite_eq_right hk, mul_zero]
    exact add_nonneg (add_nonneg h₁ h₂) h₃

theorem conePair (F : Vec L → ℂ) (s d : Finset (Vec L)) (p : Equiv.Perm (Vec L))
    (c : Vec L → ZMod L) (side : Vec L → Prop) [DecidablePred side]
    (h : ∀ k ∈ s, 10 * |(c k).valMinAbs| ≤ (L : ℤ) →
      p k ∈ d ∧ p.symm k ∈ d ∧ side (p k) ∧ ¬side (p.symm k)) :
    6 * part F s ≤ 4 * part F d + 24 * change F p + 42 * phaseChange F c := by
  have e : part F (d.filter side) + part F (d.filter fun k => ¬side k) = part F d :=
    Finset.sum_filter_add_sum_filter_not d side (fun k => ‖F k‖^2)
  have hp := coneOne F s (d.filter side) p c (fun k hk hs =>
    Finset.mem_filter.mpr ⟨(h k hk hs).1, (h k hk hs).2.2.1⟩)
  have hm := coneOne F s (d.filter fun k => ¬side k) p.symm c (fun k hk hs =>
    Finset.mem_filter.mpr ⟨(h k hk hs).2.1, (h k hk hs).2.2.2⟩)
  rw [change_inv] at hm
  linarith

theorem spectral (F : Vec L → ℂ) :
    (∑ k, ‖F k‖^2) - ‖F 0‖^2 ≤
      12 * (change F shearX + change F shearY) +
      21 * (phaseChange F Prod.fst + phaseChange F Prod.snd) := by
  let nz := (Finset.univ : Finset (Vec L)).erase 0
  let horizontal := fun k : Vec L => |k.2.valMinAbs| ≤ |k.1.valMinAbs|
  let A := nz.filter horizontal
  let B := nz.filter fun k => ¬horizontal k
  let same := fun k : Vec L => (0 < k.1.valMinAbs ↔ 0 < k.2.valMinAbs)
  have split : part F A + part F B = part F nz :=
    Finset.sum_filter_add_sum_filter_not nz horizontal (fun k => ‖F k‖^2)
  have erase : part F nz + ‖F 0‖^2 = ∑ k, ‖F k‖^2 :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have a : 6 * part F A ≤
      4 * part F B + 24 * change F shearY + 42 * phaseChange F Prod.fst := by
    apply conePair F A B shearY Prod.fst same
    rintro ⟨x,y⟩ hk hs
    obtain ⟨hn, hy⟩ := Finset.mem_filter.mp hk
    have hx : x ≠ 0 := by
      intro h
      have ey : y = 0 := by simpa [horizontal, h] using hy
      exact (Finset.mem_erase.mp hn).1 (Prod.ext h ey)
    obtain ⟨hp, hm, sp, sm⟩ := sector x y hx hy hs
    refine ⟨?_, ?_, sp, sm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hx (congrArg Prod.fst e), Finset.mem_univ _⟩, not_le.mpr hp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hx (congrArg Prod.fst e), Finset.mem_univ _⟩, not_le.mpr hm⟩
  have b : 6 * part F B ≤
      4 * part F A + 24 * change F shearX + 42 * phaseChange F Prod.snd := by
    apply conePair F B A shearX Prod.snd same
    rintro ⟨x,y⟩ hk hs
    have hx : |x.valMinAbs| < |y.valMinAbs| := not_le.mp (Finset.mem_filter.mp hk).2
    have hy : y ≠ 0 := by
      intro h
      rw [h, valMinAbs_zero, abs_zero] at hx
      exact not_lt.mpr (abs_nonneg _) hx
    obtain ⟨hp, hm, sp, sm⟩ := sector y x hy hx.le hs
    refine ⟨?_, ?_, sp.symm, fun e => sm e.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hy (congrArg Prod.snd e), Finset.mem_univ _⟩, hp.le⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hy (congrArg Prod.snd e), Finset.mem_univ _⟩, hm.le⟩
  linarith

def baseBoundary (s : Finset (Vec L)) : ℕ :=
  flux s shiftX + flux s shiftY + flux s shearX + flux s shearY

/-- A quantitative edge-boundary inequality valid at all densities, without
normalizing the Fourier transform or the indicator of the set. -/
theorem basePoincare (s : Finset (Vec L)) :
    s.card * (L^2 - s.card) ≤ 21 * L^2 * baseBoundary s := by
  have hs : s.card ≤ L^2 := (Finset.card_le_univ s).trans (vecCard L).le
  have h := spectral (fourier (mark s))
  rw [mass, mass_zero, costShearX, costShearY, costShiftX, costShiftY] at h
  suffices (s.card : ℝ) * ((L : ℝ)^2 - s.card) ≤
      21 * (L : ℝ)^2 * (baseBoundary s : ℝ) by
    exact_mod_cast (show (s.card : ℝ) * ((L^2 - s.card : ℕ) : ℝ) ≤
        21 * (L : ℝ)^2 * (baseBoundary s : ℝ) by
      rw [Nat.cast_sub hs, Nat.cast_pow]
      exact this)
  simp only [baseBoundary, Nat.cast_add]
  linarith [show 0 ≤ (L : ℝ)^2 * flux s shearX by positivity,
    show 0 ≤ (L : ℝ)^2 * flux s shearY by positivity]

theorem baseConnected (s : Finset (Vec L)) (h : baseBoundary s = 0) :
    s.card = 0 ∨ s.card = L^2 := by
  have b := basePoincare s
  have hs : s.card ≤ L^2 := (Finset.card_le_univ s).trans (vecCard L).le
  rw [h, mul_zero, Nat.le_zero, mul_eq_zero] at b
  omega

theorem baseBalanced (s : Finset (Vec L)) (h : 1000000 * baseBoundary s < L^2) :
    8 * s.card < L^2 ∨ 7 * L^2 < 8 * s.card := by
  by_contra! hn
  have h' : L^2 ≤ 8 * (L^2 - s.card) := by omega
  have e : L^2 * L^2 ≤ L^2 * (1344 * baseBoundary s) := by
    calc
      _ ≤ (8 * s.card) * (8 * (L^2 - s.card)) := Nat.mul_le_mul hn.1 h'
      _ = 64 * (s.card * (L^2 - s.card)) := by ring
      _ ≤ 64 * (21 * L^2 * baseBoundary s) := Nat.mul_le_mul_left _ (basePoincare s)
      _ = _ := by ring
  exact not_lt.mpr e (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

end Expand
end Strong23
