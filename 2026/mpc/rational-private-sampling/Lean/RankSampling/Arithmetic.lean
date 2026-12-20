module
public import Mathlib
public section

/-! Compactification of rational polynomial solvability, with a guaranteed real zero. -/
noncomputable section
open Finset
namespace RankSampling.Cube
variable {I T : Type} [Fintype I] [Fintype T]

def den {K : Type} [Field K] (v : K) := 2 - 4 * v ^ 2

private theorem root : den (Real.sqrt 2 / 2) = 0 := by
  unfold den
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem inside : (0 : ℝ) < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  constructor
  · positivity
  · have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by norm_num)
    linarith

theorem den_ne (v : ℚ) (hv : 0 ≤ v) : den v ≠ 0 := by
  intro h
  unfold den at h
  apply irrational_sqrt_two.ne_rat (2 * v)
  have h' : (2 * v) ^ 2 = 2 := by nlinarith
  have hr : ((↑(2*v) : ℝ)) ^ 2 = 2 := by exact_mod_cast h'
  nth_rw 1 [← hr]
  rw [Real.sqrt_sq (by exact_mod_cast (show 0 ≤ 2*v by positivity))]

/-- Every rational vector can be scaled into the cube by one common denominator. -/
theorem fit (z : I → ℚ) :
    ∃ v : ℚ, 0 ≤ v ∧ v ≤ 1 ∧ ∀ i, 0 ≤ (1 + den v * z i)/2 ∧ (1 + den v * z i)/2 ≤ 1 := by
  let s := {v : ℝ | 0 < v ∧ v < 1} ∩ ⋂ i, {v : ℝ |
           0 < (1 + den v * (z i : ℝ))/2 ∧ (1 + den v * (z i : ℝ))/2 < 1}
  have ho : IsOpen s := by
    apply IsOpen.inter
    · exact isOpen_Ioo
    · apply isOpen_iInter_of_finite
      intro i
      exact isOpen_Ioo.preimage (show Continuous (fun v : ℝ => (1 + den v * (z i : ℝ))/2) by
        unfold den
        fun_prop)
  have hn : s.Nonempty := by
    refine ⟨Real.sqrt 2 / 2, inside, Set.mem_iInter.mpr ?_⟩
    intro i
    simp [root]
    norm_num
  obtain ⟨v, h, he⟩ := Rat.denseRange_cast.exists_mem_open ho hn
  change (0:ℝ) < v ∧ (v:ℝ) < 1 at h
  refine ⟨v, by exact_mod_cast h.1.le, by exact_mod_cast h.2.le, ?_⟩
  intro i
  have hi : (0:ℝ) < (1 + den (v : ℝ) * (z i : ℝ))/2 ∧
      (1 + den (v : ℝ) * (z i : ℝ))/2 < 1 := Set.mem_iInter.mp he i
  unfold den at hi ⊢
  exact_mod_cast And.intro hi.1.le hi.2.le

variable (c : T → ℤ) (a : T → I → ℕ) (d : ℕ)

def evaluate {K : Type} [Field K] (z : I → K) :=
  ∑ t, (c t : K) * ∏ i, z i ^ a t i

def homogenized {K : Type} [Field K] (u : I → K) (v : K) :=
  ∑ t, (c t : K) * (∏ i, (2 * u i - 1) ^ a t i) * den v ^ (d - ∑ i, a t i)

theorem scale (hd : ∀ t, ∑ i, a t i ≤ d) (u z : I → ℚ) (v : ℚ)
    (hu : ∀ i, 2*u i - 1 = den v * z i) :
    homogenized c a d u v = evaluate c a z * den v ^ d := by
  unfold homogenized evaluate
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [hu, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  calc
    _ = (c t : ℚ) * (∏ i, z i ^ a t i) *
           (den v ^ (∑ i, a t i) * den v ^ (d - ∑ i, a t i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hd t)]

theorem rational_iff (hd : ∀ t, ∑ i, a t i ≤ d) :
    (∃ z : I → ℚ, evaluate c a z = 0) ↔
    ∃ (u : I → ℚ) (v : ℚ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      0 ≤ v ∧ v ≤ 1 ∧ homogenized c a d u v = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨v, hv, hv', he⟩ := fit z
    refine ⟨fun i => (1 + den v * z i)/2, v, he, hv, hv', ?_⟩
    rw [scale c a d hd _ z v (by intro i; ring), hz, zero_mul]
  · rintro ⟨u,v,_,hv,_,h⟩
    let z := fun i => (2*u i - 1) / den v
    have hne := den_ne v hv
    rw [scale c a d hd u z v (by intro i; exact (mul_div_cancel₀ _ hne).symm)] at h
    exact ⟨z, (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hne)⟩

theorem real_zero (hd : 0 < d) :
    ∃ (u : I → ℝ) (v : ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      0 ≤ v ∧ v ≤ 1 ∧ homogenized c a d u v = 0 := by
  refine ⟨fun _ => 1/2, Real.sqrt 2 / 2, by intro i; norm_num, inside.1.le, inside.2.le, ?_⟩
  unfold homogenized
  apply sum_eq_zero
  intro t _
  by_cases h : (∑ i, a t i) = 0
  · simp [root, h, hd.ne']
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [prod_eq_zero hi (by norm_num [hne]), mul_zero, zero_mul]

end RankSampling.Cube
