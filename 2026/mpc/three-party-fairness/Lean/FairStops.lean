import Mathlib

/-! Local algebra for the cut and slice protocol.
All vectors have rational entries. Direction spaces are supplied as submodules. -/

namespace FairStops

variable {I : Type}

theorem joint (T W : Submodule ℚ (I → ℚ)) (u h v D : I → ℚ) (a b q : ℚ)
    (ht : T ≤ W) (hu : h - u ∈ T) (hd : D - (1 - h) * u ∈ T)
    (hv : v * u = u) (ha : v - h ∈ W ∨ q = b) :
    (a - b) • D + (a • u + b • (1 - u)) * h - a • u ∈ T ∧
    (a • u + b • (1 - u) - q • (1 : I → ℚ)) * (v - h)
      - (a - b) • D ∈ W := by
  constructor
  · have e := T.add_mem (T.smul_mem (a - b) hd) (T.smul_mem b hu)
    convert e using 1
    ext i
    simp only [Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · have hq : (b - q) • (v - h) ∈ W := by
      rcases ha with hm | rfl
      · exact W.smul_mem _ hm
      · simp
    have e := W.sub_mem hq
      (W.smul_mem (a-b) (ht hd))
    convert e using 1
    ext i
    have z := congrFun hv i
    simp only [Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul] at z ⊢
    linear_combination (a-b) * z

theorem individual (T W : Submodule ℚ (I → ℚ)) (u h h' v r : I → ℚ) (b q t : ℚ)
    (ht : T ≤ W) (hu : h - u ∈ T) (hd : h - h' ∈ T) (hr : r ∈ T)
    (ha : v - h ∈ W ∨ q = b) :
    (t*q) • (h - h') + r ∈ T ∧
      t • (b • (v - u) - q • (v - h')) - r ∈ W := by
  refine ⟨T.add_mem (T.smul_mem _ hd) hr, ?_⟩
  have hq : (b - q) • (v - h) ∈ W := by
    rcases ha with hm | rfl
    · exact W.smul_mem _ hm
    · simp
  have e := W.sub_mem (W.smul_mem t (W.sub_mem
    (W.add_mem (W.smul_mem b (ht hu)) hq) (W.smul_mem q (ht hd)))) (ht hr)
  convert e using 1
  module

theorem recovery (W : Submodule ℚ (I → ℚ)) (d h S incoming : I → ℚ) (σ : ℚ)
    (hh : d - h ∈ W) (hS : S - (1-d) * h ∈ W) (hi : incoming ∈ W) :
    σ • (h * (d - 1)) + σ • S + incoming ∈ W ∧
    σ • ((1 - h) * d) - σ • S + incoming ∈ W := by
  constructor
  · convert W.add_mem (W.smul_mem σ hS) hi using 1
    ext i
    simp only [Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · convert W.add_mem (W.smul_mem σ (W.sub_mem hh hS)) hi using 1
    ext i
    simp only [Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem proper_subset (J h p b q η : ℚ) (hm : η ≠ 1) :
    η * ((J - h * p - (q - h) * b) - (J - h * p)) + (1-η)*b*h =
      (1-η)*b*(h + η/(1-η)*(h-q)) := by
  have hne : 1-η ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  field_simp
  ring

theorem remove (A B E : Set I) (he : E.Nonempty)
    (h : A ∪ B = Set.univ → Disjoint A B) (ha : E ⊆ A) (hb : E ⊆ B) :
    ¬ (Eᶜ ⊆ (A \ E) ∪ (B \ E)) := by
  intro hcover
  have ht : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ E
    · exact Or.inl (ha hx)
    rcases hcover hx with z | z
    · exact Or.inl z.1
    · exact Or.inr z.1
  obtain ⟨x, hx⟩ := he
  exact Set.disjoint_left.mp (h ht) (ha hx) (hb hx)

#print axioms joint
#print axioms individual
#print axioms recovery
#print axioms proper_subset
#print axioms remove


/-- If the tested normal component of a matrix vanishes on the opposite normals,
    so does its columnwise orthogonal projection. -/
theorem transpose_projection {J : Type} [Fintype I] [Fintype J]
    (A D : Matrix I J ℚ) (N : Submodule ℚ (I → ℚ)) (M : Submodule ℚ (J → ℚ))
    (image : ∀ q, D.mulVec q ∈ N)
    (agree : ∀ p ∈ N, ∀ q, dotProduct p (D.mulVec q) = dotProduct p (A.mulVec q))
    (tested : ∀ p ∈ N, ∀ q ∈ M, dotProduct p (A.mulVec q) = 0) :
    ∀ q ∈ M, D.mulVec q = 0 := by
  intro q hq
  apply dotProduct_self_eq_zero.mp
  exact (agree _ (image q) q).trans (tested _ (image q) q hq)

/-- Exact mass of a terminal one in the joint B case.  The two exposures
    are indicators a,b, the true probability is u. -/
theorem terminal_one (a b u h D m t : ℚ) (hm : m ≠ 0) :
    m * h + t * (a*u + b*(1-u)) * h + t * (a-b)*D =
    t*a*u + m * (h + t/m * ((a-b)*D + (a*u+b*(1-u))*h - a*u)) := by
  field_simp
  ring

/-- The face criterion is symmetric when the affine tests hold. -/
theorem cut_test {J : Type} (s a : I → ℚ) (t b : J → ℚ)
    (z : I → J → ℚ)
    (hr : ∀ i j, z i j = s i * b j)
    (hc : ∀ i j, z i j = a i * t j) :
    ((∀ i, s i = a i) ∨ (∀ j, b j = 0)) ↔
      ((∀ j, t j = b j) ∨ (∀ i, a i = 0)) := by
  have h : ∀ i j, (s i - a i) * b j = a i * (t j - b j) := by
    intro i j
    rw [sub_mul, mul_sub, ← hr, ← hc]
  constructor
  · intro hx
    by_cases ha : ∀ i, a i = 0
    · exact Or.inr ha
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    left
    intro j
    have e : a i * (t j - b j) = 0 := by
      rw [← h]
      rcases hx with x | x
      · rw [x, sub_self, zero_mul]
      · rw [x, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hi)
  · intro hx
    by_cases hb : ∀ j, b j = 0
    · exact Or.inr hb
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    left
    intro i
    have e : (s i - a i) * b j = 0 := by
      rw [h]
      rcases hx with x | x
      · rw [x, sub_self, mul_zero]
      · rw [x, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hj)

#print axioms transpose_projection
#print axioms terminal_one
#print axioms cut_test


end FairStops
