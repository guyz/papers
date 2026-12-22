import Mathlib

/-!
# Mixing honest dealer masks

The residual freedom in each dealer's polynomial can be any vector space.
The fixed offsets account for all dealers outside a chosen square submatrix.
For reconstruction the observation map records the constant coefficient and
the evaluations at exposed points. Its kernel is the space of hidden changes.
-/

noncomputable section
namespace VariablePacking.Masks

open Matrix
variable {F E T : Type*} [Field F] [AddCommGroup E] [Module F E]
  [AddCommGroup T] [Module F T] {g : ℕ}

private def applyMatrix (A : Matrix (Fin g) (Fin g) F) (x : Fin g → E) :
    Fin g → E := fun i => ∑ j, A i j • x j

private lemma applyMatrix_mul (A B : Matrix (Fin g) (Fin g) F) (x : Fin g → E) :
    applyMatrix (A * B) x = applyMatrix A (applyMatrix B x) := by
  funext i
  simp only [applyMatrix, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

private lemma applyMatrix_one (x : Fin g → E) :
    applyMatrix (1 : Matrix (Fin g) (Fin g) F) x = x := by
  funext i
  simp [applyMatrix, Matrix.one_apply, ite_smul]

/-- Consecutive powers down the rows mix all residual vectors bijectively. -/
theorem vandermonde_bijective (a : Fin g → F) (ha : Function.Injective a) :
    Function.Bijective (fun (x : Fin g → E) (i : Fin g) =>
      ∑ j, a j ^ i.val • x j) := by
  let A := (Matrix.vandermonde a)ᵀ
  have h : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    change (Matrix.vandermonde a)ᵀ.det ≠ 0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ha
  change Function.Bijective (applyMatrix A : (Fin g → E) → (Fin g → E))
  have left : Function.LeftInverse (applyMatrix A⁻¹) (applyMatrix A :
      (Fin g → E) → (Fin g → E)) := by
    intro x
    rw [← applyMatrix_mul, A.nonsing_inv_mul h, applyMatrix_one]
  have right : Function.RightInverse (applyMatrix A⁻¹) (applyMatrix A :
      (Fin g → E) → (Fin g → E)) := by
    intro x
    rw [← applyMatrix_mul, A.mul_nonsing_inv h, applyMatrix_one]
  exact ⟨left.injective, right.surjective⟩

/-- Holding any extra contributions fixed merely translates the output. -/
theorem affine_bijective (a : Fin g → F) (ha : Function.Injective a) (b : Fin g → E) :
    Function.Bijective (fun (x : Fin g → E) (i : Fin g) =>
      b i + ∑ j, a j ^ i.val • x j) :=
  (Equiv.addLeft b).bijective.comp (vandermonde_bijective (E := E) a ha)

/-- Two centers with identical observations yield the same reconstruction
after a permutation of the residual masks. -/
theorem private_translation (L : E →ₗ[F] T) {p q : E} (h : L p = L q) :
    ∃ e : Equiv.Perm (LinearMap.ker L), ∀ z : LinearMap.ker L,
      p + (z : E) = q + (e z : E) := by
  let d : LinearMap.ker L := ⟨p - q, by simp [LinearMap.mem_ker, map_sub, h]⟩
  refine ⟨Equiv.addLeft d, fun z => ?_⟩
  change p + (z : E) = q + (p - q + (z : E))
  abel

/-- Every admissible family of openings has exactly one tuple of honest
residuals for arbitrary fixed centers in the ambient space. -/
theorem mixed_preimage (L : E →ₗ[F] T) (a : Fin g → F) (ha : Function.Injective a)
    (b y : Fin g → E) (hy : ∀ i, L (y i) = L (b i)) :
    ∃! x : Fin g → LinearMap.ker L, ∀ i,
      b i + ((∑ j, a j ^ i.val • x j : LinearMap.ker L) : E) = y i := by
  let d : Fin g → LinearMap.ker L := fun i =>
    ⟨y i - b i, by simp [LinearMap.mem_ker, map_sub, hy]⟩
  obtain ⟨x, hx, huniq⟩ :=
    (vandermonde_bijective (E := LinearMap.ker L) a ha).existsUnique d
  refine ⟨x, ?_, ?_⟩
  · intro i
    have h := congrFun hx i
    change (∑ j, a j ^ i.val • x j : LinearMap.ker L) = d i at h
    rw [h]
    change b i + (y i - b i) = y i
    abel
  · intro z hz
    apply huniq
    funext i
    apply Subtype.ext
    change ((∑ j, a j ^ i.val • z j : LinearMap.ker L) : E) = y i - b i
    rw [eq_sub_iff_add_eq, add_comm]
    exact hz i

/-- With a finite mask space, every test has identical sums at both
centers. In particular, indicator tests give identical event counts. -/
theorem private_test_sum (L : E →ₗ[F] T) [Fintype (LinearMap.ker L)]
    {p q : E} (h : L p = L q) (test : E → ℕ) :
    (∑ z : LinearMap.ker L, test (p + (z : E))) =
      ∑ z : LinearMap.ker L, test (q + (z : E)) := by
  obtain ⟨e, he⟩ := private_translation L h
  simp_rw [he]
  exact Equiv.sum_comp e (fun z => test (q + (z : E)))


/-- Joint reconstruction with fixed observed values has the same event
counts for all admissible center families. The test may inspect every
opening at once. -/
theorem mixed_test_sum (L : E →ₗ[F] T) [Fintype (LinearMap.ker L)]
    (a : Fin g → F) (ha : Function.Injective a)
    {p q : Fin g → E} (h : ∀ i, L (p i) = L (q i)) (test : (Fin g → E) → ℕ) :
    (∑ x : Fin g → LinearMap.ker L, test (fun i => p i +
      ((∑ j, a j ^ i.val • x j : LinearMap.ker L) : E))) =
    ∑ x : Fin g → LinearMap.ker L, test (fun i => q i +
      ((∑ j, a j ^ i.val • x j : LinearMap.ker L) : E)) := by
  obtain ⟨d, hd, _⟩ := mixed_preimage L a ha q p h
  let e := Equiv.addLeft d
  have he (x : Fin g → LinearMap.ker L) :
      (fun i : Fin g => p i + ((∑ j, a j ^ i.val • x j : LinearMap.ker L) : E)) =
      (fun i : Fin g => q i + ((∑ j, a j ^ i.val • e x j : LinearMap.ker L) : E)) := by
    funext i
    change p i + _ = q i + ((∑ j, a j ^ i.val • (d j + x j) : LinearMap.ker L) : E)
    rw [← hd i]
    simp only [smul_add, Finset.sum_add_distrib, Submodule.coe_add, add_assoc]
  simp_rw [he]
  exact Equiv.sum_comp e (fun x => test (fun i => q i +
    ((∑ j, a j ^ i.val • x j : LinearMap.ker L) : E)))

end VariablePacking.Masks
end

#print axioms VariablePacking.Masks.vandermonde_bijective
#print axioms VariablePacking.Masks.affine_bijective
#print axioms VariablePacking.Masks.private_translation
#print axioms VariablePacking.Masks.mixed_preimage
#print axioms VariablePacking.Masks.private_test_sum
#print axioms VariablePacking.Masks.mixed_test_sum
