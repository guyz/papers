module
public import Strong23.Gradient

/-! Both signed shifts in the coefficient identity. The rank argument
uses the positive shift only. -/
@[expose] public section
noncomputable section
namespace Strong23.Graph
open Fintype
variable {V J H K : Type} [Field J] [Fintype J] [DecidableEq J] [Field K]
    [Fintype V] [DecidableEq V] [Fintype H] {g : Graph H V} {t : ℕ}

theorem Cuts.covarianceAll (cg : g.Cuts t) (hj : card J ≤ 3)
    (c : Phase J K) (root v : V) (a : Labels H J) (j : J)
    (ha : weight a < t) (hb : weight (a + j • g.incidence J v) < t) :
    g.coeff c t root (a + j • g.incidence J v) =
      c.χ (j * unitAt J v root) * g.coeff c t root a := by
  by_cases h : j = 0
  · simp [h,c.identity]
  rcases c.signs j h with e | e
  · subst j
    simp only [one_smul,one_mul] at hb ⊢
    exact cg.covariance hj c root v a ha hb
  · subst j
    simp only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] at hb ⊢
    have h' := cg.covariance hj c root v (a - g.incidence J v) hb (by simpa using ha)
    rw [sub_add_cancel] at h'
    conv_rhs => rw [h', ← mul_assoc, ← c.add, neg_add_cancel, c.identity, one_mul]

end Strong23.Graph
