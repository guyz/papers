import RankSampling.Design

/-! Construct the posterior tree from a finite mixture of product laws. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L]
    [Fintype I] [Fintype J] {e : J ↪ L}

def outer (u : I → K) (v : J → K) (i : I) (j : J) : K := u i * v j

def pairTree (e : J ↪ L) (u : I → K) (v : J → K) (s : Bool) :
    Law K (Label I J L) := mix (1/2) (cells (outer u v) s) (dummies e v s)

def component (e : J ↪ L) (u : I → K) (v : J → K) :
    Law K (Label I J L) := mix (1/2) (pairTree e u v true) (pairTree e u v false)

variable {u : I → K} {v : J → K} {P : I → J → K} {s : Bool}

omit [DecidableEq J] [DecidableEq I] in
theorem signed_tag (hn : ∀ i j, 0 ≤ P i j) (h1 : ∑ i, ∑ j, P i j = 1)
    (e : J ↪ L) (s b : Bool) : signed e P s (mark b) = 0 := by
  have hw := (wide_probability e (marginal_probability hn h1)).2
  by_cases he : s = b <;>
    simp [signed, mix, cells, dummies, cell, aux, average, point, mark, he, h1, hw]
  ring

omit [DecidableEq J] [DecidableEq I] in
theorem balanced_target_aux (hn : ∀ i j, 0 ≤ P i j) (h1 : ∑ i, ∑ j, P i j = 1)
    (e : J ↪ L) (s : Bool) : target e P (mark s) = 0 := by
  simp only [target, mix, signed_tag hn h1]
  ring

omit [DecidableEq J] in
theorem target_row (e : J ↪ L) (P : I → J → K) (i : I) :
    target e P (left (.inl i)) = (∑ j, P i j)/2 := by
  have hc (s : Bool) : cells P s (row i : Label I J L → K) = ∑ j, P i j := by
    unfold cells
    rw [sum_comm]
    simp [cell, row]
  simp [target, signed, mix, left, hc, dummies, average, point, aux, row]
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem target_right (e : J ↪ L) (P : I → J → K) (j : Option L) :
    target e P (right e j) = 0 := by
  cases j <;>
    simp only [target, signed, mix, cells, dummies, average, point, cell, aux, right, bit, col,
      Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul, mul_neg, sum_neg_distrib] <;> ring

omit [DecidableEq J] [IsStrictOrderedRing K] [DecidableEq L] [Fintype L] [Fintype I] in
theorem row_fixed (v : J → K) (hv : Probability v) (i : I) (s : Bool)
    (x : I ⊕ Bool) :
    average v (fun j => point (cell s i j : Label I J L)) (left x) =
       (Sum.elim (fun a => if i = a then 1 else (0 : K))
         (fun b => if s = b then 1 else 0)) x := by
  cases x <;> simp [average, point, cell, left, row, mark, hv.2]

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing K] [LinearOrder K] [Fintype I] in
theorem col_fixed (v : J → K) (e : J ↪ L) (s : Bool) (y : Option L) (i : I) :
    average v (fun j => point (cell s i j : Label I J L)) (right e y) =
    ∑ j, v j * (match y with
      | none => bit s
      | some l => bit s * (if e j = l then 1 else 0)) := by
  cases y <;> rfl

omit [DecidableEq I] [DecidableEq J] in
theorem cells_dummy (hu : Probability u) (hv : Probability v) (e : J ↪ L) (s : Bool)
    (y : Option L) :
    cells (outer u v) s (right e y) = dummies e v s (right e y : Label I J L → K) := by
  have hwide := (wide_probability e hv).2
  cases y with
  | none =>
    simp only [cells, outer, right, cell, dummies, average, point, aux, ← sum_mul, ← mul_sum,
        hwide, hu.2, hv.2, mul_one, one_mul]
  | some l =>
    have hc : cells (outer u v) s (right e (some l) : Label I J L → K) =
        bit s * extend e v l := by
      simp only [cells, outer, cell, right, col, extend, Sum.elim_inl]
      simp_rw [mul_assoc, mul_left_comm (v _) (bit s)]
      simp only [← mul_sum]
      change ∑ x, u x * (bit s * extend e v l) = _
      rw [← sum_mul, hu.2, one_mul]; rfl
    rw [hc]
    have haux :
        (∑ a, wide e v a * (((Fintype.card L : K) + 1) * (if a = l then 1 else 0) - 1)) =
        extend e v l := by
      simp only [mul_sub, sum_sub_distrib, mul_one, hwide, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte]
      rw [wide, div_mul_cancel₀ _ (by positivity)]
      ring
    simp only [dummies, average, point, aux, right, col, Sum.elim_inr]
    simp_rw [mul_left_comm (wide e v _) (bit s)]
    rw [← mul_sum, haux]

omit [DecidableEq J] in
theorem pair_same (e : J ↪ L) (u : I → K) (v : J → K) (x : I ⊕ Bool)
    (h : ∑ j, v j = 1) (hu : ∑ i, u i = 1) (hw : ∑ l, wide e v l = 1) :
    pairTree e u v true (left x) = pairTree e u v false (left x) := by
  cases x with
  | inl i => rfl
  | inr b =>
    cases b <;>
      simp [pairTree, mix, cells, outer, cell, dummies, average, point, aux, left, mark,
        ← mul_sum, h, hu, hw] <;> ring

omit [DecidableEq J] [DecidableEq I] in
theorem component_right (e : J ↪ L) (u : I → K) (v : J → K) (j : Option L) :
    component e u v (right e j) = 0 := by
  cases j <;>
    simp only [component, pairTree, mix, cells, dummies, average, point, cell, aux, right, bit, col,
      Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul, mul_neg, sum_neg_distrib] <;>
    ring


/-- The probability of a terminal label at the reference inputs. -/
def weight (e : J ↪ L) (P : I → J → K) (z : Label I J L) : K :=
  Sum.elim (fun ij : I × J => P ij.1 ij.2 / 4)
    (fun l => wide e (marginal P) l / 4) z.2

omit [DecidableEq I] [DecidableEq J] in
theorem weight_nonneg (e : J ↪ L) (P : I → J → K) (hn : ∀ i j, 0 ≤ P i j)
    (h1 : ∑ i, ∑ j, P i j = 1) (z : Label I J L) : 0 ≤ weight e P z := by
  rcases z with ⟨b,⟨i,j⟩|l⟩
  · exact div_nonneg (hn i j) (by norm_num)
  · exact div_nonneg ((wide_probability e (marginal_probability hn h1)).1 l) (by norm_num)

omit [DecidableEq I] [DecidableEq J] in
theorem target_weights (e : J ↪ L) (P : I → J → K) (f : Label I J L → K) :
    target e P f = ∑ z, weight e P z * f z := by
  have h (b : Bool) :
      ∑ y : (I × J) ⊕ L, weight e P (b,y) * f (b,y) = signed e P b f / 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [weight, Sum.elim_inl, Sum.elim_inr, signed, mix, cells, dummies, average,
      point, cell, aux, div_mul_eq_mul_div, ← sum_div]
    ring
  unfold Label at *
  rw [Fintype.sum_prod_type, Fintype.sum_bool, h, h, target, mix]
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem weight_sum (e : J ↪ L) (P : I → J → K) (hn : ∀ i j, 0 ≤ P i j)
    (h1 : ∑ i, ∑ j, P i j = 1) : ∑ z, weight e P z = 1 := by
  have h := target_weights e P (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have hw := (wide_probability e (marginal_probability hn h1)).2
  simp [target, signed, mix, cells, dummies, average, point, h1, hw]

end RankSampling
