module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace PrivateWindows
open Finset
/-- A least-ranked H-word in an r-word can be placed at an endpoint of an m-word. -/
theorem boundary {r m H : ℕ} (small : H ≤ m) (room : 2*m ≤ r)
    (rank : ℕ → ℕ) :
    ∃ i, i+m ≤ r ∧ ∃ j, (j=i ∨ j=i+m-H) ∧
      ∀ l, i ≤ l → l+H ≤ i+m → rank j ≤ rank l := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (range (r-H+1)) rank
    ⟨0,mem_range.mpr (by omega)⟩
  have hj' := mem_range.mp hj
  by_cases h : j+m ≤ r
  · refine ⟨j,h,j,Or.inl rfl,?_⟩
    intro l _ hl
    exact hmin _ (mem_range.mpr (by omega))
  · refine ⟨j+H-m,by omega,j,Or.inr (by omega),?_⟩
    intro l _ hl
    exact hmin _ (mem_range.mpr (by omega))

/-- Consecutive zero runs whose starts have gaps at most k-H+1 cover all middle starts. -/
theorem covered (z : ℕ → ℕ) (n k H t : ℕ)
    (gap : ∀ i, i < n → z (i+1)+H ≤ z i + k+1)
    (first : z 0 + H ≤ t+k) (last : t ≤ z n) :
    ∃ i, i ≤ n ∧ t ≤ z i ∧ z i+H ≤ t+k := by
  induction n with
  | zero => exact ⟨0,le_rfl,last,first⟩
  | succ n ih =>
    by_cases h : t ≤ z n
    · obtain ⟨i,hi,ht,hk⟩ := ih (fun i a => gap i (by omega)) h
      exact ⟨i,by omega,ht,hk⟩
    · have := gap n (by omega)
      exact ⟨n+1,le_rfl,last,by omega⟩

/-- The two copied regions, the two padded boundaries and the interior exhaust every
competing start. Values of x are in cyclic order, with the wrap made explicit. -/
theorem unique {Q : Type*} {d k H A B n : ℕ}
    (x : ℕ → Q) (mark : ℕ → Prop) (z : ℕ → ℕ)
    (per : ∀ i, x (d+i) = x i)
    (front : ∀ t, 1 ≤ t → t ≤ A → x (t+k-1) = x t)
    (back : ∀ t, 1 ≤ t → t ≤ B → x (d-t) = x (k-1-t))
    (bounds : B < k ∧ B ≤ d)
    (endpoints : ∀ i, mark i → x i ≠ x (i+k-1))
    (paddedFront : ∀ h, 0 < h → h < H → ¬ mark (A+h))
    (paddedBack : ∀ h, 0 < h → h < H → ¬ mark (d-B-h))
    (left : z 0 = k+A) (right : z n + H + B = d)
    (gap : ∀ i, i < n → z (i+1)+H ≤ z i + k+1)
    (avoid : ∀ t, mark t → ∀ i, i ≤ n → t ≤ z i → z i+H ≤ t+k → False)
    (t : ℕ) (lt : t < d) (ht : mark t) : t = 0 := by
  by_contra ne
  by_cases f : t ≤ A
  · exact endpoints t ht (front t (by omega) f).symm
  by_cases b : d-t ≤ B
  · have hx := back (d-t) (by omega) b
    rw [show d-(d-t)=t by omega] at hx
    apply endpoints t ht
    rw [show t+k-1=d+(k-1-(d-t)) by omega, per]
    exact hx
  by_cases ef : t < A+H
  · exact paddedFront (t-A) (by omega) (by omega) (by rwa [show A+(t-A)=t by omega])
  by_cases eb : d < t+B+H
  · exact paddedBack (d-B-t) (by omega) (by omega) (by rwa [show d-B-(d-B-t)=t by omega])
  obtain ⟨i,hi,hl,hr⟩ := covered z n k H t gap (by omega) (by omega)
  exact avoid t ht i hi hl hr

/-- The potential estimate implies existence of translations covering each label
at least M times. R is the sum of the one-translation weights for a fixed label. -/
theorem many_hits {X T : Type*} [Fintype X] [Fintype T]
    (hit : X → T → Prop) [∀ x, DecidablePred (hit x)]
    (L M : ℕ) (c R : ℝ) (pos : 0 ≤ c) (small : c ≤ 1)
    (reg : ∀ x, (∑ t, if hit x t then c else 1) = R)
    (bound : (Fintype.card X : ℝ)*R^L < (Fintype.card T : ℝ)^L * c^M) :
    ∃ a : Fin L → T, ∀ x, M ≤ (univ.filter fun i => hit x (a i)).card := by
  let w := fun (a : Fin L → T) (x : X) => c ^ (univ.filter fun i => hit x (a i)).card
  have hsum (x : X) : (∑ a : Fin L → T, w a x) = R^L := by
    have prod : ∀ a : Fin L → T, w a x = ∏ i, if hit x (a i) then c else 1 := by
      intro a
      rw [Finset.prod_ite]
      simp [w]
    simp_rw [prod]
    rw [← Fintype.prod_sum (fun (_ : Fin L) (t : T) => if hit x t then c else 1)]
    simp [reg x]
  have allsum : (∑ a : Fin L → T, ∑ x, w a x) < ∑ _a : Fin L → T, c^M := by
    rw [sum_comm]
    simp only [hsum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]
    exact bound
  by_contra h
  apply (not_le_of_gt allsum)
  apply sum_le_sum
  intro a _
  have bad : ¬ ∀ x, M ≤ (univ.filter fun i => hit x (a i)).card := fun hh => h ⟨a,hh⟩
  obtain ⟨x,hx⟩ := not_forall.mp bad
  have hw : c^M ≤ w a x := pow_le_pow_of_le_one pos small (le_of_not_ge hx)
  exact hw.trans (single_le_sum (f := w a) (fun _ _ => pow_nonneg pos _) (mem_univ x))
end PrivateWindows
#print axioms PrivateWindows.boundary
#print axioms PrivateWindows.unique
#print axioms PrivateWindows.many_hits
