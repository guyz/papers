import RankSampling.Likelihood
import RankSampling.Upper

/-! The binary channel for the two-sign construction, with reference inputs. -/
noncomputable section
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L] [Fintype I] [Fintype J]

def aliceTest (e : J ↪ L) (P : I → J → K) : Option (I ⊕ Bool) → Label I J L → K :=
  recode left (1/4) (fun i => 1 - (1/4) * target e P (left i))

def bobTest (e : J ↪ L) : Option (Option L) → Label I J L → K :=
  recode (right e) (1 / (2 * ((Fintype.card L : K) + 1))) (fun _ => 1)

omit [DecidableEq J] [DecidableEq L] [Fintype I] [Fintype J] [Fintype L] in
private theorem left_range (i : I ⊕ Bool) (z : Label I J L) :
    -(1:K) ≤ left i z ∧ left i z ≤ (1:K) := by
  obtain ⟨s,z⟩ := z
  cases i <;> cases z <;> simp [left, row, mark] <;> split_ifs <;> norm_num

omit [DecidableEq J] [DecidableEq I] [Fintype I] [Fintype J] in
private theorem right_range (e : J ↪ L) (j : Option L) (z : Label I J L) :
    -((Fintype.card L : K) + 1) ≤ right e j z := by
  have h : (0 : K) ≤ Fintype.card L := Nat.cast_nonneg _
  obtain ⟨s,z⟩ := z
  cases j <;> cases z <;> cases s <;>
    simp only [right, bit, col, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> linarith

omit [DecidableEq J] in
theorem test_pos {e : J ↪ L} {P : I → J → K} {n : ℕ}
    (h : Feasible e n (target e P)) :
    (∀ i z, 0 < aliceTest e P i z) ∧ (∀ j (z : Label I J L), 0 < (bobTest e j z : K)) := by
  have hF (i) (z) : 0 < aliceTest e P i z := by
    cases i with
    | none => exact one_pos
    | some i =>
      have bound := h.nonneg (f := fun z => (-1)*left i z + 1)
        (fun z => by linarith [(left_range (K := K) i z).2])
      rw [h.affine] at bound
      simp only [aliceTest, recode]
      linarith [(left_range (K := K) i z).1]
  have hG (j) (z : Label I J L) : 0 < (bobTest e j z : K) := by
    cases j with
    | none => exact one_pos
    | some j =>
      have b := right_range (K := K) e j z
      have r : (0:K) < 2*((Fintype.card L : K)+1) := by positivity
      simp only [bobTest, recode, one_div, inv_mul_eq_div]
      rw [← neg_lt_iff_pos_add, lt_div_iff₀ r]
      linarith [(Nat.cast_nonneg (α := K) (Fintype.card L))]
  exact ⟨hF,hG⟩

omit [DecidableEq J] in
/-- A depth budget is feasible in the split model exactly when the
two-party likelihood equations can be realized with that budget. -/
theorem channel_iff (e : J ↪ L) (P : I → J → K) (n : ℕ) :
    Flow (aliceTest e P) (bobTest e) n (target e P) (fun _ _ => 1) ↔
      Feasible e n (target e P) := by
  have ha : (1:K)/4 ≠ 0 := by norm_num
  have hb : (1:K)/(2*((Fintype.card L : K)+1)) ≠ 0 := by positivity
  have eq : Tree (aliceTest e P) (bobTest e) n (target e P) ↔ Feasible e n (target e P) :=
    tree_recode ha hb
  refine ⟨fun h => eq.mp (h.sound none none (fun _ => rfl) (fun _ => rfl)), fun h => ?_⟩
  obtain ⟨hF,hG⟩ := test_pos h
  refine (compilation none none (fun _ => rfl) (fun _ => rfl) hF hG ?_ ?_).mpr (eq.mpr h)
  · rintro (_|i)
    · exact h.const _
    · simp only [aliceTest, recode, h.affine]; ring
  · rintro (_|j)
    · exact h.const _
    · simp only [bobTest, recode, h.affine, target_right, mul_zero, zero_add]

end RankSampling
