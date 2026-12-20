import RankSampling.Lower
import RankSampling.Construction
import RankSampling.Padding

/-! The cost formula, its decision version and padding by an identity block. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem LowRank.coeff {P : I → J → K} {k : ℕ} (hr : LowRank P k) (i : I) (j : J) :
    0 ≤ P i j := by
  obtain ⟨_,_,hu,hv,h⟩ := hr
  rw [h]
  exact sum_nonneg fun t _ => mul_nonneg (hu t i) (hv t j)

theorem LowRank.mono {P : I → J → K} {k k' : ℕ} (hr : LowRank P k) (h : k ≤ k') :
    LowRank P k' := by
  have hz : LowRank (0 : I → J → K) (k'-k) :=
    ⟨fun _ _ => 0, fun _ _ => 0, by simp, by simp, by simp⟩
  simpa only [one_mul, sub_self, zero_mul, add_zero, Nat.add_sub_of_le h]
    using LowRank.weighted (zero_le_one' K) le_rfl hr hz

variable [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {P : I → J → K} {e : J ↪ L} {r B k : ℕ}

/-- Number of bits for two separately coded indices. -/
def depth (I J : Type) [Fintype I] [Fintype J] :=
  Nat.clog 2 (Fintype.card I) + Nat.clog 2 (Fintype.card J)

omit [Nonempty I] [Nonempty J] in
theorem bound (hd : Fintype.card L = 2^depth I J)
    (hn : ∀ i j, 0 ≤ P i j) (hP : ∑ i, ∑ j, P i j = 1) (h : Feasible e B (target e P)) :
    ∃ t, LowRank P t ∧ t * 2^(2 + depth I J) ≤ 2^B := by
  obtain ⟨a,b,ha,hb,hc⟩ := stopping_bound hd h (balanced_target_aux hn hP e)
  rw [block_target] at ha hb
  rw [show 2 + depth I J = depth I J + 1 + 1 by omega, pow_succ]
  rcases le_total a b with hab | hba
  · refine ⟨a, ha, ?_⟩
    rw [← mul_assoc, mul_two, ← add_mul]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left hab _)).trans hc
  · refine ⟨b, hb, ?_⟩
    rw [← mul_assoc, mul_two, ← add_mul]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right hba _)).trans hc

/-- The exact worst-case depth, conditional on the supplied minimal rank r. -/
theorem exact_cost (hd : Fintype.card L = 2^depth I J)
    (hP : ∑ i, ∑ j, P i j = 1) (hr : LowRank P r) (hmin : ∀ k, LowRank P k → r ≤ k) :
    Feasible e B (target e P) ↔ 2 + depth I J + Nat.clog 2 r ≤ B := by
  constructor
  · intro h
    obtain ⟨t,ht,hb⟩ := bound hd hr.coeff hP h
    have hpos : t ≠ 0 := by
      rintro rfl
      obtain ⟨_,_,_,_,he⟩ := ht
      simp [he] at hP
    have hdepth : 2 + depth I J ≤ B := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hpos)) hb
    have ht' : t ≤ 2^(B-(2+depth I J)) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2+depth I J))
      rw [← pow_add, Nat.sub_add_cancel hdepth]
      exact hb
    have hk := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((hmin t ht).trans ht')
    omega
  · intro h
    have tr := construction (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card I))
      (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card J))
      hd.le ((lowRank_iff_mixture hP).mp hr) (Nat.le_pow_clog (by decide : 1 < 2) r) e
    exact tr.weaken h

/-- At a specified budget, no prior knowledge of the optimal rank is needed. -/
theorem budget_iff (hd : Fintype.card L = 2^depth I J)
    (hn : ∀ i j, 0 ≤ P i j) (hP : ∑ i, ∑ j, P i j = 1) (k : ℕ) :
    Feasible e (2 + depth I J + k) (target e P) ↔ LowRank P (2^k) := by
  constructor
  · intro h
    obtain ⟨t,ht,hb⟩ := bound hd hn hP h
    rw [pow_add 2 (2+depth I J) k, mul_comm (2^(2+depth I J))] at hb
    exact ht.mono (Nat.le_of_mul_le_mul_right hb (by positivity))
  · intro h
    exact construction (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card I))
      (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card J))
      hd.le ((lowRank_iff_mixture hP).mp h) le_rfl e

def total {A B : Type} [Fintype A] [Fintype B] (M : A → B → K) : K :=
  ∑ i, ∑ j, M i j

def padded (P : I → J → K) (t : ℕ) (i : I ⊕ Fin t) (j : J ⊕ Fin t) : K :=
  diag P t i j / total (diag P t)

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] [Fintype I] [Fintype J] in
theorem diag_nonneg (hn : ∀ i j, 0 ≤ P i j) (t : ℕ)
    (i : I ⊕ Fin t) (j : J ⊕ Fin t) : 0 ≤ diag P t i j := by
  cases i <;> cases j <;> simp [diag, hn]
  split <;> simp

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
theorem diag_pos (hn : ∀ i j, 0 ≤ P i j) {t : ℕ} (ht : 0 < t) :
    0 < total (diag P t) := by
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => diag_nonneg hn t i j)
    ⟨.inr ⟨0,ht⟩, mem_univ _, sum_pos' (fun j _ => diag_nonneg hn t _ j)
      ⟨.inr ⟨0,ht⟩,mem_univ _, by simp [diag]⟩⟩

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
theorem padded_total (hn : ∀ i j, 0 ≤ P i j) {t : ℕ} (ht : 0 < t) :
    ∑ i, ∑ j, padded P t i j = 1 := by
  simp only [padded, ← sum_div]
  exact div_self (diag_pos hn ht).ne'

/-- The rank-threshold reduction with t padding columns. Set t = 2^b-k. -/
theorem padded_iff {b t : ℕ} {e' : (J ⊕ Fin t) ↪ L}
    (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (ht : 0 < t) (hb : 2^b = k+t) :
    Feasible e' (2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + b) (target e' (padded P t)) ↔
      LowRank P k := by
  have hp := diag_pos hn ht
  rw [budget_iff (e := e') (P := padded P t) hd (fun i j => div_nonneg (diag_nonneg hn t i j) hp.le)
      (padded_total hn ht), hb]
  exact normalized_diag_iff hp

end RankSampling
