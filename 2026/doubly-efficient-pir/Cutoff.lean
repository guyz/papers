import Std

/- Appendix A.3. The rank of a cutoff counts active detecting slots only.
   The predicates may be chosen afresh for each split. Indices start at 0. -/
namespace Cutoff

variable (active detects : Nat → Bool)

def eligible (i : Nat) : Bool := active i && detects i

/-- Number of eligible indices strictly below n. -/
def rank : Nat → Nat
  | 0 => 0
  | i+1 => rank i + (if eligible active detects i then 1 else 0)

def valid (n r i : Nat) : Prop :=
  i < n ∧ eligible active detects i = true ∧ rank active detects (i+1) = r

theorem mono {i j : Nat} (le : i ≤ j) :
    rank active detects i ≤ rank active detects j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact Nat.le_refl _
    · have h := ih (by omega)
      rw [rank]
      omega

theorem existsCut {n r : Nat} (pos : 0 < r) (enough : r ≤ rank active detects n) :
    ∃ i, valid active detects n r i := by
  induction n with
  | zero => rw [rank] at enough; omega
  | succ n ih =>
    by_cases earlier : r ≤ rank active detects n
    · obtain ⟨i, hi, det, eq⟩ := ih earlier
      exact ⟨i, by omega, det, eq⟩
    · rw [rank] at enough
      split at enough
      · rename_i hit
        exact ⟨n, Nat.lt_succ_self _, hit, by rw [rank, ite_eq_left hit]; omega⟩
      · omega

/-- The guessed prefix consists exactly of the first r eligible indices. -/
theorem inPrefix {n r i j : Nat} (v : valid active detects n r i)
    (hit : eligible active detects j = true) :
    j ≤ i ↔ rank active detects (j+1) ≤ r := by
  obtain ⟨_, _, eq⟩ := v
  constructor
  · intro h
    rw [← eq]
    exact mono active detects (by omega)
  · intro h
    by_cases gt : j ≤ i
    · exact gt
    have m := mono active detects (i := i+1) (j := j) (by omega)
    rw [rank, ite_eq_left hit] at h
    omega

theorem unique {n r i j : Nat} (u : valid active detects n r i)
    (v : valid active detects n r j) : i = j :=
  Nat.le_antisymm ((inPrefix active detects v u.2.1).mpr (Nat.le_of_eq u.2.2))
                   ((inPrefix active detects u v.2.1).mpr (Nat.le_of_eq v.2.2))

theorem noFrozen {n r i : Nat} (frozen : active i = false) :
    ¬ valid active detects n r i := by
  intro h
  have e := h.2.1
  simp [eligible, frozen] at e

#print axioms Cutoff.existsCut
#print axioms Cutoff.inPrefix
#print axioms Cutoff.unique
#print axioms Cutoff.noFrozen
end Cutoff
