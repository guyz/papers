import Ordered
import Majority
/-! Explicit instantiation of the ordered lemma with the one-bit majority responses. -/
namespace Short
open Majority Ordered

def positions (a k : Nat) := List.range' a (2*k-1)

def sites (b : Nat → Bool) (a k : Nat) (xs : List Nat) : Sites :=
  (positions a k).map (fun j => (decide (j ∈ xs), b j))

theorem count (b : Nat → Bool) (a k : Nat) (xs : List Nat) :
    gaps (sites b a k xs) = ((positions a k).filter fun i => decide (i ∈ xs)).length := by
  rw [gaps, sites, List.filter_map, List.length_map]
  rfl

theorem upper (b : Nat → Bool) (a k : Nat) (xs : List Nat) :
    gaps (sites b a k xs) ≤ xs.length := by
  rw [count]
  apply List.Nodup.length_le_of_subset
  · exact (List.nodup_range' 1).sublist List.filter_sublist
  · intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2

def entry (g : Bool) (b : Nat → Bool) (k a : Nat) (xs : List Nat) :=
  if k = 0 then false
  else if xs ⊆ positions a k then coeff g (sites b a k xs) (vote k)
  else false

theorem accurate (g : Bool) (b : Nat → Bool) (k a : Nat) (xs : List Nat) (few : xs.length < k) :
    entry g b k a xs = leading g xs := by
  unfold entry
  rw [ite_eq_right (by omega : k ≠ 0)]
  by_cases within : xs ⊆ positions a k
  · rw [ite_eq_left within, accuracy k g _ (by simp [sites, positions]) (Nat.lt_of_le_of_lt (upper b a k xs) few)]
    unfold leading
    have zero : gaps (sites b a k xs) = 0 ↔ xs = [] := by
      rw [count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h
        cases xs with
        | nil => rfl
        | cons x xs =>
          exact False.elim (h x (within (by simp)) (by simp))
      · intro h
        simp [h]
    simp [zero]
  · have ne : xs ≠ [] := fun eq => within (by simp [eq])
    simp [within, leading, ne]

theorem outside (g : Bool) (b : Nat → Bool) (k a : Nat) (xs : List Nat)
    (bad : ∃ j ∈ xs, a + (2*k-1) ≤ j) :
    entry g b k a xs = false := by
  obtain ⟨j,hj,he⟩ := bad
  have no : ¬ xs ⊆ positions a k := by
    intro h
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (h hj)
    rw [Nat.one_mul] at eq
    omega
  simp [entry, no]

def block (g : Bool) (b : Nat → Bool) : Block where
  value := g
  coeff := entry g b
  cut a e := a + (2*e+1)
  next := by intros; omega
  zero := by simp [entry]
  accuracy := accurate g b
  locality := by
    intro k a xs h
    obtain ⟨j,hj,he⟩ := h
    exact ⟨outside g b _ _ _ ⟨j,hj,by omega⟩, outside g b _ _ _ ⟨j,hj,by omega⟩⟩

abbrev Source := Bool × (Nat → Bool)
def blocks (inputs : List Source) := inputs.map fun p => block p.1 p.2

theorem oldProduct (inputs : List Source) :
    total (blocks inputs) = inputs.all Prod.fst := by
  induction inputs with
  | nil => rfl
  | cons i l ih =>
    change (i.1 && total (blocks l)) = _
    rw [ih]
    rfl

theorem shortGap (inputs : List Source) (h a : Nat) (xs : List Nat) (few : xs.length < h) :
    run (blocks inputs) h a xs = leading (inputs.all Prod.fst) xs := by
  rw [orderedGap _ h a xs few, oldProduct]

/-- e is the ordered vector of difference indices. -/
theorem fits (e : List Nat) (h : Nat) (small : e.sum < h) :
    (e.map (fun i => 2*i+1)).sum ≤ e.length + 2*h - 2 := by
  have eq : (e.map (fun i => 2*i+1)).sum = 2*e.sum+e.length := by
    clear small
    induction e with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]; omega
  omega

#print axioms Short.shortGap
#print axioms Short.fits
end Short
