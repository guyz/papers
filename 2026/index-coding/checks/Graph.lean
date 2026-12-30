module

public import Degree
public import Binomial
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! An end-to-end finite-field, zero-error converse for a modular component.
The other components may contribute arbitrarily many additional inputs. -/
namespace ModularComponent
open Finset IndexDegree
variable {I Y O F : Type*} [DecidableEq I] [Fintype I]

theorem count (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    (caps I k).card = ∑ j ∈ range (k+1), (Fintype.card I).choose j := by
  let sets := fun j => powersetCard j (univ : Finset I)
  have eq : caps I k = (range (k+1)).biUnion sets := by
    ext u
    simp [sets]
  have disj : (↑(range (k+1)) : Set ℕ).PairwiseDisjoint sets := by
    intro j _ l _ ne
    exact disjoint_left.mpr fun _ hu hv =>
      ne ((mem_powersetCard.mp hu).2.symm.trans (mem_powersetCard.mp hv).2)
  rw [eq,card_biUnion disj]
  simp [sets]

def gap (label : Y → Finset I) (x y : Y) :=
  ((label y) \ (label x)).card

def neighbor (label : Y → Finset I) (h : ℕ) (y : Y) :=
  {x : Y // x ≠ y ∧ h ∣ gap label x y}

def bit (label : Y → Finset I) (i : I) (y : Y) : ℕ :=
  if i ∈ label y then 1 else 0

theorem gap_sum (label : Y → Finset I) (x y : Y) :
    gap label x y = ∑ i ∈ univ \ label x, bit label i y := by
  unfold bit
  rw [← sum_filter]
  have eq : (univ \ label x).filter (fun i => i ∈ label y) = label y \ label x := by
    ext i
    simp [and_comm]
  rw [eq]
  simp [gap]

variable [Field F] [Fintype F] [Fintype Y]

/-- The decoder is only given the broadcast and its neighbor files.
The field, degree, number of copies and coordinates outside the component are arbitrary.
The congruence on c is the modular inverse condition used in Section 3. -/
theorem converse {p h a s c b l t : ℕ} [Fact (Nat.Prime p)] [CharP F p]
    (label : Y → Finset I) (inj : Function.Injective label)
    (size : ∀ x, (label x).card = s) (pos : 0 < h)
    (hm : s/h < p^a) (hc : c*h+1 ≡ 0 [MOD p^a])
    (E : Fin l → (((Y × Fin b) ⊕ O) → F) → F) (deg : ∀ j, Degree t (E j))
    (D : (y : Y) → (Fin l → F) → (neighbor label h y → Fin b → F) → Fin b → F)
    (recover : ∀ y z, D y (fun j => E j z) (fun x i => z (.inl (x.val,i))) =
                          fun i => z (.inl (y,i))) :
    b * Fintype.card Y ≤ (∑ j ∈ range ((s/h)*t+1), (Fintype.card I).choose j) * l := by
  let m := s/h
  let A (x y : Y) := ((m + c * gap label x y).choose m : F)
  have diag (x : Y) : A x x = 1 := by simp [A,gap]
  have edge (y : Y) (x : neighbor label h y) : A x.val y = 0 := by
    obtain ⟨i,hi⟩ := x.property.2
    rw [Nat.mul_comm] at hi
    have small : i ≤ s/h := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [← hi, ← size y]
      exact card_le_card sdiff_subset
    have nz : i ≠ 0 := by
      intro he
      have sub : label y ⊆ label x.val := by
        apply sdiff_eq_empty_iff_subset.mp
        apply card_eq_zero.mp
        simpa [gap,he] using hi
      exact x.property.1 (inj (eq_of_subset_of_card_le sub (by rw [size,size])).symm)
    have filter := IndexFilter.competing hm hc i small
    rw [ite_eq_right nz] at filter
    unfold A
    rw [hi]
    exact (CharP.cast_eq_zero_iff F p _).mpr (Nat.modEq_zero_iff_dvd.mp filter)
  let e := fun i y => (bit label i y : F)
  have bits (i : I) (y : Y) : bit label i y = 0 ∨ bit label i y = 1 := by
    unfold bit
    split <;> simp
  have idem (i : I) : e i * e i = e i := by
    ext y
    rcases bits i y with h0|h0 <;> simp [e,h0]
  have lands (x : Y) : A x ∈ layer e (caps I m) := by
    have col := column (F := F) (bit label) bits (univ \ label x) m c m
    simpa only [A,e,← gap_sum] using col
  let z := fun (u : Y → Fin b → F) (y : Y) => Sum.elim
      (fun x : Y × Fin b => u x.1 x.2 * A x.1 y) (fun _ : O => (0 : F))
  have low (u : Y → Fin b → F) (w : (Y × Fin b) ⊕ O) :
      (fun y => z u y w) ∈ layer e (caps I m) := by
    cases w with
    | inl x => exact (layer e (caps I m)).smul_mem (u x.1 x.2) (lands x.1)
    | inr _ => exact (layer e (caps I m)).zero_mem
  rw [← count]
  apply graph_bound e idem z low E deg (fun y v => D y v 0)
  intro y u
  have side : (fun (x : neighbor label h y) i => z u y (.inl (x.val,i))) = 0 := by
    funext x i
    simp [z,edge y x]
  have eq := recover y (z u y)
  rw [side] at eq
  rw [eq]
  funext i
  simp [z,diag]

end ModularComponent
#print axioms ModularComponent.converse
