module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! The finite assignment and counting steps for the index coding bounds. -/
namespace Broadcast
open Finset

/-- Every label can choose a distinct slot when left degrees dominate right degrees. -/
theorem assign {X R : Type*} [Fintype X] [DecidableEq R]
    (slots : X → Finset R) (M : ℕ) (pos : 0 < M)
    (left : ∀ x, M ≤ (slots x).card)
    (right : ∀ r, (univ.filter fun x => r ∈ slots x).card ≤ M) :
    ∃ f : X → R, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
  apply (all_card_le_biUnion_card_iff_existsInjective' slots).mp
  intro s
  have h : s.card * M ≤ (s.biUnion slots).card * M := by
    apply card_mul_le_card_mul (fun x r => r ∈ slots x)
    · intro x hx
      apply (left x).trans
      apply card_le_card
      exact fun r hr => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hr⟩,hr⟩
    · intro r _
      apply le_trans _ (right r)
      apply card_le_card
      exact fun x hx => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
  exact Nat.le_of_mul_le_mul_right h pos

/-- Only one member of any slot can be matched to a given translation. -/
theorem private_window {X J T S P : Type*} (f : X → T × S) (hf : Function.Injective f)
    (window : X → J → P) (j : X → J)
    (uniqueSlot : ∀ x y, (f x).1 = (f y).1 →
      window x (j x) = window y (j x) → (f x).2 = (f y).2)
    (x y : X) (hxy : x ≠ y) (ht : (f x).1 = (f y).1) :
    window x (j x) ≠ window y (j x) :=
  fun hw => hxy (hf (Prod.ext ht (uniqueSlot x y ht hw)))

/-- Recovering each row from one evaluation of the common table forces injectivity. -/
theorem table_injective {X A C : Type*} (table : (X → A) → C)
    (recover : X → C → A) (correct : ∀ x h, recover x (table h) = h x) :
    Function.Injective table := by
  intro h g eq
  funext x
  rw [← correct x h, ← correct x g, eq]

/-- Counting applies to nonlinear encoders too. C records the whole evaluated table. -/
theorem table_count {X A C : Type*} [Fintype X] [Fintype A] [Fintype C] [DecidableEq X]
    (table : (X → A) → C)
    (recover : X → C → A) (correct : ∀ x h, recover x (table h) = h x) :
    Fintype.card A ^ Fintype.card X ≤ Fintype.card C := by
  simpa only [Fintype.card_fun] using Fintype.card_le_of_injective table (table_injective table recover correct)

end Broadcast
#print axioms Broadcast.assign
#print axioms Broadcast.private_window
#print axioms Broadcast.table_count
