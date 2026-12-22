module

public import Adaptive.Budget
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod

/-!
The uniform tape is a product of independent integer boxes with an
arbitrary finite type for all remaining randomness. On this space the
one-step boundary condition can be counted afresh at each reference cut.
-/
@[expose] public section
namespace CRTActive.Boxed
open Finset

abbrev Tape {ι : Type} (M : ι → ℕ) (Rest : Type) :=
  Rest × (∀ i, Fin (2*M i))

abbrev Wide (ι Rest : Type) := Rest × (ι → ℤ)

variable {ι Rest : Type} {M : ι → ℕ} {B : ℕ}

def widen (w : Tape M Rest) : Wide ι Rest :=
  (w.1, fun i => ((w.2 i).val : ℤ) - M i)

def fits (M : ι → ℕ) (v : Wide ι Rest) : Prop :=
  ∀ i, -(M i : ℤ) ≤ v.2 i ∧ v.2 i < M i

theorem fits_widen (w : Tape M Rest) : fits M (widen w) := by
  intro i
  have h := (w.2 i).isLt
  unfold widen
  dsimp only
  omega

theorem widen_injective (M : ι → ℕ) (Rest : Type) :
    Function.Injective (widen (M := M) (Rest := Rest)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  · exact h₁
  funext i
  apply Fin.ext
  have he := congrFun h₂ i
  change ((a.2 i).val:ℤ)-M i = ((b.2 i).val:ℤ)-M i at he
  omega

section Narrow

/-- Outside the boxes this is a total fallback. On valid integer
coordinates it is exactly the inverse of widening. -/
def narrow (M : ι → ℕ) [∀ i, NeZero (M i)] (v : Wide ι Rest) : Tape M Rest :=
  (v.1, fun i => ⟨(v.2 i + M i).toNat % (2*M i),
    Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos (M i)))⟩)

variable [∀ i, NeZero (M i)]

theorem widen_narrow {v : Wide ι Rest} (ok : fits M v) : widen (narrow M v) = v := by
  apply Prod.ext
  · rfl
  funext i
  have hl := ok i
  have h : (v.2 i + M i).toNat < 2*M i := by omega
  change (((v.2 i + M i).toNat % (2*M i) : ℕ) : ℤ) - M i = v.2 i
  rw [Nat.mod_eq_of_lt h]
  omega

theorem narrow_widen (w : Tape M Rest) : narrow M (widen w) = w :=
  widen_injective M Rest (widen_narrow (fits_widen w))

end Narrow

section Count
variable [Fintype ι] [DecidableEq ι] [Fintype Rest]

/-- The selected coordinate is a uniform factor of the full tape space,
even when all box radii differ. -/
def split (M : ι → ℕ) (Rest : Type) (i : ι) :
    Tape M Rest ≃ Fin (2*M i) × ((∀ j : {j // j ≠ i}, Fin (2*M j.val)) × Rest) :=
  (((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.piSplitAt i (fun j => Fin (2*M j))) (Equiv.refl Rest))).trans
      (Equiv.prodAssoc _ _ _))

open scoped Classical in
noncomputable def edge (M : ι → ℕ) (Rest : Type) [Fintype Rest] (B : ℕ) :
    Finset (Tape M Rest) :=
  univ.filter fun w => ∃ i, nearEdge (M i) (M i / 2^B) (w.2 i).val

theorem mem_edge {w : Tape M Rest} :
    w ∈ edge M Rest B ↔ ∃ i, nearEdge (M i) (M i / 2^B) (w.2 i).val := by
  classical
  simp only [edge, mem_filter, mem_univ, true_and]

theorem edgeBound {n N s : ℕ}
    (pos : ∀ i, 0 < M i) (div : ∀ i, 2^B ∣ M i)
    (number : Fintype.card ι ≤ 2^12 * (N+s)^2) :
    2^B * (edge M Rest B).card ≤ 2^13 * (N+s)^2 * (n+2) * Fintype.card (Tape M Rest) := by
  apply boxUnion M pos div (split M Rest) number
  intro w hw
  obtain ⟨i, hi⟩ := mem_edge.mp hw
  refine ⟨i, ?_⟩
  change nearEdge (M i) ((n+1)*(M i/2^B)) (w.2 i).val
  have h : M i/2^B ≤ (n+1)*(M i/2^B) := by rw [Nat.succ_mul]; omega
  unfold nearEdge at hi ⊢
  omega

/-- Only one move is charged at a time. At the next cut the same test
is performed on the translated tape. -/
theorem fit [∀ i, NeZero (M i)] {w : Tape M Rest} {v : Wide ι Rest}
    (good : w ∉ edge M Rest B)
    (close : ∀ i, |(widen w).2 i - v.2 i| ≤ ((M i / 2^B : ℕ) : ℤ)) :
    widen (narrow M v) = v := by
  apply widen_narrow
  intro i
  have notEdge : ¬nearEdge (M i) (M i/2^B) (w.2 i).val :=
    fun h => good (mem_edge.mpr ⟨i,h⟩)
  have hh := close i
  rw [abs_sub_comm] at hh
  have step := boxStep notEdge hh
  change -(M i:ℤ) ≤ (widen w).2 i + (v.2 i - (widen w).2 i) ∧
    (widen w).2 i + (v.2 i - (widen w).2 i) < M i at step
  omega

end Count
end CRTActive.Boxed
