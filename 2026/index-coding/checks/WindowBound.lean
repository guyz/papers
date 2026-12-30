module

public import Coded

@[expose] public section

/-! Dimension bound for any collection of windows read by iterating one successor map.
Taking cyclic successor yields the finite lower bound in Theorem 5.1. -/
noncomputable section
namespace WindowBound
open Finset Module Coded
variable {Y J P F : Type*} [Field F] [DecidableEq P]
variable (next : J → J) (letter : J → Y → P) (base : P) (k : ℕ)

def view (m : ℕ) (j : J) (y : Y) : Fin m → P :=
  fun i => letter (next^[i.val] j) y

abbrev Slot (J : Type*) {P : Type*} (base : P) (k : ℕ) :=
  Option (J × {a : P // a ≠ base} × (Fin k → P))

def generator : Slot J base k → Y → F
  | none => fun _ => 1
  | some (j,a,r) => fun y =>
      if a.val = letter j y ∧ r = view next letter k (next j) y then 1 else 0

def space : Submodule F (Y → F) :=
  Submodule.span F (Set.range (generator (F := F) next letter base k))

variable [Fintype P]
theorem front (j : J) (Q : P → (Fin k → P) → F) (zero : ∀ r, Q base r = 0) :
    (fun y => Q (letter j y) (view next letter k (next j) y)) ∈
      space next letter base k := by
  let f := fun a r y =>
    if a = letter j y ∧ r = view next letter k (next j) y then (1 : F) else 0
  have hit (a : P) (r : Fin k → P) :
      Q a r • f a r ∈ space next letter base k := by
    by_cases h : a = base
    · rw [h,zero,zero_smul]
      exact Submodule.zero_mem _
    · have mem : f a r ∈ space (F := F) next letter base k :=
        Submodule.subset_span (Set.mem_range.mpr ⟨some (j,⟨a,h⟩,r),rfl⟩)
      exact Submodule.smul_mem _ _ mem
  have eq : (fun y => Q (letter j y) (view next letter k (next j) y)) =
      ∑ a, ∑ r, Q a r • f a r := by
    ext y
    simp [f,ite_and]
  rw [eq]
  exact Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun r _ => hit a r))

/-- Separate the dependence on the first letter and recurse on the remaining window. -/
theorem all_views (m : ℕ) (small : m ≤ k+1) (j : J) (Q : (Fin m → P) → F) :
    (fun y => Q (view next letter m j y)) ∈ space next letter base k := by
  induction m generalizing j with
  | zero =>
    have mem : (fun _ : Y => (1 : F)) ∈ space (F := F) next letter base k :=
      Submodule.subset_span (Set.mem_range.mpr ⟨none,rfl⟩)
    have eq : (fun y => Q (view next letter 0 j y)) =
        Q (fun _ => base) • (fun _ : Y => (1:F)) := by
      ext y
      have h : view next letter 0 j y = (fun _ => base) := by funext i; exact Fin.elim0 i
      simp [h]
    rw [eq]
    exact Submodule.smul_mem _ _ mem
  | succ m ih =>
    have hm : m ≤ k := by omega
    let join : P → (Fin m → P) → Fin (m+1) → P := fun a r => Fin.cons a r
    let cut : (Fin k → P) → Fin m → P := fun r i => r (Fin.castLE hm i)
    let R := fun a r => Q (join a (cut r)) - Q (join base (cut r))
    have h := front next letter base k j R (fun _ => sub_self _)
    have tail := ih (by omega) (next j) (fun r => Q (join base r))
    have joined (y : Y) : join (letter j y) (view next letter m (next j) y) =
        view next letter (m+1) j y := by
      funext i
      cases i using Fin.cases with
      | zero => simp [join,view]
      | succ i => simp [join,view,Function.iterate_succ_apply]
    have short (y : Y) : cut (view next letter k (next j) y) =
        view next letter m (next j) y := rfl
    have eq : (fun y => Q (view next letter (m+1) j y)) =
        (fun y => R (letter j y) (view next letter k (next j) y)) +
        (fun y => Q (join base (view next letter m (next j) y))) := by
      ext y
      simp only [Pi.add_apply,R,short,joined,sub_add_cancel]
    rw [eq]
    exact add_mem h tail

variable [Fintype J] [Fintype Y]

omit [Fintype Y] in
theorem dimension : finrank F (space (F := F) next letter base k) ≤
    1 + Fintype.card J * (Fintype.card P-1) * Fintype.card P^k := by
  have h := finrank_range_le_card (R := F) (generator (F := F) next letter base k)
  have count : Fintype.card {a : P // a ≠ base} = Fintype.card P - 1 := by
    simp
  change finrank F (space (F := F) next letter base k) ≤ Fintype.card (Slot J base k) at h
  rw [show Fintype.card (Slot J base k) = 1 + Fintype.card J *
      (Fintype.card P - 1) * Fintype.card P ^ k by
    simp only [Slot,Fintype.card_option,Fintype.card_prod,count,Fintype.card_fun,Fintype.card_fin]
    rw [Nat.add_comm, Nat.mul_assoc]] at h
  exact h

theorem converse (base : P) {b l : ℕ} (own : Y → J)
    (E : Fin l → Data Y J b F →ₗ[F] F)
    (D : Y → (Fin l → F) → Info Y J b F → Fin b → F)
    (ok : ∀ y z, D y (fun j => E j z) (observe (view next letter (k+1)) y z) =
       fun i => z (y,own y,i)) :
    b * Fintype.card Y ≤ (1 + Fintype.card J * (Fintype.card P - 1) *
      Fintype.card P^k) * l := by
  have hits (j : J) (x : Y) :
      (fun y => if view next letter (k+1) j x = view next letter (k+1) j y
                then (1 : F) else 0) ∈ space next letter base k :=
    all_views next letter base k _ le_rfl j
      (fun w => if view next letter (k+1) j x = w then (1:F) else 0)
  exact (Coded.linear _ own _ hits E D ok).trans
    (Nat.mul_le_mul_right l (dimension next letter base k))

def cyclic (d : ℕ) (i : Fin (d+1)) : Fin (d+1) :=
  ⟨(i.val+1) % (d+1), Nat.mod_lt _ (Nat.succ_pos d)⟩

abbrev Labels (r : ℕ) := Fin (2*(r+1)+1) → Fin 2

def windows (r : ℕ) :=
  view (cyclic (2*(r+1))) (fun i (x : Labels r) => x i) (r+1)

/-- Li's binary windows, with k = r+1. The relabeling from odd offsets
to ordinary consecutive windows is described in Section 5.1 of the paper. -/
theorem binary {r b l : ℕ} (own : Labels r → Fin (2*(r+1)+1))
    (E : Fin l → Data (Labels r) (Fin (2*(r+1)+1)) b F →ₗ[F] F)
    (D : Labels r → (Fin l → F) → Info (Labels r) (Fin (2*(r+1)+1)) b F → Fin b → F)
    (ok : ∀ y z, D y (fun j => E j z) (observe (windows r) y z) =
       fun i => z (y,own y,i)) :
    b * 2^(2*(r+1)+1) ≤ (1 + (2*(r+1)+1)*2^r)*l := by
  have h := converse (cyclic (2*(r+1))) (fun i (x : Labels r) => x i)
    r (0 : Fin 2) own E D ok
  simpa [Labels, Fintype.card_fun] using h

end WindowBound
#print axioms WindowBound.converse
#print axioms WindowBound.binary
