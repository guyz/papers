module
public import Strong23.Bipartite
public import Strong23.Policy

/-! A local assignment has exactly six symbols. A vertex reads two incident
edge positions for each of the three groups. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype

inductive Wing
  | x | y | z
  deriving DecidableEq

instance : Fintype Wing where
  elems := {.x, .y, .z}
  complete i := by cases i <;> simp

abbrev Tag := Bool × Wing
abbrev Symbols (Q : Type) := Wing → Pair (Symb Q)
abbrev Vertex (H : Type) := Bool × H

namespace Matching
variable {H Q J : Type} (g : Matching H)

def first : Wing → Equiv.Perm H
  | .x | .y => g.xy
  | .z => g.xz

def second : Wing → Equiv.Perm H
  | .x => g.xz
  | .y | .z => g.yz

def position (a : Equiv.Perm H) : Vertex H → H
  | (false,k) => k
  | (true,k) => a.symm k

def readAt (i : Wing) (v : Vertex H) (x : Input H Q) : Pair (Symb Q) :=
  ((x (position (g.first i) v)).1, (x (position (g.second i) v)).2)

def around (v : Vertex H) (u : Wing → Input H Q) : Symbols Q :=
  fun i => g.readAt i v (u i)

def sign (J : Type) [Field J] (v : Vertex H) : J := if v.1 then -1 else 1

def incidenceAt (J : Type) [Field J] [DecidableEq H] (a : Equiv.Perm H)
    (v : Vertex H) (k : H) : J :=
  Graph.unitAt J v (false,k) - Graph.unitAt J v (true,a k)

variable [Field J] [DecidableEq H]

theorem incidenceAt_eq (a : Equiv.Perm H) (v : Vertex H) (k : H) :
    incidenceAt J a v k = if k = position a v then sign J v else 0 := by
  rcases v with ⟨_ | _, j⟩ <;>
    simp [incidenceAt, sign, position, Graph.unitAt, Equiv.eq_symm_apply, neg_ite]

theorem incidenceAt_ne (a : Equiv.Perm H) (v : Vertex H) (k : H) :
    incidenceAt J a v k ≠ 0 ↔ k = position a v := by
  rw [incidenceAt_eq]
  have : sign J v ≠ 0 := by unfold sign; split <;> simp
  simp [this]

variable [Fintype H] [DecidableEq Q]

def total (J : Type) [Field J] (s : Symbols Q) : J :=
  label J (s .x).1 (s .y).1 + label J (s .x).2 (s .z).1 + label J (s .y).2 (s .z).2

theorem evaluation (v : Vertex H) (u : Wing → Input H Q) :
    fullEquation (g.graph.incidence J v) (u .x) (u .y) (u .z) =
      sign J v * total J (g.around v u) := by
  change (∑ k, (incidenceAt J g.xy v k * label J (u .x k).1 (u .y k).1 +
    incidenceAt J g.xz v k * label J (u .x k).2 (u .z k).1 +
    incidenceAt J g.yz v k * label J (u .y k).2 (u .z k).2)) = _
  simp [incidenceAt_eq, Finset.sum_add_distrib, ite_mul, total, around, readAt, first, second,
    mul_add]

def Violates (root : Vertex H) (J : Type) [Field J] (v : Vertex H) (s : Symbols Q) : Prop :=
  sign J v * total J s ≠ Graph.unitAt J v root

variable {root : Vertex H}

theorem violation (root : Vertex H) (u : Wing → Input H Q) :
    ∃ v, Violates root J v (g.around v u) := by
  obtain ⟨v,h⟩ := violationExists (J := J) g.graph root (u .x) (u .y) (u .z)
  exact ⟨v,by rwa [evaluation] at h⟩

abbrev Record (root : Vertex H) (J Q : Type) [Field J] [DecidableEq Q] :=
  { r : Vertex H × Symbols Q // Violates root J r.1 r.2 }

def asRole (r : Record root J Q) : Role g.graph root J Q :=
  .tuple r.val.1 (fun _ => r.val.2 .x) (fun _ => r.val.2 .y) (fun _ => r.val.2 .z)
    (by
      rw [evaluation g r.val.1 (fun i _ => r.val.2 i)]
      exact r.property)

def sees (r : Record root J Q) (i : Wing) (x : Input H Q) : Prop :=
  g.readAt i r.val.1 x = r.val.2 i

theorem asRole_x (r : Record root J Q) (x : Input H Q) :
    (g.asRole r).X x ↔ g.sees r .x x := by
  change (∀ k, (incidenceAt J g.xy r.val.1 k ≠ 0 → (x k).1 = (r.val.2 .x).1) ∧
    (incidenceAt J g.xz r.val.1 k ≠ 0 → (x k).2 = (r.val.2 .x).2)) ↔ _
  simp [incidenceAt_ne, forall_and, sees, readAt, first, second, Prod.ext_iff]

theorem asRole_y (r : Record root J Q) (x : Input H Q) :
    (g.asRole r).Y x ↔ g.sees r .y x := by
  change (∀ k, (incidenceAt J g.xy r.val.1 k ≠ 0 → (x k).1 = (r.val.2 .y).1) ∧
    (incidenceAt J g.yz r.val.1 k ≠ 0 → (x k).2 = (r.val.2 .y).2)) ↔ _
  simp [incidenceAt_ne, forall_and, sees, readAt, first, second, Prod.ext_iff]

theorem asRole_z (r : Record root J Q) (x : Input H Q) :
    (g.asRole r).Z x ↔ g.sees r .z x := by
  change (∀ k, (incidenceAt J g.xz r.val.1 k ≠ 0 → (x k).1 = (r.val.2 .z).1) ∧
    (incidenceAt J g.yz r.val.1 k ≠ 0 → (x k).2 = (r.val.2 .z).2)) ↔ _
  simp [incidenceAt_ne, forall_and, sees, readAt, first, second, Prod.ext_iff]

end Matching
end Strong23
