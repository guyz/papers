module
public import Strong23.Access
public import Strong23.Reduction

/-! Every erasure used in the two-copy rank argument belongs to the concrete
access structure. The dealer may have an arbitrary distribution for each secret. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
namespace Matching
variable {H Q S K : Type} [DecidableEq H] [DecidableEq Q] [Fintype H]
    (g : Matching H) (root : Vertex H)

def assign (b : Bool) : Player root Q → Role g.graph root (Prime b) Q
  | .inl ⟨j,r⟩ =>
    if h : j = b then g.asRole (h ▸ r) else .other False False False (by simp)
  | .inr s => .other ((b,Wing.x) ∈ s.val) ((b,Wing.y) ∈ s.val) ((b,Wing.z) ∈ s.val)
    (s.property.2.2 b)

theorem assignX (b : Bool) (x : Input H Q) :
    {p | ¬(g.assign root b p).X x} = (g.survivor root ((b,Wing.x),x))ᶜ := by
  ext p
  rcases p with ⟨j,r⟩ | s
  · by_cases h : j = b
    · subst j
      simp [assign,survivor,asRole_x]
    · simp [assign,survivor,Role.X,h]
  · rfl

theorem assignY (b : Bool) (y : Input H Q) :
    {p | ¬(g.assign root b p).Y y} = (g.survivor root ((b,Wing.y),y))ᶜ := by
  ext p
  rcases p with ⟨j,r⟩ | s
  · by_cases h : j = b
    · subst j
      simp [assign,survivor,asRole_y]
    · simp [assign,survivor,Role.Y,h]
  · rfl

theorem assignZ (b : Bool) (z : Input H Q) :
    {p | ¬(g.assign root b p).Z z} = (g.survivor root ((b,Wing.z),z))ᶜ := by
  ext p
  rcases p with ⟨j,r⟩ | s
  · by_cases h : j = b
    · subst j
      simp [assign,survivor,asRole_z]
    · simp [assign,survivor,Role.Z,h]
  · rfl

variable [Fintype Q] [Fintype S] [Field K] {I : Player root Q → Type}
    [∀ p, Fintype (I p)] {d : Distribution S K I}

def localProtocol (b : Bool) (hp : Private (g.corrupt root) d)
    (hm : Products (g.corrupt root) d) :
    Role.Protocol (g.assign root b) S K (Vector K I) I :=
  protocol hp hm (g.assign root b)
    (fun x => by rw [assignX]; exact g.erased _ _)
    (fun y => by rw [assignY]; exact g.erased _ _)
    (fun z => by rw [assignZ]; exact g.erased _ _)

theorem lower {t : ℕ} (cuts : g.graph.Cuts t) (ht : 4 ≤ t)
    (hh : card H ≤ 640000000 * (t + 1)) (hq : card Q + 1 = 2^160)
    (hp : Private (g.corrupt root) d) (hm : Products (g.corrupt root) d) :
    2^(38*t - 122) * card S ≤ ∑ p, card (I p) := by
  classical
  exact policyBound cuts ht hh hq (g.assign root false) (g.assign root true)
    (g.localProtocol root false hp hm) (g.localProtocol root true hp hm) 0

end Matching
end Strong23
