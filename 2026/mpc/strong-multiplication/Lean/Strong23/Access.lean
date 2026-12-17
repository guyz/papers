module
public import Strong23.Players

/-! The exact erasure family. Its maximal sets are indexed without repetitions
by a prime, a group and a full input. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

def Downward {P : Type} (A : Set P → Prop) : Prop :=
  ∀ E, A E → ∀ D, D ⊆ E → A D

def Q3 {P : Type} (A : Set P → Prop) : Prop :=
  ∀ E, A E → ∀ D, A D → ∀ T, A T → ∃ p, p ∉ E ∧ p ∉ D ∧ p ∉ T

abbrev MaximalSets {P : Type} (A : Set P → Prop) :=
  { E : Set P // A E ∧ ∀ D, A D → E ⊆ D → D = E }

namespace Matching
variable {H Q : Type} [DecidableEq H] [DecidableEq Q] (g : Matching H) (root : Vertex H)

def survivor (t : Index H Q) : Set (Player root Q) := {p | match p with
  | .inl ⟨b,r⟩ => b = t.1.1 ∧ g.sees r t.1.2 t.2
  | .inr s => t.1 ∈ s.val}

def corrupt (E : Set (Player root Q)) : Prop :=
  ∃ t, ∀ p ∈ E, p ∉ g.survivor root t

theorem downward : Downward (g.corrupt (Q := Q) root) := by
  rintro E ⟨t,ht⟩ D h
  exact ⟨t, fun p hp => ht p (h hp)⟩

theorem erased (t : Index H Q) : g.corrupt root (g.survivor root t)ᶜ :=
  ⟨t,fun _ h => h⟩

theorem qualifies (E : Set (Player root Q)) :
    ¬g.corrupt root E ↔ ∀ t, ∃ p ∈ E, p ∈ g.survivor root t := by
  unfold corrupt
  push Not
  rfl

variable [Fintype H]

theorem intersect (a b c : Index H Q) :
    ∃ p, p ∈ g.survivor root a ∧ p ∈ g.survivor root b ∧ p ∈ g.survivor root c := by
  by_cases h : ∃ j, AllThree {a.1,b.1,c.1} j
  · obtain ⟨j,hj⟩ := h
    obtain ⟨ea,eb,ec,ba,ca,cb⟩ := exceptional _ _ _ j hj
    let u (i : Wing) := if i = a.1.2 then a.2 else if i = b.1.2 then b.2 else c.2
    obtain ⟨v,hv⟩ := g.violation (J := Prime j) root u
    let r : Record root (Prime j) Q := ⟨(v,g.around v u),hv⟩
    refine ⟨.inl ⟨j,r⟩, ⟨ea.symm,?_⟩, ⟨eb.symm,?_⟩, ⟨ec.symm,?_⟩⟩ <;>
      simp [sees, r, around, u, ba, ca, cb]
  · let s : Extra := ⟨{a.1,b.1,c.1},by
      refine ⟨by simp,?_,not_exists.mp h⟩
      have e := Finset.card_insert_le a.1 {b.1,c.1}
      have f := Finset.card_insert_le b.1 {c.1}
      rw [Finset.card_singleton] at f
      omega⟩
    exact ⟨.inr s, show a.1 ∈ s.val by simp [s],
      show b.1 ∈ s.val by simp [s], show c.1 ∈ s.val by simp [s]⟩

theorem q3 : Q3 (g.corrupt (Q := Q) root) := by
  rintro E ⟨a,ha⟩ D ⟨b,hb⟩ T ⟨c,hc⟩
  obtain ⟨p,pa,pb,pc⟩ := g.intersect root a b c
  exact ⟨p,fun h => ha p h pa,fun h => hb p h pb,fun h => hc p h pc⟩

variable [Nonempty Q]

omit [Fintype H] in
theorem antichain (a b : Index H Q) (h : g.survivor root a ⊆ g.survivor root b) :
    a = b := by
  rcases a with ⟨⟨j,i⟩,x⟩
  rcases b with ⟨t,y⟩
  let extra : Extra := ⟨{(j,i)},singletonAllowed (j,i)⟩
  have he : t ∈ extra.val := h (show Sum.inr extra ∈ g.survivor root ((j,i),x) from
    Finset.mem_singleton_self _)
  have ht : t = (j,i) := Finset.mem_singleton.mp he
  subst t
  suffices x = y by rw [this]
  funext k
  obtain ⟨r,e,d⟩ := flexible (root := root) (J := Prime j) (false,k) i (x k)
  have hx : g.sees r i x := by
    rw [sees,e,d]
    rfl
  have hy : j = j ∧ g.sees r i y := h
    (show Sum.inl ⟨j,r⟩ ∈ g.survivor root ((j,i),x) from ⟨rfl,hx⟩)
  have hy' := hy.2
  rw [sees,e,d] at hy'
  exact hy'.symm

omit [Fintype H] in
theorem complement_order (a b : Index H Q)
    (h : (g.survivor root a)ᶜ ⊆ (g.survivor root b)ᶜ) : a = b :=
  (g.antichain root b a (fun _ hp => by_contra fun hn => h hn hp)).symm

def maximal (t : Index H Q) : MaximalSets (g.corrupt (Q := Q) root) :=
  ⟨(g.survivor root t)ᶜ, g.erased root t, by
    rintro E ⟨t',ht'⟩ h
    have ht : E ⊆ (g.survivor root t')ᶜ := fun p hp => ht' p hp
    have e := g.complement_order root t t' (h.trans ht)
    exact Set.Subset.antisymm (e.symm ▸ ht) h⟩

omit [Fintype H] in
theorem maximalBijective : Function.Bijective (g.maximal (Q := Q) root) := by
  constructor
  · intro a b e
    exact g.complement_order root a b (le_of_eq (congrArg Subtype.val e))
  · rintro ⟨E,⟨t,ht⟩,h⟩
    exact ⟨t,Subtype.ext (h _ (g.erased root t) (fun p hp => ht p hp))⟩

theorem maximalCount [Fintype Q] :
    card (MaximalSets (g.corrupt (Q := Q) root)) = 6 * (card Q + 1)^(4 * card H) := by
  rw [← card_congr (Equiv.ofBijective _ (g.maximalBijective (Q := Q) root)),indexCard]

end Matching
end Strong23
