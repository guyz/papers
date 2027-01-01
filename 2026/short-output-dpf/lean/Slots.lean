import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

namespace Slots

section Coupling
variable {I J A B : Type}
variable (edge : I → A → B → Prop)

def LeftAt (i : I) (a : A) := ∃ b, edge i a b
def RightAt (i : I) (b : B) := ∃ a, edge i a b

theorem common (induced : ∀ i a b a' b' k, edge i a b → edge i a' b' →
    edge k a b' → a = a')
    (disjoint : ∀ i k a b, edge i a b → edge k a b → i = k)
    {i k : I} {a : A} {b : B} (e : edge k a b)
    (l : LeftAt edge i a) (r : RightAt edge i b) : i = k := by
  obtain ⟨b',h⟩ := l
  obtain ⟨a',g⟩ := r
  have eq := induced i a b' a' b k h g e
  subst a'
  exact disjoint i k a b g e

/-- A nonempty common reply can only be the targeted test.
The dummy uses disjoint masks and no common position. -/
theorem readout (left : J → Option A) (right : J → Option B)
    (f g : I → Option J)
    (lf : ∀ i j, f i = some j → ∃ a, left j = some a ∧ LeftAt edge i a)
    (rg : ∀ i j, g i = some j → ∃ b, right j = some b ∧ RightAt edge i b)
    (target : Option I)
    (positive : ∀ i, target = some i → ∃ j, f i = some j ∧ g i = some j)
    (joint : ∀ j a b, left j = some a → right j = some b →
      ∃ k, target = some k ∧ edge k a b)
    (induced : ∀ i a b a' b' k, edge i a b → edge i a' b' →
      edge k a b' → a = a')
    (disjoint : ∀ i k a b, edge i a b → edge k a b → i = k) (i : I) :
    (∃ j, f i = some j ∧ g i = some j) ↔ target = some i := by
  refine ⟨?_,positive i⟩
  rintro ⟨j,h,k⟩
  obtain ⟨a,ha,la⟩ := lf i j h
  obtain ⟨b,hb,rb⟩ := rg i j k
  obtain ⟨z,hz,e⟩ := joint j a b ha hb
  rwa [common edge induced disjoint e la rb]

/-- A replacement preserves the active mask and the name at designated spots. -/
theorem replace (x : J → Option A) (y z : J → Option B)
    (same : ∀ j, z j = none ↔ y j = none)
    (keep : ∀ j a b, x j = some a → y j = some b → z j = some b)
    (j : J) (a : A) (b : B) (l : x j = some a) (r : z j = some b) :
    y j = some b := by
  cases h : y j with
  | none =>
    have f := (same j).2 h
    rw [r] at f
    cases f
  | some v =>
    have f := keep j a v l h
    exact f.symm.trans r

end Coupling

inductive Role
  | exterior | neighbor | first | second
deriving DecidableEq

open Role

section Repair
variable {C : Type} [DecidableEq C]

/-- U and V are the desired colors of the two reserved vertices. -/
def paint (positive : Bool) (U V : C) (role : Role) (c : C) : C ⊕ Bool :=
  match role with
  | exterior => .inl c
  | first => if positive then .inl U else .inr false
  | second => if positive then .inl V else .inr true
  | neighbor => if positive then
      if c = U then .inr false else if c = V then .inr true else .inl c
    else .inl c

/-- Possible endpoints of a retained inequality in one repair region. -/
def allowed (positive : Bool) (r s : Role) : Prop :=
  match r,s with
  | first,second | second,first => positive = false
  | first,neighbor | second,neighbor | neighbor,first | neighbor,second => True
  | neighbor,neighbor | neighbor,exterior | exterior,neighbor | exterior,exterior => True
  | _,_ => False

theorem proper (p : Bool) (U V : C) (r s : Role) (a b : C)
    (adj : allowed p r s) (ne : a ≠ b) :
    paint p U V r a ≠ paint p U V s b := by
  cases r <;> cases s <;> cases p <;> simp_all [allowed,paint]
  all_goals split_ifs <;> simp_all
  all_goals exact Ne.symm (by assumption)

theorem inserted (p : Bool) (U V a b : C) :
    (paint p U V first a = Sum.inl U ↔ p = true) ∧
    (paint p U V second b = Sum.inl V ↔ p = true) := by
  cases p <;> simp [paint]

end Repair

section Privacy
variable {A B : Type} [Fintype A] [Fintype B]

theorem private_marginal (e : A ≃ B) (test : B → ℕ) :
    ∑ a, test (e a) = ∑ b, test b :=
  Equiv.sum_comp e test

end Privacy

end Slots

#print axioms Slots.common
#print axioms Slots.readout
#print axioms Slots.replace
#print axioms Slots.proper
#print axioms Slots.inserted
#print axioms Slots.private_marginal
