module
public import Adaptive.Interaction
public import Adaptive.Checks

/-!
# Committing the gates before reading the common challenge

In a reference execution the selected bits cannot influence replies
before a stage records a permanent anchor. The driver may continue to
interact after that point, including choosing new disclosures. Across
two tapes that differ only in these bits, each pair of slices therefore
either agrees in full before commitment or records the same anchor.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Interaction
open Replay Finset

variable {n t s : ℕ} {Ω H Q A W J I : Type} {b : Kernel n t Ω H Q A}

/-- J records all non-challenge randomness and I records the stage data
on which the gates depend. After commitment the remaining stage data
may still change. -/
structure Freeze (b : Kernel n t Ω H Q A) (J I : Type) (s : ℕ) where
  split : Ω ≃ J × (Fin s → Bool)
  anchor : H → Option I
  initial : anchor b.initial = none
  preserve : ∀ r h a q i, anchor h = some i → anchor (b.update r h a q) = some i
  unseen : ∀ T w v r h, (split w).1 = (split v).1 → anchor h = none →
    b.read T w r h = b.read T v r h

namespace Freeze
variable (f : Freeze b J I s)
variable {T r r' : SetOf n} {w v : Ω} {i : I} {h h' : H}

/-- A recorded anchor survives every elementary activation. -/
theorem onPath (path : b.Path T w r h r' h') (fixed : f.anchor h = some i) :
    f.anchor h' = some i := by
  induction path with
  | same => exact fixed
  | send r h q _ ih => exact ih (f.preserve _ _ _ _ _ fixed)
  | expose _ _ _ _ _ _ ih => exact ih fixed

theorem persistent (d : Outside n Q A W) {k l : ℕ} (le : k ≤ l)
    (fixed : f.anchor (b.slice T w d k).stage = some i) :
    f.anchor (b.slice T w d l).stage = some i :=
  f.onPath (b.between T w d le) fixed

/-- Up to commitment the entire cursor agrees, including its pending
driver. Afterwards only the anchor needs to agree. -/
def Coupled (c c' : Cursor n H Q A W) : Prop :=
  (c = c' ∧ f.anchor c.stage = none) ∨
    ∃ i, f.anchor c.stage = some i ∧ f.anchor c'.stage = some i

theorem skipCoupled (T : SetOf n) (same : (f.split w).1 = (f.split v).1)
    (d : Outside n Q A W) (r : SetOf n) (h : H) (blank : f.anchor h = none) :
    f.Coupled (b.skip T w r h d) (b.skip T v r h d) := by
  induction d generalizing r h with
  | stop => exact .inl ⟨rfl, blank⟩
  | ask a next ih =>
    cases a with
    | send q =>
      rw [Kernel.skip, Kernel.skip, f.unseen T w v r h same blank]
      let a := b.read T v r h
      let u := b.update r h a q
      cases e : f.anchor u with
      | none => exact ih (some a) r u e
      | some i =>
        exact .inr ⟨i, f.onPath (b.skipped T w r u (next (some a))).1 e,
          f.onPath (b.skipped T v r u (next (some a))).1 e⟩
    | expose j =>
      simp only [Kernel.skip]
      split
      · exact .inl ⟨rfl, blank⟩
      · exact ih none r h blank

theorem sliceCoupled (T : SetOf n) (same : (f.split w).1 = (f.split v).1)
    (d : Outside n Q A W) (k : ℕ) :
    f.Coupled (b.slice T w d k) (b.slice T v d k) := by
  induction k with
  | zero => exact f.skipCoupled T same d ∅ b.initial f.initial
  | succ k ih =>
    rcases ih with ⟨eq, blank⟩ | ⟨i, hw, hv⟩
    · rw [Kernel.slice, Kernel.slice, ← eq, Kernel.more, Kernel.more]
      split
      · exact .inl ⟨rfl, blank⟩
      · exact f.skipCoupled T same _ _ _ blank
    · exact .inr ⟨i, f.persistent d (Nat.le_succ k) hw, f.persistent d (Nat.le_succ k) hv⟩

/-- The decision to commit and the resulting anchor depend only on
the non-challenge tape, even for a driver that chooses disclosures
from prior replies. -/
theorem independent (T : SetOf n) (d : Outside n Q A W) (k : ℕ)
    (same : (f.split w).1 = (f.split v).1) :
    f.anchor (b.slice T w d k).stage = f.anchor (b.slice T v d k).stage := by
  rcases f.sliceCoupled T same d k with ⟨eq, _⟩ | ⟨_, hw, hv⟩
  · rw [eq]
  · exact hw.trans hv.symm

variable (d : Outside n Q A W) (gates : J → I → List Checks.Gate) (p : ℕ)

/-- One false gate passes the common sacrifice together with every
other gate in the list determined by the commitment. -/
def violation (T : SetOf n) (w : Ω) : Prop :=
  ∃ i, f.anchor (b.slice T w d t).stage = some i ∧
    (∃ g ∈ gates (f.split w).1 i, Checks.Incorrect p g) ∧
    ∀ g ∈ gates (f.split w).1 i, Checks.IdentityAt p g (Nat.ofBits (f.split w).2)

variable [Fintype Ω]
open scoped Classical in
def bad (T : SetOf n) : Finset Ω := univ.filter (f.violation d gates p T)

theorem mem_bad : w ∈ f.bad d gates p T ↔ f.violation d gates p T w := by
  classical
  simp [bad]

variable {p : ℕ} {q : ℕ → ℕ} {holders : Finset ℕ} {height : ℕ} {R L : ℤ}

/-- Every accepted list seen by a slice before the last disclosure
is sound off the same final bad set. -/
theorem correct {k : ℕ} (le : k ≤ t) (fixed : f.anchor (b.slice T w d k).stage = some i)
    (good : w ∉ f.bad d gates p T)
    (accepted : ∀ g ∈ gates (f.split w).1 i,
      Checks.IdentityAt p g (Nat.ofBits (f.split w).2)) :
    ∀ g ∈ gates (f.split w).1 i, (g.z : ZMod p) = (g.x : ZMod p) * (g.y : ZMod p) := by
  intro g hg
  by_contra wrong
  exact good ((f.mem_bad d gates p).mpr ⟨i, f.persistent d le fixed, ⟨g, hg, wrong⟩, accepted⟩)

variable [Fintype J] [Fact p.Prime]

/-- On each fiber of the outside randomness a single wrong gate
witnesses all the bad tapes. No union bound over gates is needed. -/
theorem rate (par : Checks.Parameters q holders n height p s R L) (T : SetOf n) :
    2^s * (f.bad d gates p T).card ≤ Fintype.card Ω := by
  classical
  apply Checks.sacrificeTrial par f.split
  intro w hw
  obtain ⟨i, ai, ⟨g, hg, wrong⟩, _⟩ := (f.mem_bad d gates p).mp hw
  refine ⟨g, wrong, ?_⟩
  intro x hx same
  obtain ⟨j, aj, _, accept⟩ := (f.mem_bad d gates p).mp hx
  have eq : j = i := Option.some.inj (aj.symm.trans ((f.independent T d t same).trans ai))
  subst j
  exact accept g (by rw [same]; exact hg)

def toTrial (par : Checks.Parameters q holders n height p s R L) (T : SetOf n) :
    Trial Ω s :=
  ⟨f.bad d gates p T, f.rate d gates par T⟩

end Freeze
end CRTActive.Interaction
