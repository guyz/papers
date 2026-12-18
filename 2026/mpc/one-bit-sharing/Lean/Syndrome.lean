import Mathlib

namespace Syndrome

/-- Extension along coordinate retractions preserves a zero sum and is a right
inverse to restriction. Each index represents one table scope. -/
theorem lift_zero {X Y I : Type} [Fintype I] (U V : I → Type)
    {K : Type} [AddCommMonoid K] (pr : ∀ i, X → U i) (ps : ∀ i, Y → V i)
    (retract : X → Y) (inc : ∀ i, V i → U i) (r : ∀ i, U i → V i)
    (sect : ∀ i v, r i (inc i v) = v)
    (comm : ∀ i x, r i (pr i x) = ps i (retract x))
    (f : ∀ i, V i → K) (zero : ∀ y, ∑ i, f i (ps i y) = 0) :
    ∃ g : ∀ i, U i → K,
      (∀ x, ∑ i, g i (pr i x) = 0) ∧ ∀ i v, g i (inc i v) = f i v := by
  refine ⟨fun i u => f i (r i u), ?_, ?_⟩
  · intro x
    simpa only [comm] using zero (retract x)
  · intro i v
    simp only [sect]

/-- The same missing support is recovered at every visible row. -/
theorem common {I J : Type} (H : Set I → J) (T : J → Set I → Set I)
    (valid : Set I → Prop)
    (uniq : ∀ X, valid X → Set.InjOn H {D | Disjoint X D})
    (solve : ∀ X D, valid X → Disjoint X D →
      Disjoint X (T (H D) X) ∧ H (T (H D) X) = H D)
    (F X : Set I) (ok : valid X) (vis : X ⊆ F) : T (H Fᶜ) X = Fᶜ := by
  have dis : Disjoint X Fᶜ := Set.disjoint_left.mpr fun _ hx hn => hn (vis hx)
  obtain ⟨h₁,h₂⟩ := solve X Fᶜ ok dis
  exact uniq X ok h₁ dis h₂

def active {I : Type} (A : Set I → Prop) (D : Set I) :=
  ∀ X, A X → ¬ Disjoint X D

theorem suppress {I : Type} (A : Set I → Prop) (X D : Set I)
    (pos : A X) (dis : Disjoint X D) : ¬ active A D :=
  fun h => h X pos dis

theorem missing {I : Type} (A : Set I → Prop) (F : Set I)
    (forbid : ∀ X, A X → ¬ X ⊆ F) : active A Fᶜ := by
  intro X pos dis
  apply forbid X pos
  intro i hx
  by_contra hn
  exact Set.disjoint_left.mp dis hx hn

/-- The test can inspect the whole view, with the same masked bit reused. -/
theorem privacy {Z V : Type} [Fintype Z] (p : Z → Bool → ℝ)
    (fair : ∀ z, p z false = p z true) (view : Z → Bool → V)
    (test : V → ℝ) (s t : Bool) :
    ∑ z, ∑ b : Bool, p z b * test (view z (xor s b)) =
    ∑ z, ∑ b : Bool, p z b * test (view z (xor t b)) := by
  apply Finset.sum_congr rfl
  intro z _
  cases s <;> cases t <;> simp [fair z, add_comm]

def entropyTest (d a w : ℕ) : Prop := 2^w * a^a * (d-a)^(d-a) < d^d
def endTest (d a w r s : ℕ) : Prop :=
  (7*(s+r))^d * (7*s-2*r)^w * s^a < (9*s)^(d+w) * r^a

theorem prices :
    (entropyTest 22 4 15 ∧ endTest 22 4 15 2 7 ∧ endTest 22 4 15 11 25) ∧
    (entropyTest 53 11 39 ∧ endTest 53 11 39 11 25 ∧ endTest 53 11 39 1 2) ∧
    (entropyTest 29 7 23 ∧ endTest 29 7 23 1 2 ∧ endTest 29 7 23 1 1) := by
  norm_num [entropyTest, endTest]

end Syndrome

#print axioms Syndrome.lift_zero
#print axioms Syndrome.common
#print axioms Syndrome.suppress
#print axioms Syndrome.missing
#print axioms Syndrome.privacy
#print axioms Syndrome.prices
