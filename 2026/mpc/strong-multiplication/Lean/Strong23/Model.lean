module
public import Strong23.Dealer
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Distributions of shares, privacy as equality of laws, and exact recombination
on the entire support. There is no linearity hypothesis on the dealer. -/
@[expose] public section
noncomputable section
namespace Strong23

abbrev Vector (F : Type) {P : Type} (I : P → Type) := ∀ p, I p → F
abbrev Distribution (S F : Type) {P : Type} (I : P → Type) :=
  (S → F) → PMF (Vector F I)

variable {P S F : Type} {I : P → Type} (A : Set P → Prop) (d : Distribution S F I)

def observe (E : Set P) (v : Vector F I) : ∀ p : E, I p.1 → F := fun p => v p.1

def Private : Prop :=
  ∀ E, A E → ∀ a b, (d a).map (observe E) = (d b).map (observe E)

def Recovers : Prop :=
  ∀ E, ¬ A E → ∃ read : (∀ p : E, I p.1 → F) → (S → F),
    ∀ a, ∀ u ∈ (d a).support, read (observe E u) = a

variable [Field F] [Fintype P] [Fintype S] [∀ p, Fintype (I p)]

def Products : Prop :=
  ∀ E, A E → ∃ c : ∀ p, I p → I p → F, (∀ p ∈ E, c p = 0) ∧
    ∀ a b, ∀ u ∈ (d a).support, ∀ v ∈ (d b).support,
      (∑ p, bil (u p) (v p) (c p)) = ∑ i, a i * b i

end Strong23
