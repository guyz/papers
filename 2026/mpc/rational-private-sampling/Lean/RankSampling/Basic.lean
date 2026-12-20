module
public import Mathlib
public section

/-! Nonnegative rank and mixtures over a linearly ordered field. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegative rank at most k. Zero summands are allowed. -/
def LowRank (P : I → J → K) (k : ℕ) : Prop :=
  ∃ (U : Fin k → I → K) (V : Fin k → J → K),
    (∀ t i, 0 ≤ U t i) ∧ (∀ t j, 0 ≤ V t j) ∧
    ∀ i j, P i j = ∑ t, U t i * V t j

def Probability {A : Type} [Fintype A] (p : A → K) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

variable [Fintype I] [Fintype J]

/-- A mixture of k normalized product laws. Zero weights are allowed. -/
def Mixture (P : I → J → K) (k : ℕ) : Prop :=
  ∃ (p : Fin k → K) (U : Fin k → I → K) (V : Fin k → J → K),
    Probability p ∧ (∀ t, Probability (U t)) ∧ (∀ t, Probability (V t)) ∧
    ∀ i j, P i j = ∑ t, p t * (U t i * V t j)

end RankSampling
