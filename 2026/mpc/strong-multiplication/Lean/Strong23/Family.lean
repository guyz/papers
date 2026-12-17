module
public import Strong23.Expand
public import Strong23.Result

/-! An explicit infinite family, indexed by the side length of the torus.
All finite fields and all packing lengths use exactly the same access policy. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

namespace Family
open Expand

def origin (L : ℕ) : Vertex (Edge L) := (false,0)
abbrev People (L q : ℕ) := Matching.Player (origin L) (Fin q)
def adversary (L q : ℕ) : Set (People L q) → Prop := (matching L).corrupt (origin L)

variable (L : ℕ) [NeZero L] {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem alphabetCard (hq : q + 1 = 2^160) : card (Fin q) + 1 = 2^160 := by
  rw [card_fin, hq]

theorem playerCount (hq : q + 1 = 2^160) :
    256 * L^2 ≤ card (People L q) ∧ card (People L q) ≤ 256 * L^2 * (2^160)^12 + 39 := by
  have h := Matching.playerBounds (Q := Fin q) (origin L)
  rw [edgeCard, alphabetCard hq, ← mul_assoc, show (4:ℕ) * 64 = 256 by decide] at h
  exact h

theorem maximalCount (hq : q + 1 = 2^160) :
    Nat.card (MaximalSets (adversary L q)) = 6 * (2^160)^(256 * L^2) := by
  have h := (matching L).maximalCount (Q := Fin q) (origin L)
  rw [edgeCard, alphabetCard hq, ← mul_assoc, show (4:ℕ) * 64 = 256 by decide] at h
  rw [Nat.card_eq_fintype_card]
  exact h

theorem smallEnough : card (Edge L) ≤ 640000000 * (L^2 / 10000000 + 1) := by
  rw [edgeCard]
  omega

theorem explicitSeparation (hq : q + 1 = 2^160) (h : 40000000 ≤ L^2) :
    Separates (People L q) (adversary L q) :=
  (matching L).finiteSeparation (origin L) (partitions L) (cuts L)
    (by omega) (smallEnough L) (alphabetCard hq)

omit [NeZero q] in
theorem finiteLower (hq : q + 1 = 2^160) (h : 40000000 ≤ L^2)
    (K S : Type) [Field K] [Fintype S] (I : People L q → Type) [∀ p, Fintype (I p)]
    (d : Distribution S K I) (hp : Private (adversary L q) d) (hm : Products (adversary L q) d) :
    2^(38 * (L^2 / 10000000) - 122) * card S ≤ ∑ p, card (I p) :=
  (matching L).lower (origin L) (cuts L) (by omega) (smallEnough L) (alphabetCard hq) hp hm

end Family

/-- The size threshold is arbitrary. The family is independent of both
the field used for ordinary sharing and the field used for multiplication. -/
theorem exponentialSeparation (m : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (A : Set P → Prop), m ≤ card P ∧ Separates P A := by
  let L := m + 10000
  have hl : 10000 ≤ L := by unfold L; omega
  have hn : 0 < L := by omega
  have : NeZero L := ⟨hn.ne'⟩
  have hh : 40000000 ≤ L^2 := by nlinarith
  have hm : m ≤ 256 * L^2 := by unfold L; nlinarith
  obtain ⟨q,hq⟩ : ∃ q : ℕ, q + 1 = 2^160 := ⟨2^160 - 1, by decide⟩
  have : NeZero q := ⟨by omega⟩
  exact ⟨Family.People L q, inferInstance, Family.adversary L q,
    hm.trans (Family.playerCount L hq).1,Family.explicitSeparation L hq hh⟩

end Strong23
