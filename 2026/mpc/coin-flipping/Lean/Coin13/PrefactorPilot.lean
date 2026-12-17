module
public import Coin13.Pilot

@[expose] public section

/-! Two selected runs and a uniform fixed-cutoff agreement test suffice
for the exponential lower bound. -/
namespace Coin13.Reduction
open Prefactor Operational Threshold Filter
noncomputable section

def selected {n : ℕ} {T : Fin n → Type} [∀ i, Fintype (T i)] {Msg : Type}
    (P : Protocol (Fin n) T Msg) (L : List (Exp (Fin n) T)) (N : ℕ) (e δ : ℝ) : Prop :=
  Nonempty (Pilot (tests P L N) e) ∧
    Fintype.card (Checks n L.length P.r) * E (disagreements P L) ≤ δ

def selectedAt (l n : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), (P.r:ℝ) = rounds n ∧
    ∀ hn : 5 ≤ n, selected P
      (P.effExps (layout (fits hn)) (qfloor (8/5) (precision l P.r)) 2 5 (Nat.sqrt P.r+1))
      (effGrid (labels n) 5 (Nat.sqrt P.r+1) (precision l P.r)) e δ

theorem exponential (F η δ : ℕ → ℝ) (hη : negligible η) (hd : negligible δ)
    (family : ∀ᶠ l : ℕ in atTop,
      selectedAt l (Nat.log 2 l) (F (Nat.log 2 l) / rounds (Nat.log 2 l) + η l + 1/((l:ℝ)+1)^3) (δ l)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  apply Threshold.exponential F η δ hη hd
  filter_upwards [family] with l hl
  obtain ⟨T,Msg,ft,ne,P,hP,h⟩ := hl
  refine ⟨T,Msg,ft,ne,P,hP,?_⟩
  intro hn
  obtain ⟨⟨pilot⟩,hagree⟩ := h hn
  exact secure P pilot hagree

theorem logarithmic {α : ℝ} (hα : 2 < α) :
    ∃ j b : ℕ, 1 < Budget.ord j ∧ Budget.ord j < 2 ∧ 3 ≤ b ∧ α ≤ b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 3 ≤ n →
      R ^ α ≤ (2:ℝ)^n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r:ℝ) = R →
        ∀ L : ℕ, 0 < L → ∀ e δ : ℝ, ∀ fit : 2 * Budget.size n P.r b + 3 ≤ n,
        selected P (P.effExps (layout fit) (qfloor (Budget.ord j) L) 1 2 (Nat.sqrt P.r+1))
          (effGrid (Budget.size n P.r b) 2 (Nat.sqrt P.r+1) L) e δ →
        c * R ^ (-1 + (1-Budget.ord j/2)) ≤ 4 * e + (R + 1) * δ + (1/L)/2 := by
  obtain ⟨j,b,hp,hp',hb,hαb,c,hc,h⟩ := Threshold.logarithmic hα
  refine ⟨j,b,hp,hp',hb,hαb,c,hc,?_⟩
  filter_upwards [h] with R hR
  intro n hn hnr T ft ne Msg P hP L hL e δ fit hs
  obtain ⟨⟨pilot⟩,hagree⟩ := hs
  exact hR n hn hnr T ft ne Msg P hP L hL e δ fit (secure P pilot hagree)

end
end Coin13.Reduction
