module
public import Coin13.PrefactorPilot

@[expose] public section

/-! A single threshold list suffices in the explicit regime. The fit and
the bound on enumeration are consequences of the same hypothesis. -/
namespace Coin13.Reduction
open Filter Budget Operational Prefactor

theorem explicit :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 7 * Nat.log 2 r + 10 ≤ 2*n →
    2^labels (anchor r) ≤ r^2 ∧ ∃ fit : 2 * labels (anchor r) + 3 ≤ n,
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), P.r = r → ∀ e δ : ℝ, δ ≤ 1/8 →
        ∀ L : ℕ, 0 < L →
        selected P (P.effExps (layout fit) (qfloor (8/5) L) 2 5 (Nat.sqrt P.r+1))
          (effGrid (labels (anchor r)) 5 (Nat.sqrt P.r+1) L) e δ →
        cStar/16 * (r:ℝ)^(-(4:ℝ)/5) ≤ 4*e+((r:ℝ)+1)*δ+1/(2*L) := by
  filter_upwards [Threshold.explicit,eventually_ge_atTop 1] with r h hr
  intro n hn
  obtain ⟨fit,h2⟩ := (explicit_fit hn).resolve_right (by omega)
  refine ⟨h2,fit,?_⟩
  intro T ft ne Msg P hP e δ hd L hL hs
  obtain ⟨⟨pilot⟩,hagree⟩ := hs
  exact h n hn T ft ne Msg P hP e δ hd L hL fit (secure P pilot hagree)

end Coin13.Reduction
