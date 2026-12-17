module
public import Coin13.Family
public import Coin13.Protocol

@[expose] public section

/-! Explicit rates for finite protocols under the fail-stop hypothesis. -/
namespace Coin13
open Filter Topology
noncomputable section

/-- The numerical bound at any positive round count that fits the two blocks. -/
theorem failStopRate {n m : ℕ} (fits : 2*m+3 ≤ n)
    {T : Fin n → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] {Msg : Type*}
    (P : Protocol (Fin n) T Msg) (hr : 1 ≤ P.r) {e δ : ℝ}
    (secure : P.Secure e δ) (hd : δ ≤ 1/8) :
    cStar * (P.r:ℝ) ^ (-(4:ℝ)/5) ≤ aStar ^ m + 8 * (4 * e + ((P.r:ℝ) + 1) * δ) :=
  (secure.toSystem ⟨0, by omega⟩).explicitRate hr hd (layout fits)

namespace Prefactor

def hasProtocol (n : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), (P.r:ℝ) = rounds n ∧ P.Secure e δ

/-- The inverse-round prefactor on the sequence of Corollary 5.
The premise quantifies over every observable fail-stop rule, without a time bound. -/
theorem protocolExponential (F η δ : ℕ → ℝ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hd : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ 1/8)
    (small : Tendsto (fun n => rounds n * (4 * η n + (rounds n + 1) * δ n)) atTop (𝓝 0))
    (protocols : ∀ᶠ n in atTop, hasProtocol n (F n / rounds n + η n) (δ n)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  have systems : ∀ᶠ n in atTop, admits n (4 * F n / rounds n +
      (4 * η n + (rounds n + 1) * δ n)) := by
    filter_upwards [protocols, hd, eventually_ge_atTop 5] with n hp hδ hn
    obtain ⟨T, Msg, inst, ne, P, hr, hs⟩ := hp
    let i : Fin n := ⟨0, by omega⟩
    refine ⟨T, inst, ne, hs.toSystem i, hr, hδ.2, ?_⟩
    change 4 * (F n / rounds n + η n) + ((P.r:ℝ) + 1) * δ n ≤ _
    rw [hr]
    exact le_of_eq (by ring)
  have nonneg : ∀ᶠ n in atTop, 0 ≤ 4 * η n + (rounds n + 1) * δ n := by
    filter_upwards [hη, hd] with n h1 h2
    have := h2.1
    have hr : 0 < rounds n := by unfold rounds; positivity
    positivity
  have h := exponential (fun n => 4 * F n) _ nonneg small systems
  filter_upwards [h] with n h1
  linarith only [h1]

end Prefactor
end
end Coin13
