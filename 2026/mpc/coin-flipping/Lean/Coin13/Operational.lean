module
public import Coin13.Adversary
public import Coin13.LogRange
public import Coin13.Consequence

@[expose] public section

/-! The logarithmic range and exponential conclusion for interactive strategies. -/
namespace Coin13.Operational
open Filter Topology

theorem logarithmic {α : ℝ} (hα : 2 < α) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 3 ≤ n →
      R ^ α ≤ (2:ℝ)^n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r:ℝ) = R →
        ∀ e δ : ℝ, P.FailStopSecure e δ → c * R ^ (-1 + η) ≤ 4 * e + (R + 1) * δ := by
  obtain ⟨η,c,hη,hc,h⟩ := LogRange.logarithmic hα
  refine ⟨η,c,hη,hc,?_⟩
  filter_upwards [h] with R hr
  intro n hn hnr T ft ne Msg P hP e δ hS
  exact hr n hn hnr T ft ne Msg P hP e δ hS.secure

open Prefactor

/-- Existence of protocols against all static rushing suppression strategies. -/
def existsProtocol (n : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), (P.r:ℝ) = rounds n ∧ P.FailStopSecure e δ

theorem exponential (F η δ : ℕ → ℝ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hd : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ 1/8)
    (small : Tendsto (fun n => rounds n * (4 * η n + (rounds n + 1) * δ n)) atTop (𝓝 0))
    (protocols : ∀ᶠ n in atTop, existsProtocol n (F n / rounds n + η n) (δ n)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2:ℝ) ^ (2 * (n:ℝ) / 35) ≤ F n := by
  apply protocolExponential F η δ hη hd small
  filter_upwards [protocols] with n hp
  obtain ⟨T,Msg,ft,ne,P,hP,hs⟩ := hp
  exact ⟨T,Msg,ft,ne,P,hP,hs.secure⟩

end Coin13.Operational
