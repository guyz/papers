module
public import Adaptive.Count
public import Adaptive.Budget

@[expose] public section
noncomputable section
open Finset
namespace CRTActive

/-- A bad event counts both acceptance and an erroneous conclusion.
The trial may be skipped, repeated with a different reference set, or
rejected on a subset chosen after the seed becomes visible. -/
structure Trial (Ω : Type) [Fintype Ω] (s : ℕ) where
  bad : Finset Ω
  rate : 2^s * bad.card ≤ Fintype.card Ω

variable {n t D s N lam c B : ℕ} {Ω V : Type} [Fintype Ω]

def Trial.empty (Ω : Type) [Fintype Ω] (s : ℕ) : Trial Ω s := ⟨∅, by simp⟩

open scoped Classical in
def exceptional (tr : Fin (D+10) → Trial Ω s) : Finset Ω :=
  univ.biUnion fun i => (tr i).bad

theorem fixedBound (tr : Fin (D+10) → Trial Ω s) :
    2^s * (exceptional tr).card ≤ (D+10) * Fintype.card Ω := by
  classical
  unfold exceptional
  refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
  rw [Finset.mul_sum]
  exact (sum_le_sum fun i _ => (tr i).rate).trans (by simp)

namespace Replay.System
variable {g : System n Ω V}

theorem faultsBound (cert : g.Local t) (ht : t ≤ n)
    (tr : Finset (Fin n) → Fin (D+10) → Trial Ω s)
    (cover : ∀ T, g.faults T ⊆ exceptional (tr T)) :
    2^s * (g.charge t g.faults).card ≤
        2^n * (n+1) * (D+10)^2 * Fintype.card Ω := by
  have h := g.countCharge cert g.faults (2^s) ((D+10) * Fintype.card Ω)
    (fun T => (Nat.mul_le_mul_left _ (card_le_card (cover T))).trans (fixedBound (tr T)))
  refine h.trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by nlinarith)

theorem edgeBound (cert : g.Local t) (ht : t ≤ n) (hB : 2*n ≤ B)
    (small : 2^B * g.edge.card ≤ 2^13 * (N+s)^2 * (n+2) * Fintype.card Ω) :
    2^(B-2*n) * (g.charge t (fun _ => g.edge)).card ≤
        2^13 * (N+s)^2 * (n+2) * Fintype.card Ω := by
  have h := g.countCharge cert (fun _ => g.edge) (2^B) _ (fun _ => small)
  have k : 2^n * (t+1) ≤ 2^(2*n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ ht).trans (Nat.lt_two_pow_self (n := n)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*n) by positivity)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hB]
  exact h.trans (Nat.mul_le_mul_right _ k)

/-- The two charges account for the first failed recheck as well as a
failure when an opening is first accepted. The real run has no correction.
Fallback is unconstrained since its entire mass is charged. -/
theorem security (cert : g.Local t) (ht : t ≤ n) (hn : 2 ≤ n) (hD : D ≤ N)
    (hc : N+2 ≤ 2^c) (hs : lam + 2*n + 2*c + 40 ≤ s) (hB : 2*s+2*n ≤ B)
    (tr : Finset (Fin n) → Fin (D+10) → Trial Ω s)
    (cover : ∀ T, g.faults T ⊆ exceptional (tr T))
    (small : 2^B * g.edge.card ≤ 2^13 * (N+s)^2 * (n+2) * Fintype.card Ω)
    (fallback : Ω → Joint n t V) :
    TV (lam+1) (g.totalSim t fallback) (g.real t) := by
  apply g.distance cert
  exact adaptiveBudgetHalf hn hD hc hs (by omega : 2*s ≤ B-2*n)
    (faultsBound cert ht tr cover) (edgeBound cert ht (by omega) small)

end Replay.System
end CRTActive
