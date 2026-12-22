module

public import Adaptive.Replay

@[expose] public section
noncomputable section
open Finset
namespace CRTActive.Replay

variable {n t : ℕ} {Ω V : Type} [Fintype Ω]

namespace System
variable (g : System n Ω V)

/- Reference charges, indexed by the actual corruption set and the
number of disclosures already answered. -/
open scoped Classical in
def charge (t : ℕ) (bad : Finset (Fin n) → Finset Ω) : Finset Ω :=
  (range (t+1)).biUnion fun k =>
    (univ : Finset (Finset (Fin n))).biUnion fun T =>
      univ.filter fun w => g.safe w k ∧ (g.pos w k).1 = T ∧ (g.pos w k).2 ∈ bad T

theorem clean {w : Ω} (ht : w ∉ g.charge t g.faults)
    (hb : w ∉ g.charge t (fun _ => g.edge)) :
    g.safe w (t+1) := by
  classical
  have main (k : ℕ) (hk : k ≤ t+1) : g.safe w k := by
    induction k with
    | zero => exact fun j hj => by omega
    | succ k ih =>
      have prev := ih (by omega)
      intro j hj
      rcases eq_or_ne j k with rfl | hj'
      · have mem (bad : Finset (Fin n) → Finset Ω)
            (h : (g.pos w j).2 ∈ bad (g.pos w j).1) : w ∈ g.charge t bad :=
          mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
            mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨mem_univ _,prev,rfl,h⟩⟩⟩
        exact ⟨fun h => ht (mem g.faults h), fun h => hb (mem (fun _ => g.edge) h)⟩
      · exact prev j (by omega)
  exact main _ le_rfl

theorem countCharge (cert : g.Local t) (bad : Finset (Fin n) → Finset Ω) (a z : ℕ)
    (hbad : ∀ T, a * (bad T).card ≤ z) :
    a * (g.charge t bad).card ≤ 2^n * (t+1) * z := by
  classical
  let slice (k : ℕ) (T : Finset (Fin n)) :=
    univ.filter fun w => g.safe w k ∧ (g.pos w k).1 = T ∧ (g.pos w k).2 ∈ bad T
  have one (k : ℕ) (hk : k ∈ range (t+1)) (T : Finset (Fin n)) :
      (slice k T).card ≤ (bad T).card := by
    apply card_le_card_of_injOn (fun x => (g.pos x k).2)
    · exact fun _ h => (mem_filter.mp h).2.2.2
    · intro x hx y hy eq
      obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hx).2
      obtain ⟨h₃,h₄,_⟩ := (mem_filter.mp hy).2
      exact g.posInj cert (Nat.le_of_lt_succ (mem_range.mp hk)) h₁ h₃
        (Prod.ext (h₂.trans h₄.symm) eq)
  have byStage (k : ℕ) (hk : k ∈ range (t+1)) :
      a * (univ.biUnion (slice k)).card ≤ 2^n * z := by
    refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _T : Finset (Fin n), z := sum_le_sum fun i _ =>
        (Nat.mul_le_mul_left _ (one k hk i)).trans (hbad i)
      _ = _ := by simp
  unfold charge
  refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum byStage) ?_
  simp only [sum_const, card_range, smul_eq_mul]
  apply le_of_eq
  ring

/-- Failure responses are arbitrary within the allowed ideal interface.
The game returns the actual online transcript whenever no cut failed. -/
abbrev Joint (n t : ℕ) (V : Type) := Fin (t+1) → Segment n V

def simulated (t : ℕ) (w : Ω) : Joint n t V :=
  fun j => g.observation w j.val

def real (t : ℕ) (w : Ω) : Joint n t V :=
  fun j => g.ref univ w j.val

open scoped Classical in
def totalSim (t : ℕ) (fallback : Ω → Joint n t V) (w : Ω) : Joint n t V :=
  if g.safe w (t+1) then g.simulated t w else fallback w

/-- Test distance multiplied by the size of the common uniform tape space.
This form avoids division, including for empty types. -/
def TV (lam : ℕ) {W : Type} (f h : Ω → W) : Prop :=
  ∀ (test : W → Prop) [DecidablePred test],
    let a := (univ.filter fun w => test (f w)).card
    let b := (univ.filter fun w => test (h w)).card
    2^lam * ((a-b)+(b-a)) ≤ Fintype.card Ω

theorem distance (cert : g.Local t) (fallback : Ω → Joint n t V) (lam : ℕ)
    (budget : 2^lam * ((g.charge t g.faults).card +
      (g.charge t (fun _ => g.edge)).card) ≤ Fintype.card Ω) :
    TV lam (g.totalSim t fallback) (g.real t) := by
  classical
  intro test inst
  let bad := (g.charge t g.faults) ∪ (g.charge t (fun _ => g.edge))
  have ok (w : Ω) (hw : w ∈ badᶜ) : g.safe w (t+1) :=
    g.clean (fun h => mem_compl.mp hw (mem_union_left _ h))
      (fun h => mem_compl.mp hw (mem_union_right _ h))
  have sc := tapeComparison badᶜ (g.totalSim t fallback) (g.real t)
    (g.complete t) (g.decode t)
    (fun w hw => g.recover cert w (ok w hw))
    (fun w hw => by
      rw [totalSim, ite_eq_left (ok w hw)]
      exact funext fun j => g.matchRun cert w (ok w hw) j.val (Nat.le_of_lt_succ j.isLt)) test
  have hc : (badᶜ).card + bad.card = Fintype.card Ω := by
    rw [card_compl, Nat.sub_add_cancel (card_le_univ _)]
  have less : bad.card ≤ _ := card_union_le _ _
  apply le_trans _ budget
  apply Nat.mul_le_mul_left
  apply le_trans _ less
  dsimp only at sc ⊢
  omega

end System
end CRTActive.Replay
