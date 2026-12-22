module
public import Adaptive.Security
public import Adaptive.Parameters

/-!
The simulator checks only the prefix available at a disclosure.
The charges in the counting argument, which are allowed to look
ahead, are absent from the online output function.
-/
@[expose] public section
noncomputable section

namespace CRTActive.Replay.System
open Finset

variable {Ω V W : Type} {n t lam : ℕ} [Fintype Ω]

/-- Forget internal records or apply a statistical environment's final
postprocessing. -/
theorem project {f h : Ω → V} (bound : TV lam f h) (out : V → W) :
    TV lam (out ∘ f) (out ∘ h) := by
  intro test inst
  exact bound (test ∘ out)

theorem weaken {f h : Ω → V} (bound : TV (lam+1) f h) : TV lam f h := by
  intro test inst
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ lam))).trans (bound test)

variable (g : System n Ω V)

/-- An internal failure can cause the remaining responses to follow any
total fallback rule. An actual ideal execution chooses the legal abort
or post-delivery behavior. -/
def online (t : ℕ) (alarm : ℕ → Point n Ω → Bool)
    (failure : Ω → Joint n t V) (w : Ω) : Joint n t V :=
  fun j => if (List.range (j.val+1)).any (fun i => alarm i (g.pos w i))
    then failure w j else g.observation w j.val

omit [Fintype Ω] in
theorem onlineEq (alarm : ℕ → Point n Ω → Bool) (failure : Ω → Joint n t V)
    (sound : ∀ k ≤ t, ∀ a, g.atCut k a → g.honest a → alarm k a = false)
    (cert : g.Local t) :
    g.totalSim t (g.online t alarm failure) = g.online t alarm failure := by
  classical
  funext w
  unfold totalSim
  split
  · rename_i h
    funext j
    have ok : (List.range (j.val+1)).any (fun i => alarm i (g.pos w i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,hi,raised⟩ := List.any_eq_true.mp yes
      have hi' := List.mem_range.mp hi
      have le : i ≤ t := by have := j.isLt; omega
      have safe : g.safe w i := fun r hr => h r (by omega)
      have atI := g.reached cert le w safe
      exact Bool.false_ne_true ((sound i le _ atI (h i (by omega))).symm.trans raised)
    simp only [online,ok,Bool.false_eq_true,↓reduceIte,simulated]
  · rfl

end CRTActive.Replay.System

namespace CRTActive.Protocol.Experiment
open Replay

variable {γ δ Rest Q A W : Type} {d : Sizes δ} {s D t : ℕ}
variable [DecidableEq γ] [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]
variable {e : Experiment γ Rest Q A d D s}

/-- Full-parameter bound in the finite observation model, with a causal
alarm, projection to the joint output, and fixed adversarial coins. -/
theorem adaptive {lam N g p : ℕ}
    (h : e.Schedule t) (ht : 2*t < d.n) (hn : 2 ≤ d.n)
    (hD : D ≤ N) (total : d.inputs + g ≤ N)
    (ng : Fintype.card γ ≤ g ⌈/⌉ (d.n-t))
    (np : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s)
    (hs : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40)
    (hp : 2^s < p) (hB : d.B = Nat.clog 2 p+s+d.n*Nat.clog 2 (d.n+1))
    (alarm : ℕ → Point d.n (Space γ Rest d) → Bool)
    (sound : ∀ k ≤ t, ∀ a, e.game.system.atCut k a → e.game.system.honest a → alarm k a = false)
    (failure : Space γ Rest d → joint d Q A t) (out : joint d Q A t → W) :
    System.TV lam (out ∘ e.game.system.online t alarm failure) (out ∘ e.game.system.real t) := by
  have b := distance (lam := lam) h ht hn hD total ng np
    (Nat.le_pow_clog (by decide : 1 < 2) (N+2)) hs.ge
    (hB.symm ▸ parameterSlackPrime hn hp) (e.game.system.online t alarm failure)
  rw [System.onlineEq _ alarm failure sound (singleStep h)] at b
  exact System.project (System.weaken b) out

end CRTActive.Protocol.Experiment
