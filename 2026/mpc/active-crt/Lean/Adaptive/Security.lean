module
public import Adaptive.Release
public import Adaptive.Challenge

/-!
Finite fixed-input experiments. A query can stand for any tuple of
the prescribed messages or any deterministic postprocessing of them.
The comparison quantifies over the whole decision tree, including its
rushing branches. Checks are indexed by their place in the schedule.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Protocol
open Replay Distribution Checks Finset

variable {γ δ Rest Q A : Type} {d : Sizes δ} {s D t : ℕ}

structure Experiment (γ Rest Q A : Type) (d : Sizes δ) (D s : ℕ) where
  driver : Tree d.n Q A
  answer : SetOf d.n → Space γ Rest d → Q → A
  prepare : (k : ℕ) → SetOf d.n → SetOf d.n → Prefix d.n k Q A → Cut γ d
  calls : SetOf d.n → Fin (D+10) → Challenge.Call (Space γ Rest d) s
  passed : SetOf d.n → Fin (D+10) → Space γ Rest d → Prop

/-- Variables that a plan may have fixed when computing its offsets.
In particular they exclude all still mutable draws in the solving set. -/
def Cut.constants (f : Cut γ d) (w : Space γ Rest d) :=
  let v := (f.source w).2.1
  (w.1, v.gateCoins, v.padCoins, v.inputCoins)

/-- A query is readable if the *same expression* represents its answer
on both assignments, under field correctness only after release. An answer
can depend on prior replies through the query and the frozen schedule. -/
def Reads (f : Cut γ d) (w : Space γ Rest d) (left right : Space γ Rest d → A) : Prop :=
  ∃ emit : Rest × (View f.cfg × List (List ℤ)) → A,
    ∀ v, f.constants v = f.constants w →
      (f.coherent f.before v → left v = emit (f.source v)) ∧
      (f.coherent f.after v → right v = emit (f.target v))

variable [DecidableEq γ] [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]

theorem readAnswer {f : Cut γ d} {w : Space γ Rest d} {left right : Space γ Rest d → A}
    (h : f.OK w) (he : w ∉ Boxed.edge (rad d) Rest d.B)
    (hf : f.finished w) (hc : f.coherent f.before w) (hr : Reads f w left right) :
    right (f.forward w) = left w := by
  obtain ⟨emit,hr⟩ := hr
  have hv := f.view w h he
  have co : f.constants (f.forward w) = f.constants w := by
    let read := fun v : Rest × (View f.cfg × List (List ℤ)) =>
      (v.1, v.2.1.gateCoins, v.2.1.padCoins, v.2.1.inputCoins)
    exact congrArg read hv
  rw [(hr _ co).2 (f.releaseTarget h he hf hc), hv,(hr w rfl).1 hc]

namespace Experiment
variable (e : Experiment γ Rest Q A d D s)

def raw (T : SetOf d.n) (i : Fin (D+10)) := (e.calls T i).raw

def game : Game d.n (Space γ Rest d) Q A (Cut γ d) where
  driver := e.driver
  answer := e.answer
  plan := e.prepare
  forward f w := f.forward w
  backward f w := f.backward w
  faults T := RawCall.falseAcceptance (e.raw T) (e.passed T)
  edge := Boxed.edge (rad d) Rest d.B

abbrev joint (d : Sizes δ) (Q A : Type) (t : ℕ) := System.Joint d.n t (List (Q × A))

/-- The schedule supplies three facts. A passing vote has honest
openings, completed checks entail the stage bounds and preliminary
equations, and a query reads the specified slots. -/
structure Schedule (t : ℕ) : Prop where
  checks : ∀ T, Challenge.Call.Run (e.calls T) (e.passed T)
  valid : ∀ k T U w, k ≤ t → disclosed (e.game.run T w) k = T →
    U = (if k < t then disclosed (e.game.run T w) (k+1) else univ) →
    (∀ i, e.passed T i w → (e.raw T i).correct w) →
    let f := e.game.frozen k T U T w
    f.OK w ∧ f.finished w ∧ f.coherent f.before w
  slots : ∀ k T U w, k ≤ t → disclosed (e.game.run T w) k = T →
    U = (if k < t then disclosed (e.game.run T w) (k+1) else univ) →
    (∀ i, e.passed T i w → (e.raw T i).correct w) →
    ∀ q, Tree.visited (e.game.run T w) k q →
      Reads (e.game.frozen k T U T w) w (fun v => e.answer T v q) (fun v => e.answer U v q)

variable {e}
theorem checked {k : ℕ} {T U : SetOf d.n} {w : Space γ Rest d}
    (h : e.game.legal t k T U w) : ∀ i, e.passed T i w → (e.raw T i).correct w := by
  classical
  intro i hp
  by_contra bad
  exact h.2.2.1 (mem_filter.mpr ⟨mem_univ _,i,hp,bad⟩)

theorem singleStep (h : e.Schedule t) : e.game.system.Local t := by
  apply e.game.localOfPlan
  · intro k T U w cut q seen
    obtain ⟨h₁,h₂,h₃⟩ := h.valid k T U w cut.1 cut.2.1 cut.2.2.2.2 (checked cut)
    exact readAnswer h₁ cut.2.2.2.1 h₂ h₃ (h.slots k T U w cut.1 cut.2.1 cut.2.2.2.2 (checked cut) q seen)
  · intro k T U w cut
    exact Cut.invert _ w (h.valid k T U w cut.1 cut.2.1 cut.2.2.2.2 (checked cut)).1
      cut.2.2.2.1

theorem distance {lam N g c : ℕ}
    (h : e.Schedule t) (ht : 2*t < d.n) (hn : 2 ≤ d.n)
    (hD : D ≤ N) (total : d.inputs + g ≤ N)
    (ng : Fintype.card γ ≤ g ⌈/⌉ (d.n-t))
    (np : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s)
    (hc : N+2 ≤ 2^c) (hs : lam + 2*d.n + 2*c + 40 ≤ s) (hB : 2*s+2*d.n ≤ d.B)
    (fallback : Space γ Rest d → joint d Q A t) :
    System.TV (lam+1) (e.game.system.totalSim t fallback) (e.game.system.real t) := by
  apply System.security (singleStep h) (by omega) hn hD hc hs hB
    (fun T i => (e.raw T i).toTrial) _ _ fallback
  · intro T
    exact Challenge.Call.cover (e.calls T) (h.checks T)
  · exact Boxed.edgeBound (Slots.radius_pos d.hr d.hl d.level)
      (Slots.radius_dvd _ _ _) (Slots.count_le ng np ht (by omega) total)

end Experiment
end CRTActive.Protocol
