module
public import Adaptive.Rounds

/-!
# Common decision and retained records

An abort can precede the private preview. The only public decision
register is the status field of the round service. Once that field
is set, the service accepts notifications and reads but never sends
another order to the arithmetic engine.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Finset Protocol Network Signals Interaction
open Concrete (roster)
open HybridCalls (Frozen Packet Offer Projection BoundLeak)
open scoped Classical
variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

variable {S : Type}

def consistent (m : Spec.Session γ d t s S) :=
  ∀ a, ∃ v, m.step a (.send none) = (a,some v)

theorem peekReal : consistent c.realMachine := by
  intro a
  exact ⟨c.realView a.1 a.2,rfl⟩

variable [DecidableEq γ]

theorem peekIdeal : consistent c.idealMachine := by
  rintro ⟨v,m⟩
  refine ⟨c.simulatedView m,?_⟩
  change c.interpret v (c.propose m none) = _
  simp only [Spec.propose,Spec.update]
  have idle : Spec.issue m.state.stage m.state.stage = .idle := by
    cases m.state.stage with
    | released b de flag => cases flag <;> rfl
    | _ => rfl
  rw [idle]
  rfl

omit [DecidableEq γ] in
theorem retained (m : Spec.Session γ d t s S) (ok : consistent m) (king : Fin d.n)
    (b : Book γ d t s) (u : S) (out : Option (List ℤ)) (q : Action γ d)
    (done : b.status = .stopped out) :
    let result := ((protocol c king).wrap m).step (b,u) q
    result.1.1.status = .stopped out ∧ result.1.1.inbox = b.inbox ∧
    (∀ y, result.2 = .outcome y → y = out) := by
  obtain ⟨v,peek⟩ := ok u
  cases q with
  | inspect | advance | answer =>
    simp [Client.wrap,protocol,call,done,Driver.runState]
  | notify i =>
    by_cases e : i ∉ b.r ∧ b.r.card < t <;>
      simp [Client.wrap,protocol,call,notify,e,Driver.runState,done]
  | state i =>
    by_cases e : i ∈ b.r
    · cases ev : v.1 i <;>
        simp [Client.wrap,protocol,call,disclose,e,observe,peek,ev,Driver.runState,done]
    · simp [Client.wrap,protocol,call,disclose,e,Driver.runState,done]

omit [DecidableEq γ] in
theorem irrevocable (m : Spec.Session γ d t s S) (ok : consistent m) (king : Fin d.n)
    (u : Book γ d t s × S) (out : Option (List ℤ)) (qs : List (Action γ d))
    (done : u.1.status = .stopped out) :
    let final := qs.foldl (fun v q => (((protocol c king).wrap m).step v q).1) u
    final.1.status = .stopped out ∧ final.1.inbox = u.1.inbox := by
  induction qs generalizing u with
  | nil => exact ⟨done,rfl⟩
  | cons q qs ih =>
    have a := retained c m ok king u.1 u.2 out q done
    obtain ⟨e,f⟩ := ih _ a.1
    exact ⟨e,f.trans a.2.1⟩

theorem permanentAbort (king : Fin d.n) (u : Book γ d t s × Spec.Joint γ d t s)
    (qs : List (Action γ d)) (done : u.1.status = .stopped none) :
    (qs.foldl (fun v q => ((ideal c king).step v q).1) u).1.status = .stopped none :=
  (irrevocable c c.idealMachine (peekIdeal c) king u _ qs done).1

theorem permanentDelivery (king : Fin d.n) (u : Book γ d t s × Spec.Joint γ d t s)
    (qs : List (Action γ d)) (y : List ℤ) (done : u.1.status = .stopped (some y)) :
    (qs.foldl (fun v q => ((ideal c king).step v q).1) u).1.status = .stopped (some y) :=
  (irrevocable c c.idealMachine (peekIdeal c) king u _ qs done).1

theorem previewResult (x : Circuit.Wires) (v : Spec.Reference γ d t s) (b : Book γ d t s) :
    let out := ((c.registered x v.roster v.stage).record.delivery.getD none).map
      (Adapter.published c.code)
    (revealAnswer c b).runState c.idealStep (c.jointFor x v) =
      (c.jointFor x v, {b with status := .stopped out},Notice.outcome out) := by
  have peek : c.idealStep (c.jointFor x v) (.send none) =
      (c.jointFor x v,some (c.simulatedView (c.memoryFor x v))) := by
    obtain ⟨ans,h⟩ := peekIdeal c (c.jointFor x v)
    have eq : some (c.simulatedView (c.memoryFor x v)) = some ans := congrArg Prod.snd h
    exact h.trans (congrArg (Prod.mk _) eq.symm)
  simp only [revealAnswer,observe,Driver.runState,peek,c.decision_eq,stop]

end CRTActive.Hybrid.Wire
