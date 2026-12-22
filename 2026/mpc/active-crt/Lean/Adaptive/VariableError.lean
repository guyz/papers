module
public import Adaptive.Starts

/-!
# Statistical error chosen at activation

Each replacement has its own law of the prefix ending at the selected
session's first successful start. The security exponent is a function
of the input on that branch. A branch that never reaches the selected
start contributes zero. The other sessions may have influenced the input
and the decision to start by any preceding interaction.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay CRTActive.Composition Finset

variable {m : ℕ} {X Q A W : Type} {Ω S T : Fin m → Type}

def Context.cost (lam : X → ℕ) : Context X Q A W → ℝ
| .absent _ => 0
| .started x _ => 1 / (2:ℝ)^(lam x)

namespace Bank
variable (b : Bank m X Q A Ω S T)
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (lam : X → ℕ)

omit [∀ i, Nonempty (Ω i)] in
/-- Use the bound at the input selected by this particular context. -/
theorem variableContext (i : Fin m)
    (h : ∀ x (d : Driver Q A W),
      System.TV (lam x) ((b.ideal i).execute x d) ((b.real i).execute x d))
    (c : Context X Q A W) (test : W → Prop) [DecidablePred test] :
    |System.frequency (c.run (b.cell i .real)) test -
      System.frequency (c.run (b.cell i .ideal)) test| ≤ Context.cost lam c := by
  cases c with
  | absent w =>
    change |System.frequency (fun _ : Ω i => w) test -
      System.frequency (fun _ : Ω i => w) test| ≤ 0
    simp
  | started x d =>
    have real : (b.cell i .real).execute x d = (b.real i).execute x d :=
      funext fun w => b.left i d ((b.real i).start x w)
    have ideal : (b.cell i .ideal).execute x d = (b.ideal i).execute x d :=
      funext fun w => b.right i d ((b.ideal i).start x w)
    change |System.frequency ((b.cell i .real).execute x d) test -
      System.frequency ((b.cell i .ideal).execute x d) test| ≤ _
    rw [real,ideal,abs_sub_comm]
    exact System.frequencyBound (h x d) test

theorem variableAdjacent (i : Fin m)
    (h : ∀ x (d : Driver Q A W),
      System.TV (lam x) ((b.ideal i).execute x d) ((b.real i).execute x d))
    (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W)
    (test : W → Prop) [DecidablePred test] :
    |b.probability ρ schedule (profile i .real) test -
      b.probability ρ schedule (profile i .ideal) test| ≤
        ρ.mean fun c => (Lottery.uniform (Outside Ω i)).mean fun o =>
          Context.cost lam (b.isolate i o (schedule c)) := by
  unfold probability
  apply Lottery.compare
  intro c
  rw [b.isolateFrequency,b.isolateFrequency]
  exact Lottery.compare _ fun o => b.variableContext lam i h _ test

theorem variableTelescope (f : Fin (m+1) → ℝ) (cost : Fin m → ℝ)
    (h : ∀ i : Fin m, |f i.castSucc - f i.succ| ≤ cost i) :
    |f 0 - f (Fin.last m)| ≤ ∑ i, cost i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    apply (abs_sub_le _ (f (Fin.succ 0)) _).trans
    exact add_le_add (h 0) (ih (fun i => f i.succ) (fun i => cost i.succ) (fun i => h i.succ))

/-- Each summand averages over the outside lottery and the other slots'
tapes in its own pair of adjacent hybrids. No independence between
different start events, input choices or exponents is required. -/
theorem variableComposition
    (h : ∀ i x (d : Driver Q A W),
      System.TV (lam x) ((b.ideal i).execute x d) ((b.real i).execute x d))
    (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W)
    (test : W → Prop) [DecidablePred test] :
    |b.probability ρ schedule (fun _ => .real) test -
      b.probability ρ schedule (fun _ => .ideal) test| ≤
        ∑ i, ρ.mean fun c => (Lottery.uniform (Outside Ω i)).mean fun o =>
          Context.cost lam (b.isolate i o (schedule c)) := by
  let cost (i : Fin m) := ρ.mean fun c => (Lottery.uniform (Outside Ω i)).mean fun o =>
    Context.cost lam (b.isolate i o (schedule c))
  have step (i : Fin m) :
      |b.probability ρ schedule (Concurrent.sequence i.castSucc) test -
        b.probability ρ schedule (Concurrent.sequence i.succ) test| ≤ cost i := by
    rw [Concurrent.sequence_real, Concurrent.sequence_ideal]
    exact b.variableAdjacent lam i (h i) ρ schedule test
  have bound := variableTelescope
    (fun j => b.probability ρ schedule (Concurrent.sequence j) test) cost step
  have first : Concurrent.sequence (0 : Fin (m+1)) = fun _ => .real := by
    funext i
    simp [Concurrent.sequence]
  have last : Concurrent.sequence (Fin.last m) = fun _ => .ideal := by
    funext i
    simp [Concurrent.sequence, i.isLt]
  rw [first,last] at bound
  exact bound

end Bank

/-! ## Reading the selected input in the original run -/

/-- Follow the original scheduler until the first successful start at
slot i. Inactive dispatches and unsuccessful starts are processed by
the same bank as in the complete run. -/
def Scheduler.untilStart (i : Fin m) : Scheduler m X Q A W → Scheduler m X Q A (Option X)
| .stop _ => .stop none
| .start j x k => .start j x fun ok =>
    if j = i ∧ ok = true then .stop (some x) else untilStart i (k ok)
| .dispatch q k => .dispatch q fun a => untilStart i (k a)

def Context.input : Context X Q A W → Option X
| .absent _ => none
| .started x _ => some x

namespace Bank

def startCost (lam : X → ℕ) : Option X → ℝ
| none => 0
| some x => 1 / (2:ℝ)^(lam x)

theorem contextCost (lam : X → ℕ) (c : Context X Q A W) :
    startCost lam c.input = Context.cost lam c := by
  cases c <;> rfl

variable (b : Bank m X Q A Ω S T)

def firstStart (i : Fin m) (mode : Fin m → Side) (w : Tapes Ω)
    (d : Scheduler m X Q A W) : Option X :=
  b.execute mode (d.untilStart i) w

theorem waitingInput (i : Fin m) (side : Side) (w : Tapes Ω)
    (d : Scheduler m X Q A W) (s : Store S T) :
    b.run (profile i side) w (d.untilStart i) (Function.update s i none) =
      (b.waiting i (omitTape i w) d s).input := by
  induction d generalizing s with
  | stop => rfl
  | start j x next ih =>
    by_cases hj : j = i
    · subst j
      simp only [Scheduler.untilStart,run,Function.update_self,and_self,ite_true,
        waiting,dite_true,Context.input]
    · rw [Scheduler.untilStart,run,waiting,Function.update_of_ne hj,dite_eq_right hj]
      cases h : s j with
      | some _ =>
        simp only [hj,false_and,ite_false]
        exact ih false _
      | none =>
        rw [Function.update_comm (Ne.symm hj)]
        simp only [hj,false_and,ite_false,otherStart,omitTape,profile]
        exact ih true _
  | dispatch q next ih =>
    simp only [Scheduler.untilStart,run,waiting,tick_update,route]
    exact ih _ _

/-- The selected mode and the selected tape are unnecessary until
after the exponent has been fixed. This is pointwise in the remaining
tapes and the scheduler, without conditioning on an observed transcript. -/
theorem firstStart_eq (i : Fin m) (side : Side) (w : Tapes Ω) (d : Scheduler m X Q A W) :
    b.firstStart i (profile i side) w d = (b.isolate i (omitTape i w) d).input := by
  have e := b.waitingInput i side w d (fun _ => none)
  rw [Function.update_eq_self i (fun j => (none : Option (S j ⊕ T j)))] at e
  exact e

theorem commonStart (i : Fin m) (w v : Tapes Ω) (d : Scheduler m X Q A W)
    (outside : omitTape i w = omitTape i v) :
    b.firstStart i (profile i .real) w d = b.firstStart i (profile i .ideal) v d := by
  rw [b.firstStart_eq,b.firstStart_eq,outside]

theorem productMean {V I U : Type} [Fintype V] [Nonempty V] [Fintype I] [Nonempty I]
    [Fintype U] [Nonempty U] (e : V ≃ I × U) (f : V → ℝ) :
    (Lottery.uniform V).mean f =
      (Lottery.uniform I).mean fun i => (Lottery.uniform U).mean fun u => f (e.symm (i,u)) := by
  change (∑ v : V, (1 / (Fintype.card V : ℝ)) * f v) =
    ∑ i : I, (1 / (Fintype.card I : ℝ)) *
      ∑ u : U, (1 / (Fintype.card U : ℝ)) * f (e.symm (i,u))
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  simp only [mul_sum,one_div,mul_inv,mul_assoc]

variable [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (lam : X → ℕ)

/-- Either adjacent hybrid yields the same expected charge. -/
theorem expectedStart (i : Fin m) (side : Side) (d : Scheduler m X Q A W) :
    ((Lottery.uniform (Tapes Ω)).mean fun w => startCost lam (b.firstStart i (profile i side) w d)) =
      (Lottery.uniform (Outside Ω i)).mean fun o => Context.cost lam (b.isolate i o d) := by
  let e := (Equiv.piSplitAt i Ω).trans (Equiv.prodComm _ _)
  refine (productMean e (fun w => startCost lam (b.firstStart i (profile i side) w d))).trans ?_
  apply congrArg (Lottery.mean _)
  funext o
  have eq (u : Ω i) :
      startCost lam (b.firstStart i (profile i side) (e.symm (o,u)) d) =
        Context.cost lam (b.isolate i o d) := by
    rw [b.firstStart_eq,contextCost]
    change Context.cost lam (b.isolate i (e (e.symm (o,u))).1 d) = _
    rw [e.apply_symm_apply]
  exact (congrArg (Lottery.mean (Lottery.uniform (Ω i))) (funext eq)).trans (Lottery.constant _ _)

/-- Expected charges for the actual first starts in the adjacent
hybrids. A slot never started contributes exactly zero. -/
theorem variableByStarts
    (h : ∀ i x (d : Driver Q A W),
      System.TV (lam x) ((b.ideal i).execute x d) ((b.real i).execute x d))
    (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W)
    (test : W → Prop) [DecidablePred test] :
    |b.probability ρ schedule (fun _ => .real) test -
      b.probability ρ schedule (fun _ => .ideal) test| ≤
        ∑ i, ρ.mean fun c => (Lottery.uniform (Tapes Ω)).mean fun w =>
          startCost lam (b.firstStart i (profile i .real) w (schedule c)) := by
  simp only [b.expectedStart lam]
  exact b.variableComposition lam h ρ schedule test

end Bank
end CRTActive.Network
