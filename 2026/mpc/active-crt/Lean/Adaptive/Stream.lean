module
public import Adaptive.Mixture

/-!
A forward execution advances the adversary's continuation once per
answer. It never calls the tree at its root after the first segment.
All prior records are stored. A change of assignment uses only a prefix
ending in the request for that change.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Replay
variable {n t : ℕ} {Ω Q A Plan : Type}

namespace Tree

def segment (a : Q → A) : Tree n Q A → Log n Q A × Tree n Q A
| .stop => (⟨none,[]⟩,.stop)
| .request i next => (⟨some i,[]⟩,next)
| .query q next =>
  let x := a q
  let tail := segment a (next x)
  (⟨tail.1.request,(q,x)::tail.1.record⟩,tail.2)

theorem playFirst (a : Q → A) (d : Tree n Q A) :
    (segment a d).1 = play a d 0 := by
  induction d with
  | stop | request => rfl
  | query q next ih => simp only [segment,play,ih]

theorem playNext (a : Q → A) (d : Tree n Q A) (k : ℕ) :
    play a (segment a d).2 k = play a d (k+1) := by
  induction d with
  | stop | request => rfl
  | query q next ih => simp only [segment,play,ih]

theorem sameTail {a b : Q → A} (d : Tree n Q A)
    (same : play a d 0 = play b d 0) : (segment a d).2 = (segment b d).2 := by
  induction d with
  | stop | request => rfl
  | query q next ih =>
    simp only [play,Segment.mk.injEq,List.cons.injEq,Prod.mk.injEq,true_and] at same
    have e := same.2.1
    rw [e] at same
    simp only [segment,e]
    have join (x y : Log n Q A) (p : x.request = y.request)
        (r : x.record = y.record) : x = y := by
      cases x
      cases y
      exact Segment.mk.injEq _ _ _ _ |>.mpr ⟨p,r⟩
    exact ih _ (join _ _ same.1 same.2.2)

def after (a : Q → A) (d : Tree n Q A) : ℕ → Tree n Q A
| 0 => d
| k+1 => (segment a (after a d k)).2

theorem playAfter (a : Q → A) (d : Tree n Q A) (k l : ℕ) :
    play a (after a d k) l = play a d (k+l) := by
  induction k generalizing l with
  | zero => simp [after]
  | succ k ih => rw [after,playNext,ih,show k+(l+1)=k+1+l by omega]

theorem sameAfter (a b : Q → A) (d : Tree n Q A) (k : ℕ)
    (same : ∀ i < k, play a d i = play b d i) : after a d k = after b d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (fun i hi => same i (by omega))
    rw [after,after,e]
    apply sameTail
    rw [← e,playAfter,e,playAfter]
    exact same k (by omega)
end Tree

structure Live (n : ℕ) (Ω Q A : Type) where
  current : Point n Ω
  waiting : Tree n Q A
  history : Run n (List (Q × A))

namespace Game
variable (d : Game n Ω Q A Plan)

def next (l : Live n Ω Q A) :=
  Tree.segment (d.answer l.current.1 l.current.2) l.waiting

def step (k : ℕ) (l : Live n Ω Q A) : Live n Ω Q A :=
  let incoming := d.next l
  let log := Function.update l.history k incoming.1
  let U := disclosed log (k+1)
  let move := d.plan k l.current.1 U (fun j => log j.val)
  ⟨(U,d.forward move l.current.2),incoming.2,log⟩

def live (w : Ω) : ℕ → Live n Ω Q A
| 0 => ⟨(∅,w),d.driver,fun _ => ⟨none,[]⟩⟩
| k+1 => d.step k (live w k)

def response (w : Ω) (k : ℕ) := (d.next (d.live w k)).1

def aligned (w : Ω) (k : ℕ) : Prop :=
  let l := d.live w k
  let state := d.system.pos w k
  let a := d.answer state.1 state.2
  l.current = state ∧ l.waiting = Tree.after a d.driver k ∧
    ∀ j < k, l.history j = Tree.play a d.driver j

theorem currentRecord {w : Ω} {k : ℕ} (h : d.aligned w k) :
    d.response w k = d.system.observation w k := by
  obtain ⟨pos,wait,_⟩ := h
  unfold response next
  rw [pos,wait,Tree.playFirst,Tree.playAfter]
  rfl

theorem noRewind (cert : d.system.Local t) {w : Ω} {k : ℕ} (hk : k ≤ t)
    (safe : d.system.safe w k) : d.aligned w k := by
  induction k with
  | zero => exact ⟨rfl,rfl,fun _ h => by omega⟩
  | succ k ih =>
    have prev : d.system.safe w k := fun j hj => safe j (by omega)
    have align := ih (by omega) prev
    obtain ⟨pos,wait,hist⟩ := align
    let a := d.system.pos w k
    let b := d.system.pos w (k+1)
    let l := d.live w k
    let log := Function.update l.history k (d.next l).1
    have eq (i : ℕ) (hi : i ≤ k) : log i = d.run a.1 a.2 i := by
      rcases eq_or_lt_of_le hi with eq | lt
      · subst i
        rw [show log k = (d.next l).1 from Function.update_self _ _ _]
        exact d.currentRecord (w := w) (k := k) ⟨pos,wait,hist⟩
      · rw [show log i = l.history i from Function.update_of_ne lt.ne _ _]
        exact hist i lt
    have dis := restore (a := log) (b := d.run a.1 a.2) (k+1) (fun j hj => eq j (by omega))
    have copies : ∀ j ≤ k, d.run b.1 b.2 j = d.run a.1 a.2 j :=
      d.system.advanceHistory cert k hk a (d.system.reached cert (by omega) w prev)
        (safe k (by omega))
    have curr : (d.step k l).current = b := by
      change (disclosed log (k+1),d.forward
        (d.plan k l.current.1 (disclosed log (k+1)) (fun i => log i.val)) l.current.2) = b
      have cp : l.current = a := pos
      rw [dis,cp,show (fun i : Fin (k+1) => log i.val) = (fun i => d.run a.1 a.2 i.val) from
        funext fun i => eq _ (Nat.le_of_lt_succ i.isLt)]
      rfl
    have residual : (d.step k l).waiting = Tree.after (d.answer b.1 b.2) d.driver (k+1) := by
      rw [Tree.sameAfter _ (d.answer a.1 a.2) _ _ (fun i hi => copies i (by omega))]
      change (Tree.segment (d.answer l.current.1 l.current.2) l.waiting).2 = _
      rw [show l.current = a from pos,
        show l.waiting = Tree.after (d.answer a.1 a.2) d.driver k from wait]
      rfl
    exact ⟨curr,residual,fun j hj => (eq j (by omega)).trans (copies j (by omega)).symm⟩

/-- Each step detects only its own alarms. No future event enters the
branch selection. Before an alarm it uses the current continuation. -/
def stream (t : ℕ) (alarm : ℕ → Point n Ω → Bool)
    (failure : Ω → System.Joint n t (List (Q × A))) (w : Ω) :
    System.Joint n t (List (Q × A)) :=
  fun j => if (List.range (j.val+1)).any (fun i => alarm i (d.live w i).current)
    then failure w j else d.response w j.val

theorem streamEq (cert : d.system.Local t)
    (alarm : ℕ → Point n Ω → Bool)
    (sound : ∀ k ≤ t, ∀ a, d.system.atCut k a → d.system.honest a → alarm k a = false)
    (failure : Ω → System.Joint n t (List (Q × A))) :
    d.system.totalSim t (d.stream t alarm failure) = d.stream t alarm failure := by
  classical
  funext w
  unfold System.totalSim
  split
  · rename_i h
    funext j
    have good (i : ℕ) (hi : i ≤ t) : d.system.safe w i := fun u hu => h u (by omega)
    have ok : (List.range (j.val+1)).any (fun i => alarm i (d.live w i).current) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,hi,raised⟩ := List.any_eq_true.mp yes
      have le : i ≤ t := by have := List.mem_range.mp hi; have := j.isLt; omega
      have atI := d.system.reached cert le w (good i le)
      rw [(d.noRewind cert le (good i le)).1,sound i le _ atI (h i (by omega))] at raised
      contradiction
    simp only [stream,ok,Bool.false_eq_true,↓reduceIte,System.simulated]
    exact (d.currentRecord (d.noRewind cert (Nat.le_of_lt_succ j.isLt)
      (good _ (Nat.le_of_lt_succ j.isLt)))).symm
  · rfl

end Game
end CRTActive.Replay

namespace CRTActive.Protocol.Experiment
open Replay
variable {γ δ Rest Q A W : Type} {d : Sizes δ} {s D t : ℕ}
variable [DecidableEq γ] [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]
variable {e : Experiment γ Rest Q A d D s}

/-- Statistical security for the forward execution. -/
theorem streamSecurity {lam N g p : ℕ}
    (h : e.Messages t) (ht : 2*t < d.n) (hn : 2 ≤ d.n)
    (hD : D ≤ N) (total : d.inputs + g ≤ N)
    (ng : Fintype.card γ ≤ g ⌈/⌉ (d.n-t))
    (np : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s)
    (hs : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40)
    (hp : 2^s < p) (hB : d.B = Nat.clog 2 p+s+d.n*Nat.clog 2 (d.n+1))
    (done : ℕ → Point d.n (Space γ Rest d) → Fin (D+10) → Bool)
    (past : ∀ k ≤ t, ∀ a, e.game.system.atCut k a →
      ∀ i, done k a i = true → e.passed a.1 i a.2)
    (failure : Space γ Rest d → joint d Q A t) (out : joint d Q A t → W) :
    System.TV lam (out ∘ e.game.stream t (e.alarmAt done) failure)
      (out ∘ e.game.system.real t) := by
  have b := distance (lam := lam) (schedule h) ht hn hD total ng np
    (Nat.le_pow_clog (by decide : 1 < 2) (N+2)) hs.ge
    (hB.symm ▸ parameterSlackPrime hn hp) (e.game.stream t (e.alarmAt done) failure)
  rw [Game.streamEq _ (singleStep (schedule h)) _ (quiet done past) failure] at b
  exact System.project (System.weaken b) out

end CRTActive.Protocol.Experiment
