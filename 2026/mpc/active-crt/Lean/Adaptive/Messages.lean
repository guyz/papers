module
public import Adaptive.Evidence

/-!
# Messages and operational rules

A receiver can read any tuple of slots and postprocess it. In a
distribution the observable coordinates are residues sent to the old
set. In an opening we cover all holders' outgoing coordinates. The
sender's retained coins are available at disclosure. Private test
windows expose the padded sum. A challenge computation uses field
coins, represented separately by Rest.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Protocol
open Replay Distribution Branch Circuit Gates Checks

variable {γ δ Rest Q A : Type} {d : Sizes δ} {s D t : ℕ}

inductive Port (c : Conf γ δ)
| gateSend (j : γ) (i : ℕ) (part : Fin 6)
| padSend (j : δ) (i : ℕ)
| inputSend (i : ℕ)
| gateCoin (j : γ) (i : {i // i ∉ c.S}) (part : Fin 6)
| padCoin (j : δ) (i : {i // i ∉ c.S})
| inputCoin (i : {i // c.fixed i})
| input (i : {i // c.fixed i})
| row (j : δ) (k : Fin c.S.card)
| gateOpen (gate idx : ℕ)

variable {c : Conf γ δ}

def pick (v : List (List ℤ)) (gate idx : ℕ) : ℤ := ((v[gate]?.getD [])[idx]?).getD 0

/-- Read from the concrete dealer coins and evaluate the fixed opening
expressions at this branch. A missing entry is represented by zero. -/
def Port.send (f : Schedule c) (p0 : ℤ) (a : Wires) (w : Deck γ δ) : Port c → ℤ
| .gateSend j i part => Slots.point (Gates.distributions c.p (w.gate j) i) part % c.P
| .padSend j i => w.pad j i % c.P
| .inputSend i => (a i + c.p * w.input i) % c.P
| .gateCoin j i part => Slots.point (rawCoins (w.gate j) i.val) part
| .padCoin j i => w.pad j i.val
| .inputCoin i => w.input i.val
| .input i => a i.val
| .row j k =>
    (opening c (data f a (wires f a w) (table c w)) w j k.val).getD 0
| .gateOpen i k =>
    pick (openings c.p p0 (wires f a w) (load f.layout (table c w))) i k

def Port.read (h : View c × List (List ℤ)) : Port c → ℤ
| .gateSend j i part => Slots.point (h.1.gateMessages j i) part
| .padSend j i => h.1.padMessages j i
| .inputSend i => h.1.inputMessages i
| .gateCoin j i part => Slots.point (h.1.gateCoins j i) part
| .padCoin j i => h.1.padCoins j i
| .inputCoin i => h.1.inputCoins i
| .input i => h.1.inputs i
| .row j k => (h.1.opened j k).getD 0
| .gateOpen i k => pick h.2 i k

theorem Port.factor (f : Schedule c) (p0 : ℤ) (a : Wires) (w : Deck γ δ) :
    Port.send f p0 a w = Port.read (visible f p0 a w) := by
  funext q
  cases q with
  | gateSend j i part => fin_cases part <;> rfl
  | _ => rfl

/-- A response is computed using the earlier transcript (part of the
query), its field coins and fixed integer message slots. In particular a
recipient can take residues, reconstruct, test bounds or emit a veto. -/
structure Packet (c : Conf γ δ) (Rest A : Type) where
  fields : List (Port c)
  combine : Rest → List ℤ → A

def Packet.issue (m : Packet c Rest A) (f : Schedule c) (p0 : ℤ) (a : Wires)
    (w : Space γ Rest d) : A := m.combine w.1 (m.fields.map (Port.send f p0 a (deck w)))

/-- A record of the literal message equations on a frozen branch. -/
def Reports (f : Cut γ d) (w : Space γ Rest d) (left right : Space γ Rest d → A) : Prop :=
  ∃ m : Packet f.cfg Rest A, ∀ v, f.constants v = f.constants w →
    (f.coherent f.before v → left v = m.issue f.sched f.cfg.D f.before v) ∧
    (f.coherent f.after v → right v = m.issue f.sched f.nextD f.after v)

theorem Reports.reads {f : Cut γ d} {w : Space γ Rest d} {left right : Space γ Rest d → A}
    (h : Reports f w left right) : Reads f w left right := by
  obtain ⟨m,h⟩ := h
  refine ⟨fun u => m.combine u.1 (m.fields.map (Port.read u.2)),?_⟩
  intro v hv
  obtain ⟨a,b⟩ := h v hv
  constructor
  · intro hc
    rw [a hc]
    simp only [Packet.issue,Port.factor,Cut.source]
  · intro hc
    rw [b hc]
    simp only [Packet.issue,Port.factor,Cut.target]

namespace Experiment
variable [DecidableEq γ] [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]
variable (e : Experiment γ Rest Q A d D s)

/-- Correspondence between a channel execution and its records. No
distribution on the final corrupt set is supplied. No likelihood,
indistinguishability, tape inversion or history equality is assumed. -/
structure Messages (t : ℕ) : Prop where
  votes : ∀ T, Challenge.Call.Run (e.calls T) (e.passed T)
  record : ∀ k T U w, k ≤ t → disclosed (e.game.run T w) k = T →
    U = (if k < t then disclosed (e.game.run T w) (k+1) else Finset.univ) →
    (∀ i, e.passed T i w → (e.raw T i).correct w) →
    let f := e.game.frozen k T U T w
    f.LayoutOK w (e.raw T) (e.passed T) ∧
    f.releaseRecord w (e.raw T) (e.passed T) ∧
    ∀ q, Tree.visited (e.game.run T w) k q →
      Reports f w (fun v => e.answer T v q) (fun v => e.answer U v q)

variable {e}
theorem schedule (h : e.Messages t) : e.Schedule t := by
  refine ⟨h.votes,?_,?_⟩
  · intro k T U w hk atK endK prev
    obtain ⟨hr,rr,_⟩ := h.record k T U w hk atK endK prev
    exact ⟨Cut.ready _ _ hr prev,rr.1,Cut.releaseSource _ rr prev⟩
  · intro k T U w hk atK endK prev q hq
    exact ((h.record k T U w hk atK endK prev).2.2 q hq).reads

/-- A check may be repeated when the honest set shrinks. This alarm
only tests entries marked completed at the current prefix. -/
def alarmAt (e : Experiment γ Rest Q A d D s)
    (done : ℕ → Point d.n (Space γ Rest d) → Fin (D+10) → Bool)
    (k : ℕ) (a : Point d.n (Space γ Rest d)) : Bool := by
  classical
  exact decide (∃ i, done k a i = true ∧ ¬(e.raw a.1 i).correct a.2)

theorem quiet (done : ℕ → Point d.n (Space γ Rest d) → Fin (D+10) → Bool)
    (past : ∀ k ≤ t, ∀ a, e.game.system.atCut k a →
      ∀ i, done k a i = true → e.passed a.1 i a.2) (k : ℕ) (hk : k ≤ t)
    (a : Point d.n (Space γ Rest d)) (hat : e.game.system.atCut k a)
    (h : e.game.system.honest a) : e.alarmAt done k a = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨i,yes,err⟩ := of_decide_eq_true bad
  exact h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,past k hk _ hat i yes,err⟩)

theorem security {lam N g p : ℕ} {W : Type}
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
    System.TV lam (out ∘ e.game.system.online t (e.alarmAt done) failure)
      (out ∘ e.game.system.real t) :=
  adaptive (schedule h) ht hn hD total ng np hs hp hB _ (quiet done past) failure out

end Experiment
end CRTActive.Protocol
