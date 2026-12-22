module
public import Adaptive.Stream

/-!
# Single-execution ideal service

A script can request disclosures, submit replacements once, obtain
one public answer and then deliver it or abort. A final log may
contain further disclosures but no new decision. The service, the
circuit and the slot owners are fixed before the interaction.
Programs are independent of the hidden inputs. The analysis data
are separate and are never read by a forward step.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Ideal
open Replay Protocol Circuit

variable {n t s D : ℕ} {γ δ Rest Q A Y W : Type} {d : Sizes δ}

inductive Phase (n : ℕ) (Y : Type)
| collecting
| locked (frozen : Deadline n)
| released (answer : Y)

inductive Command (n : ℕ) (Q Y : Type)
| message (q : Q)
| submit (u : Deadline n)
| obtain (u : Deadline n)
| finish (y : Option Y)

inductive Reply (A Y : Type)
| ordinary (a : A)
| grant (y : Y)
| ack

/-- After the public decision, disclosures and traffic on the
retained state remain possible. The continuation cannot submit
inputs, ask for a second grant or change the decision. -/
inductive Tail (n t : ℕ) (Q A : Type) : SetOf n → Type
| stop {T} : Tail n t Q A T
| send {T} (q : Q) (next : A → Tail n t Q A T) : Tail n t Q A T
| expose {T} (j : Fin n) (fresh : j ∉ T) (room : T.card < t)
    (next : Tail n t Q A (insert j T)) : Tail n t Q A T

def Tail.tree {T : SetOf n} :
    Tail n t Q A T → Tree n (Command n Q Y) (Reply A Y)
| .stop => .stop
| .send q next => .query (.message q) fun
  | .ordinary a => (next a).tree
  | _ => .stop
| .expose j _ _ next => .request j next.tree

theorem Tail.onlyMessages {T : SetOf n} (u : Tail n t Q A T)
    (reply : Command n Q Y → Reply A Y) (k : ℕ)
    (cmd : Command n Q Y) (a : Reply A Y)
    (occ : (cmd,a) ∈ (Tree.play reply u.tree k).record) :
    ∃ q, cmd = .message q := by
  induction u generalizing k with
  | stop => cases k <;> simp [tree, Tree.play] at occ
  | expose j fresh room next ih =>
    cases k with
    | zero => simp [tree, Tree.play] at occ
    | succ i => exact ih i occ
  | send q next ih =>
    cases k with
    | zero =>
      rw [tree, Tree.play] at occ
      rcases List.mem_cons.mp occ with e | tail
      · exact ⟨q, congrArg Prod.fst e⟩
      · cases e : reply (.message q) with
        | ordinary v => rw [e] at tail; exact ih v 0 tail
        | grant y => simp [e, Tree.play] at tail
        | ack => simp [e, Tree.play] at tail
    | succ i =>
      rw [tree, Tree.play] at occ
      cases e : reply (.message q) with
      | ordinary v => rw [e] at occ; exact ih v (i+1) occ
      | grant y => simp [e, Tree.play] at occ
      | ack => simp [e, Tree.play] at occ

/-- The script includes the adversary's decision tree and the
simulator's control flow. A state depending on an honest secret
can enter the script only as a reply. Actions after a disclosure
continue in the same phase. -/
inductive Script (owner : ℕ → Fin n) (t : ℕ) (Q A Y : Type) :
    SetOf n → Phase n Y → Type
| stop {T phase} : Script owner t Q A Y T phase
| afterAbort {T phase} (u : Tail n t Q A T) : Script owner t Q A Y T phase
| afterDelivery {T y} (u : Tail n t Q A T) : Script owner t Q A Y T (.released y)
| abort {T phase} : Script owner t Q A Y T phase
| deliver {T y} : Script owner t Q A Y T (.released y)
| send {T phase} (q : Q) (next : A → Script owner t Q A Y T phase) :
    Script owner t Q A Y T phase
| expose {T phase} (j : Fin n) (fresh : j ∉ T) (room : T.card < t)
    (next : Script owner t Q A Y (insert j T) phase) :
    Script owner t Q A Y T phase
| submit {T} (replacements : Wires)
    (next : Script owner t Q A Y T (.locked ⟨owner,T,replacements⟩)) :
    Script owner t Q A Y T .collecting
| obtain {T u} (next : (y : Y) → Script owner t Q A Y T (.released y)) :
    Script owner t Q A Y T (.locked u)

def Script.tree {owner : ℕ → Fin n} {T : SetOf n} {phase : Phase n Y} :
    Script owner t Q A Y T phase → Tree n (Command n Q Y) (Reply A Y)
| .stop => .stop
| .afterAbort u => .query (.finish none) (fun _ => u.tree)
| @Script.afterDelivery _ _ _ _ _ _ _ y u =>
    .query (.finish (some y)) (fun _ => u.tree)
| .abort => .query (.finish none) (fun _ => .stop)
| @Script.deliver _ _ _ _ _ _ _ y => .query (.finish (some y)) (fun _ => .stop)
| .send q next => .query (.message q) fun
  | .ordinary a => (next a).tree
  | _ => .stop
| .expose j _ _ next => .request j next.tree
| @Script.submit _ _ _ _ _ _ U replacements next =>
    .query (.submit ⟨owner,U,replacements⟩) (fun _ => next.tree)
| @Script.obtain _ _ _ _ _ _ _ u next => .query (.obtain u) fun
  | .grant y => (next y).tree
  | _ => .stop

abbrev Cmd (d : Sizes δ) (Q Y : Type) := Command d.n Q Y

structure Machine (γ Rest Q A Y : Type) (d : Sizes δ) (t : ℕ) where
  owner : ℕ → Fin d.n
  functionality : Wires → Y
  program : Script owner t Q A Y ∅ .collecting
  ordinary : SetOf d.n → Wires → Space γ Rest d → Q → A
  choose : (k : ℕ) → SetOf d.n → SetOf d.n → Wires → Wires →
    Prefix d.n k (Cmd d Q Y) (Reply A Y) → Cut γ d

structure Analysis (γ Rest : Type) (d : Sizes δ) (D s : ℕ) where
  calls : SetOf d.n → Fin (D+10) → Challenge.Call (Space γ Rest d) s
  passed : SetOf d.n → Fin (D+10) → Space γ Rest d → Prop

namespace Machine
variable (m : Machine γ Rest Q A Y d t) (x : Wires)

/-- The only full-input operation is evaluation by the ideal service at
the unique grant command, on the previously frozen replacements. -/
def reply (T : SetOf d.n) (w : Space γ Rest d) : Cmd d Q Y → Reply A Y
| .message q => .ordinary (m.ordinary T (known m.owner T x) w q)
| .obtain u => .grant (m.functionality (effective u x))
| .submit _ | .finish _ => .ack

def plan (k : ℕ) (T U : SetOf d.n) :=
  m.choose k T U (known m.owner T x) (known m.owner U x)

def experiment (a : Analysis γ Rest d D s) :
    Experiment γ Rest (Cmd d Q Y) (Reply A Y) d D s where
  driver := m.program.tree
  answer := m.reply x
  prepare := m.plan x
  calls := a.calls
  passed := a.passed

variable [DecidableEq γ]

/-- Neither the fault sets nor the ideal input vector are parameters
of the local message and plan procedures. -/
def process : Game d.n (Space γ Rest d) (Cmd d Q Y) (Reply A Y) (Cut γ d) where
  driver := m.program.tree
  answer := m.reply x
  plan := m.plan x
  forward f w := f.forward w
  backward f w := f.backward w
  faults _ := ∅
  edge := ∅

def simulated (w : Space γ Rest d) :
    Experiment.joint d (Cmd d Q Y) (Reply A Y) t :=
  fun i => (m.process x).response w i.val

def real (w : Space γ Rest d) :
    Experiment.joint d (Cmd d Q Y) (Reply A Y) t :=
  fun i => (m.process x).run Finset.univ w i.val

variable [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]
variable (a : Analysis γ Rest d D s)

theorem runEq (w : Space γ Rest d) (k : ℕ) :
    (m.process x).live w k = (m.experiment x a).game.live w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Game.live,Game.live,ih]
    rfl

theorem observationEq (w : Space γ Rest d) (k : ℕ) :
    (m.process x).response w k = (m.experiment x a).game.response w k := by
  unfold Game.response
  rw [m.runEq x a]
  rfl

omit [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest] in
theorem access (w : Space γ Rest d) (k : ℕ) :
    let l := (m.process x).live w k
    let u := ((m.process x).live w (k+1)).current.1
    u = match ((m.process x).response w k).request with
      | none => l.current.1
      | some j => insert j l.current.1 := by
  let game := m.process x
  let l := game.live w k
  have older : disclosed l.history k = l.current.1 := by
    cases k <;> rfl
  let log := Function.update l.history k (game.next l).1
  have replay : disclosed log k = disclosed l.history k :=
    restore k fun _ h => Function.update_of_ne h.ne _ _
  change disclosed log (k+1) = (match (game.next l).1.request with
    | none => l.current.1
    | some j => insert j l.current.1)
  rw [disclosed,show log k = (game.next l).1 from Function.update_self _ _ _, replay,older]
  cases (game.next l).1.request <;> rfl

omit [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest] in
theorem update (w : Space γ Rest d) (k : ℕ) :
    let l := (m.process x).live w k
    let u := ((m.process x).live w (k+1)).current.1
    known m.owner u x = match ((m.process x).response w k).request with
      | none => known m.owner l.current.1 x
      | some j => disclose m.owner (known m.owner l.current.1 x) j (fun i _ => x i) := by
  dsimp only
  rw [m.access x w k]
  cases ((m.process x).response w k).request with
  | none => rfl
  | some j => exact (learn _ _ _ _).symm

/-- A single machine handles every assignment. The evidence may
depend on the fixed inputs. The procedures used in the forward
execution have no access to it. The implementation is total on
exceptional coins, where local slots may be filled arbitrarily. -/
theorem comparison {lam N g p : ℕ}
    (h : (m.experiment x a).Messages t)
    (ht : 2*t < d.n) (hn : 2 ≤ d.n) (hD : D ≤ N) (total : d.inputs + g ≤ N)
    (ng : Fintype.card γ ≤ g ⌈/⌉ (d.n-t))
    (np : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s)
    (hs : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40)
    (hp : 2^s < p) (hB : d.B = Nat.clog 2 p+s+d.n*Nat.clog 2 (d.n+1))
    (out : Experiment.joint d (Cmd d Q Y) (Reply A Y) t → W) :
    System.TV lam (out ∘ m.simulated x) (out ∘ m.real x) := by
  let e := m.experiment x a
  have b := Experiment.distance (lam := lam) (Experiment.schedule h) ht hn hD total ng np
    (Nat.le_pow_clog (by decide : 1 < 2) (N+2)) hs.ge
    (hB.symm ▸ parameterSlackPrime hn hp) (m.simulated x)
  have eq : e.game.system.totalSim t (m.simulated x) = m.simulated x := by
    funext w
    unfold System.totalSim
    split
    · rename_i safe
      funext j
      have hj := Nat.le_of_lt_succ j.isLt
      have good : e.game.system.safe w j.val := fun k hk => safe k (by omega)
      have align := e.game.noRewind (Experiment.singleStep (Experiment.schedule h)) hj good
      exact (e.game.currentRecord align).symm.trans (m.observationEq x a w j.val).symm
    · rfl
  rw [eq] at b
  exact System.project (System.weaken b) out

/-- One fixed client per adversary coin, chosen independently of the
original input. A separate verification record may be supplied for
each assignment. The output projection includes the adversary coin
when desired. -/
theorem adaptive {lam N g p : ℕ} {C : Type} [Fintype C]
    (client : C → Machine γ Rest Q A Y d t)
    (records : C → Wires → Analysis γ Rest d D s)
    (h : ∀ i x, ((client i).experiment x (records i x)).Messages t)
    (ht : 2*t < d.n) (hn : 2 ≤ d.n) (hD : D ≤ N) (total : d.inputs + g ≤ N)
    (ng : Fintype.card γ ≤ g ⌈/⌉ (d.n-t))
    (np : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s)
    (hs : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40)
    (hp : 2^s < p) (hB : d.B = Nat.clog 2 p+s+d.n*Nat.clog 2 (d.n+1))
    (weight : C → ℝ) (nonneg : ∀ i, 0 ≤ weight i) (mass : ∑ i, weight i = 1)
    (out : C → Experiment.joint d (Cmd d Q Y) (Reply A Y) t → W) :
    ∀ original : Wires, ∀ test : W → Prop, ∀ [DecidablePred test],
      |System.mixture weight (fun i => out i ∘ (client i).simulated original) test -
       System.mixture weight (fun i => out i ∘ (client i).real original) test| ≤
        1 / (2:ℝ)^lam := by
  intro original test inst
  exact System.randomized (fun i =>
    comparison (client i) original (records i original) (h i original) ht hn hD total
      ng np hs hp hB (out i)) weight nonneg mass test

end Machine
end CRTActive.Ideal
