module
public import Adaptive.Endpoint
public import Adaptive.Relay
public import Adaptive.Family
public import Adaptive.Client

/-!
# Adaptive statistical emulation in a live network

The adversary and the environment can be one joint interactive driver.
The real computation and the ideal relay are specified independently
of that driver. A session-local procedure can translate between channel
messages and the enlarged arithmetic interface.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Signals Concrete Interaction

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ}
variable (c : Spec γ d t s) (x : Circuit.Wires)

variable [Fintype γ] [DecidableEq γ] {lam N : ℕ}

theorem adaptive (par : c.Budget lam N) :
    Network.Local lam W c.realMachine c.idealMachine := by
  intro input driver
  rw [show c.idealMachine.execute input driver = _ from funext (c.idealMachine_eq input driver),
      show c.realMachine.execute input driver = _ from funext (c.realMachine_eq input driver)]
  exact c.single input par driver

theorem interactive {B R V : Type} (par : c.Budget lam N)
    (client : Network.Client (Request γ d t) (Option (View γ d s)) B R V) :
    Network.Local lam W (client.wrap c.realMachine) (client.wrap c.idealMachine) :=
  client.secure (c.adaptive par)

end CRTActive.Hybrid.Spec

namespace CRTActive.Hybrid
open Protocol Network CRTActive.Composition
variable {m lam : ℕ} {W : Type}

/-- All data determined by a session identifier. The communication
procedure sees only its own state and replies from its local interface. -/
structure Session (lam : ℕ) where
  γ : Type
  [finite : Fintype γ]
  [dec : DecidableEq γ]
  d : Sizes Empty
  t : ℕ
  s : ℕ
  N : ℕ
  spec : Spec γ d t s
  budget : spec.Budget lam N
  state : Type
  actions : Type
  answers : Type
  messages : Client (Spec.Request γ d t) (Option (View γ d s)) state actions answers

attribute [local instance] Session.finite Session.dec

namespace Session
variable (j : Session lam)
abbrev Tape := Coins j.γ j.d j.s
abbrev Real := j.state × Spec.RealState j.γ j.d j.t j.s
abbrev IdealState := j.state × Spec.Joint j.γ j.d j.t j.s

def real := j.messages.wrap j.spec.realMachine
def simulated := j.messages.wrap j.spec.idealMachine

theorem isolated : Local lam W j.real j.simulated :=
  j.spec.interactive j.budget j.messages

variable (f : Fin m → Session lam)

def system : Family m Circuit.Wires (fun i => (f i).Tape)
    (fun i => (f i).actions) (fun i => (f i).answers) (fun i => (f i).Real)
    (fun i => (f i).IdealState) where
  real i := (f i).real
  ideal i := (f i).simulated

abbrev Schedule (W : Type) :=
  Family.Schedule m Circuit.Wires (fun i => (f i).actions) (fun i => (f i).answers) W

/-- The local simulators are fixed before choosing the lottery,
schedule, inputs, corruption requests or final observation. -/
theorem concurrent (ρ : Lottery) (context : ρ.Sample → Schedule f W)
    (test : W → Prop) [DecidablePred test] :
    |(system f).probability ρ context (fun _ => .real) test -
      (system f).probability ρ context (fun _ => .ideal) test| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) :=
  (system f).composition (fun i => (f i).isolated) ρ context test

end Session
end CRTActive.Hybrid
