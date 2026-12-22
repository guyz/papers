module

public import Adaptive.Composition

/-! # Local interactive sessions and their outside drivers -/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay

variable {X Ω Q A S T W : Type}

/-- The state contains all private data of one active session. -/
structure Machine (X Ω Q A S : Type) where
  start : X → Ω → S
  step : S → Q → S × A

/-- A finite interactive outside computation, with arbitrary branching
on the actual answer to each request. -/
inductive Driver (Q A W : Type)
| stop (out : W)
| ask (q : Q) (next : A → Driver Q A W)

def Driver.run (d : Driver Q A W) (step : S → Q → S × A) (state : S) : W :=
  match d with
  | .stop w => w
  | .ask q next =>
    let z := step state q
    (next z.2).run step z.1

def Machine.execute (g : Machine X Ω Q A S) (x : X) (d : Driver Q A W) (w : Ω) : W :=
  d.run g.step (g.start x w)

/-- Security of an isolated session against every interactive driver. -/
def Local [Fintype Ω] (lam : ℕ) (W : Type) (real : Machine X Ω Q A S)
    (ideal : Machine X Ω Q A T) : Prop :=
  ∀ (x : X) (d : Driver Q A W), System.TV lam (ideal.execute x d) (real.execute x d)

end CRTActive.Network
