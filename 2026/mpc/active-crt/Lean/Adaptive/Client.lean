module
public import Adaptive.Driver

/-!
# Transparent composition with a local communication procedure

Each outer activation can make a finite, adaptive sequence of internal
requests. Only the procedure's return value goes back to the calling
environment. The procedure has no access to either machine's input,
private state or random tape.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay

variable {Ω X Q A W S T B R V : Type}

structure Client (Q A B R V : Type) where
  init : B
  call : B → R → Driver Q A (B × V)

namespace Driver

def runState (d : Driver Q A W) (step : S → Q → S × A) (s : S) : S × W :=
  match d with
  | .stop w => (s,w)
  | .ask q f =>
    let v := step s q
    (f v.2).runState step v.1

def bind (d : Driver Q A V) (f : V → Driver Q A W) : Driver Q A W :=
  match d with
  | .stop v => f v
  | .ask q k => .ask q fun a => (k a).bind f

theorem bind_run (d : Driver Q A V) (f : V → Driver Q A W)
    (step : S → Q → S × A) (s : S) :
    (d.bind f).run step s = let v := d.runState step s
                            (f v.2).run step v.1 := by
  induction d generalizing s with
  | stop => rfl
  | ask q k ih => exact ih _ _

end Driver

namespace Client
variable (c : Client Q A B R V)
def wrap (m : Machine X Ω Q A S) : Machine X Ω R V (B × S) where
  start x w := (c.init,m.start x w)
  step a r :=
    let v := (c.call a.1 r).runState m.step a.2
    ((v.2.1,v.1),v.2.2)

def compile (d : Driver R V W) (b : B) : Driver Q A W :=
  match d with
  | .stop w => .stop w
  | .ask r f => (c.call b r).bind fun v => compile (f v.2) v.1

theorem forward (m : Machine X Ω Q A S) (d : Driver R V W) (b : B) (s : S) :
    d.run (c.wrap m).step (b,s) = (c.compile d b).run m.step s := by
  induction d generalizing b s with
  | stop => rfl
  | ask r f ih =>
    rw [compile,Driver.bind_run]
    exact ih _ _ _

theorem observation (m : Machine X Ω Q A S) (d : Driver R V W) (x : X) :
    (c.wrap m).execute x d = m.execute x (c.compile d c.init) :=
  funext fun w => c.forward m d c.init (m.start x w)

theorem secure {lam : ℕ} [Fintype Ω] {real : Machine X Ω Q A S} {ideal : Machine X Ω Q A T}
    (good : Local lam W real ideal) : Local lam W (c.wrap real) (c.wrap ideal) := by
  intro x d
  rw [c.observation,c.observation]
  exact good x _

end Client
end CRTActive.Network
