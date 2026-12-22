module
public import Adaptive.Theorem
public import Adaptive.VariableError

/-!
# Session parameters chosen during a concurrent execution

The registry needs only the owner map, the number of parties and inputs,
the threshold and the types of the public actions. These are independent
of the security parameter. All service machines, tapes, checks and coin
messages below use the parameter of the selected program.
-/
@[expose] public section
noncomputable section

namespace CRTActive.Network
open Replay
variable {k : ℕ} {X W : Type} {Ω Q A S T : Fin k → Type}

/-- Selection uses only the chosen component's error. -/
theorem selectError [∀ i, Fintype (Ω i)] {level : Fin k → ℕ}
    {r : ∀ i, Machine X (Ω i) (Q i) (A i) (S i)}
    {u : ∀ i, Machine X (Ω i) (Q i) (A i) (T i)}
    (good : ∀ i, Local (level i) W (r i) (u i))
    (x : Fin k × X) (d : Driver (Sigma Q) (Option (Sigma A)) W) :
    System.TV (level x.1) ((activate u).execute x d) ((activate r).execute x d) := by
  rw [selectedRun, selectedRun]
  exact multiplied (Equiv.piSplitAt x.1 Ω) (Family.taggedLocal x.1 (good x.1) x.2 d)

open CRTActive.Composition

def Bank.startExpectation {m : ℕ} {Ω S T : Fin m → Type} {Q A : Type}
    (b : Bank m X Q A Ω S T) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (level : X → ℕ) (ρ : Lottery) (plan : ρ.Sample → Scheduler m X Q A W)
    (i : Fin m) : ℝ :=
  ρ.mean fun u => (Lottery.uniform (Bank.Tapes Ω)).mean fun w =>
    Bank.startCost level (b.firstStart i (profile i .real) w (plan u))

end CRTActive.Network

namespace CRTActive.Hybrid.Wire.Source.Varying
open Network Population CRTActive.Composition
attribute [local instance] Description.finite Description.dec
variable {m k n l : ℕ} {W : Type}

/-- A parameter-independent index for the existing registration interface.
The index stores no session coins. The only use of the value one is
to give the entire registry a common type. -/
def index (p : Program l) : Program 1 where
  n := p.n
  t := p.t
  p := p.p
  inputs := p.inputs
  gates := p.gates
  output := p.output
  ε := p.ε
  c := p.c
  β := p.β
  owner := p.owner
  king := p.king
  parties := p.parties
  positive := p.positive
  threshold := p.threshold
  prime := p.prime
  security := by decide
  large := by
    apply lt_of_le_of_lt _ p.large
    exact Nat.pow_le_pow_right (by decide) (by have := p.security; omega)
  primes := p.primes
  distinct := p.distinct
  different := p.different
  cap := p.cap

theorem registration (p : Program l) :
    (index p).design.sizes.n = p.n ∧ (index p).design.sizes.inputs = p.inputs ∧
    (index p).design.t = p.t ∧ (index p).design.protocol.owner = p.owner ∧
    (index p).groups = p.groups :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {level : Fin k → ℕ} (p : ∀ j, Program (level j))

def entries (j : Fin k) := (index (p j)).design.describe
def actual (j : Fin k) := (p j).design.describe

abbrev Request := Σ j, (actual p j).command
abbrev Responses := Option (Σ j, (actual p j).result)

def ports : Ports (entries p) (Request p) where
  ordinary j a := ⟨j,command (actual p j) a⟩
  notify j i := ⟨j,.notify i⟩
  read j i := ⟨j,.state i⟩

abbrev Frame (n : ℕ) (W : Type) :=
  Scheduler n (Fin k × Circuit.Wires) (Request p) (Responses p) W

/-- Allocate the next free position only for a successful start.
The continuation receives all replies from one dispatch together. -/
def route : Frame p n W → Allocation.Map n m → Frame p m W
| .stop w, _ => .stop w
| .start i x next, f =>
    if h : f.slot i = none ∧ f.used < m then
      .start ⟨f.used,h.2⟩ x
        (fun ok => route (next ok) (if ok then Allocation.allocate f i h else f))
    else route (next false) f
| .dispatch q next, f =>
    .dispatch (Allocation.send f q) (fun ans => route (next (Allocation.collect f ans)) f)

/-- The routing rule specializes to the published common-parameter rule. -/
theorem commonRoute (a : Fin k → Program l)
    (s : Environment (descriptions a) n W) (f : Allocation.Map n m) :
    route (level := fun _ => l) a s f = Allocation.route s f := by
  induction s generalizing f with
  | stop => rfl
  | start i x next ih =>
    erw [route,Allocation.route]
    split
    · apply congrArg (Scheduler.start _ _)
      funext ok
      exact ih ok _
    · exact ih false _
  | dispatch q next ih =>
    erw [route,Allocation.route]
    apply congrArg (Scheduler.dispatch _)
    funext ans
    exact ih _ _

def machines (m : ℕ) :
    Bank m (Fin k × Circuit.Wires) (Request p) (Responses p)
      (fun _ => ∀ j, (actual p j).paddedTape)
      (fun _ => Σ j, (actual p j).state)
      (fun _ => Σ j, Spare (level j) (actual p j).s ×
        Cache.State (actual p j).γ (actual p j).d (actual p j).t (actual p j).s) where
  real _ := activate fun j =>
    extend (allCoins (actual p j).spec (level j)) (real (actual p j).spec (actual p j).king)
  ideal _ := activate fun j =>
    extend (allCoins (actual p j).spec (level j)) (Cache.live (actual p j).spec (actual p j).king)

theorem commonMachines (a : Fin k → Program l) (m : ℕ) :
    machines (level := fun _ => l) a m = services (descriptions a) m := rfl

theorem localError (i : Fin m) (x : Fin k × Circuit.Wires)
    (d : Driver (Request p) (Responses p) W) :
    Replay.System.TV (level x.1)
      (((machines p m).ideal i).execute x d) (((machines p m).real i).execute x d) := by
  exact Network.selectError (level := level) (fun j =>
    extendSecure (allCoins (actual p j).spec (level j))
      (Cache.fixedTime (actual p j).spec (actual p j).king (actual p j).budget)) x d

variable (labels : Names (entries p) n) (ρ : Lottery)
  (env : ρ.Sample → Outside (entries p) n (Responses p) W)

def dispatch (limit : ℕ) (u : ρ.Sample) : Frame p limit W :=
  route p (schedule labels (ports p) (env u)) Allocation.empty

def probability (limit : ℕ) (side : Side) (test : W → Prop) [DecidablePred test] :=
  @Bank.probability _ _ _ _ _ _ _ _ (machines p limit)
    (fun _ => inferInstance) ρ (dispatch p labels ρ env limit) (fun _ => side) test _

/-- In the adjacent pair for slot i, run the actual scheduler up to
its first accepted start in that slot. The charge is zero on a missing
start and otherwise uses the chosen program's parameter. -/
def expected (limit : ℕ) (i : Fin limit) : ℝ :=
  @Bank.startExpectation _ _ _ _ _ _ _ _ (machines p limit)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun x => level x.1)
    ρ (dispatch p labels ρ env limit) i

/-- Statistical UC for a finite menu with differing security parameters.
Each start can depend on all earlier observations. -/
theorem statisticalUC (limit : ℕ) (test : W → Prop) [DecidablePred test] :
    |probability p labels ρ env limit .real test -
      probability p labels ρ env limit .ideal test| ≤
        ∑ i, expected p labels ρ env limit i := by
  exact @Bank.variableByStarts _ _ _ _ _ _ _ _ (machines p limit)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun x => level x.1)
    (localError p) ρ (dispatch p labels ρ env limit) test _

end CRTActive.Hybrid.Wire.Source.Varying
