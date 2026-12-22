module
public import Adaptive.Network

/-!
# Concurrent sessions with different interfaces

Each identifier determines its local requests, answers, tape and
the two local state spaces. A common scheduler can send tagged packets
to arbitrary identifiers. A mistagged request leaves the recipient
unchanged. We also give a scheduler with correctly typed requests by
construction and prove that compiling it preserves every observation.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open CRTActive.Composition Replay

variable {m lam : ℕ} {X W : Type} {Ω Q A S T : Fin m → Type}

structure Family (m : ℕ) (X : Type) (Ω Q A S T : Fin m → Type) where
  real : ∀ i, Machine X (Ω i) (Q i) (A i) (S i)
  ideal : ∀ i, Machine X (Ω i) (Q i) (A i) (T i)

namespace Family

def select (i : Fin m) (q : Sigma Q) : Option (Q i) :=
  if h : q.fst = i then some (h ▸ q.snd) else none

theorem select_self (i : Fin m) (q : Q i) :
    select (Q := Q) i ⟨i,q⟩ = some q := by simp [select]

variable {V R U : Type}

def tagged (i : Fin m) (g : Machine X V (Q i) (A i) R) :
    Machine X V (Sigma Q) (Option (Sigma A)) R where
  start := g.start
  step s q :=
    match select i q with
    | none => (s, none)
    | some r =>
      let z := g.step s r
      (z.1, some ⟨i,z.2⟩)

theorem wrongTag {i j : Fin m} (g : Machine X V (Q i) (A i) R)
    (s : R) (q : Q j) (ne : j ≠ i) :
    (tagged i g).step s ⟨j,q⟩ = (s, none) := by
  simp [tagged, select, ne]

theorem rightTag (i : Fin m) (g : Machine X V (Q i) (A i) R)
    (s : R) (q : Q i) :
    (tagged i g).step s ⟨i,q⟩ = ((g.step s q).1, some ⟨i,(g.step s q).2⟩) := by
  simp [tagged, select_self]

/-- A local driver can answer mistagged packets itself and pass only
valid requests to its local machine. -/
def restrict (i : Fin m) : Driver (Sigma Q) (Option (Sigma A)) W → Driver (Q i) (A i) W
| .stop w => .stop w
| .ask q f =>
  match select i q with
  | none => restrict i (f none)
  | some r => .ask r fun a => restrict i (f (some ⟨i,a⟩))

theorem runTagged (i : Fin m) (g : Machine X V (Q i) (A i) R)
    (d : Driver (Sigma Q) (Option (Sigma A)) W) (s : R) :
    d.run (tagged i g).step s = (restrict i d).run g.step s := by
  induction d generalizing s with
  | stop => rfl
  | ask q f ih =>
    cases h : select i q with
    | none =>
      simp only [Driver.run, tagged, restrict, h]
      exact ih none s
    | some r =>
      simp only [Driver.run, tagged, restrict, h]
      exact ih _ _

theorem executeTagged (i : Fin m) (g : Machine X V (Q i) (A i) R)
    (x : X) (d : Driver (Sigma Q) (Option (Sigma A)) W) :
    (tagged i g).execute x d = g.execute x (restrict i d) :=
  funext fun w => runTagged i g d (g.start x w)

theorem taggedLocal [Fintype V] (i : Fin m) {r : Machine X V (Q i) (A i) R}
    {u : Machine X V (Q i) (A i) U} (h : Local lam W r u) :
    Local lam W (tagged i r) (tagged i u) := by
  intro x d
  rw [executeTagged, executeTagged]
  exact h x (restrict i d)

variable (b : Family m X Ω Q A S T)

def bank : Bank m X (Sigma Q) (Option (Sigma A)) Ω S T where
  real i := tagged i (b.real i)
  ideal i := tagged i (b.ideal i)

/-- Security against even a scheduler that addresses packets with
inconsistent identifiers. -/
theorem taggedComposition [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (h : ∀ i, Local lam W (b.real i) (b.ideal i)) (ρ : Lottery)
    (schedule : ρ.Sample → Scheduler m X (Sigma Q) (Option (Sigma A)) W)
    (test : W → Prop) [DecidablePred test] :
    |b.bank.probability ρ schedule (fun _ => .real) test -
      b.bank.probability ρ schedule (fun _ => .ideal) test| ≤ (m:ℝ) * (1 / (2:ℝ)^lam) :=
  b.bank.composition (fun i => taggedLocal i (h i)) ρ schedule test

abbrev Bundle (Q : Fin m → Type) := ∀ i, Option (Q i)

/-- The native scheduler assigns a request of type Q i to identifier i
and receives an option of type A i. All answers to a dispatch arrive
together before the scheduler chooses its next move. -/
inductive Schedule (m : ℕ) (X : Type) (Q A : Fin m → Type) (W : Type)
| stop (out : W)
| start (i : Fin m) (x : X) (next : Bool → Schedule m X Q A W)
| dispatch (q : Bundle Q) (next : Bundle A → Schedule m X Q A W)

namespace Schedule

def send (i : Fin m) (q : Q i) (next : Option (A i) → Schedule m X Q A W) :
    Schedule m X Q A W :=
  .dispatch (Function.update (fun _ => none) i (some q)) (fun a => next (a i))

def global (q : ∀ i, Q i) (next : Bundle A → Schedule m X Q A W) : Schedule m X Q A W :=
  .dispatch (fun i => some (q i)) next

/-- A joint notification followed by a joint read, with no scheduling
decision between the two. This permits corruption interfaces in which
the notification itself returns no data. -/
def notifyAndRead (notify read : Bundle Q) (next : Bundle A → Schedule m X Q A W) :
    Schedule m X Q A W :=
  .dispatch notify (fun _ => .dispatch read next)

def encode (q : Bundle Q) : Fin m → Option (Sigma Q) := fun i =>
  (q i).map (Sigma.mk i)

def wrap (a : Bundle A) : Fin m → Option (Option (Sigma A)) := fun i =>
  (a i).map fun r => some ⟨i,r⟩

def decode (a : Fin m → Option (Option (Sigma A))) : Bundle A := fun i =>
  (a i).join.bind (select i)

theorem decode_wrap (a : Bundle A) : decode (wrap a) = a := by
  funext i
  cases h : a i <;> simp [decode, wrap, h, select_self]

def compile : Schedule m X Q A W → Scheduler m X (Sigma Q) (Option (Sigma A)) W
| .stop out => .stop out
| .start i x next => .start i x (fun fresh => compile (next fresh))
| .dispatch q next => .dispatch (encode q) (fun a => compile (next (decode a)))

end Schedule

/-! ## Direct execution at the local types -/

def boot (i : Fin m) (side : Side) (x : X) (w : Ω i) : S i ⊕ T i :=
  match side with
  | .real => .inl ((b.real i).start x w)
  | .ideal => .inr ((b.ideal i).start x w)

def step (i : Fin m) (s : S i ⊕ T i) (q : Q i) : (S i ⊕ T i) × A i :=
  match s with
  | .inl r =>
    let z := (b.real i).step r q
    (.inl z.1, z.2)
  | .inr t =>
    let z := (b.ideal i).step t q
    (.inr z.1, z.2)

def route (i : Fin m) (s : Option (S i ⊕ T i)) (q : Option (Q i)) :
    Option (S i ⊕ T i) × Option (A i) :=
  match s, q with
  | some u, some r =>
    let z := b.step i u r
    (some z.1, some z.2)
  | _, _ => (s, none)

def tick (s : Bank.Store S T) (q : Bundle Q) : Bank.Store S T × Bundle A :=
  (fun i => (b.route i (s i) (q i)).1, fun i => (b.route i (s i) (q i)).2)

def run (mode : Fin m → Side) (ω : Bank.Tapes Ω) :
    Schedule m X Q A W → Bank.Store S T → W
| .stop out, _ => out
| .start i x next, s =>
  match s i with
  | none => run mode ω (next true) (Function.update s i (some (b.boot i (mode i) x (ω i))))
  | some _ => run mode ω (next false) s
| .dispatch q next, s =>
  let z := b.tick s q
  run mode ω (next z.2) z.1

def execute (mode : Fin m → Side) (d : Schedule m X Q A W) (ω : Bank.Tapes Ω) : W :=
  b.run mode ω d (fun _ => none)

theorem compileBoot (i : Fin m) (side : Side) (x : X) (w : Ω i) :
    b.bank.boot i side x w = b.boot i side x w := by
  cases side <;> rfl

theorem compileRoute (i : Fin m) (s : Option (S i ⊕ T i)) (q : Option (Q i)) :
    b.bank.route i s (q.map (Sigma.mk i)) =
      ((b.route i s q).1, (b.route i s q).2.map fun a => some ⟨i,a⟩) := by
  cases s with
  | none => cases q <;> rfl
  | some u =>
    cases q with
    | none => rfl
    | some req =>
      cases u <;> simp only [Option.map_some, Bank.route, Bank.step, bank, rightTag, route, step]

theorem compileTick (s : Bank.Store S T) (q : Bundle Q) :
    b.bank.tick s (Schedule.encode q) = ((b.tick s q).1, Schedule.wrap (b.tick s q).2) := by
  apply Prod.ext <;> funext i <;>
    simp only [Bank.tick, tick, Schedule.encode, Schedule.wrap, compileRoute]

/-- Compiling a whole schedule preserves stateful interaction at every
dispatch. This equality holds pointwise, before counting tapes. -/
theorem compileRun (mode : Fin m → Side) (ω : Bank.Tapes Ω)
    (d : Schedule m X Q A W) (s : Bank.Store S T) :
    b.bank.run mode ω d.compile s = b.run mode ω d s := by
  induction d generalizing s with
  | stop => rfl
  | start i x next ih =>
    rw [Schedule.compile, Bank.run, run, compileBoot]
    cases h : s i with
    | none => exact ih true _
    | some _ => exact ih false _
  | dispatch q next ih =>
    simp only [Schedule.compile, Bank.run, run, compileTick, Schedule.decode_wrap]
    exact ih _ _

theorem compileExecute (mode : Fin m → Side) (d : Schedule m X Q A W) :
    b.bank.execute mode d.compile = b.execute mode d :=
  funext fun ω => b.compileRun mode ω d (fun _ => none)

variable [∀ i, Fintype (Ω i)]

def probability (ρ : Lottery) (schedule : ρ.Sample → Schedule m X Q A W)
    (mode : Fin m → Side) (test : W → Prop) [DecidablePred test] : ℝ :=
  ρ.mean fun c => System.frequency (b.execute mode (schedule c)) test

theorem compileProbability (ρ : Lottery) (schedule : ρ.Sample → Schedule m X Q A W)
    (mode : Fin m → Side) (test : W → Prop) [DecidablePred test] :
    b.bank.probability ρ (fun c => (schedule c).compile) mode test =
      b.probability ρ schedule mode test := by
  simp only [Bank.probability, probability, compileExecute]

/-- Every identifier may use a different circuit, threshold, party
set and alphabet. The same error exponent applies to every session. -/
theorem composition [∀ i, Nonempty (Ω i)] (h : ∀ i, Local lam W (b.real i) (b.ideal i))
    (ρ : Lottery) (schedule : ρ.Sample → Schedule m X Q A W)
    (test : W → Prop) [DecidablePred test] :
    |b.probability ρ schedule (fun _ => .real) test -
      b.probability ρ schedule (fun _ => .ideal) test| ≤ (m:ℝ) * (1 / (2:ℝ)^lam) := by
  rw [← compileProbability, ← compileProbability]
  exact b.taggedComposition h ρ _ test

end Family
end CRTActive.Network
