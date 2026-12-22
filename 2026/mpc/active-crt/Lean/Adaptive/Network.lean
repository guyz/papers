module

public import Adaptive.Driver

/-!
# A live network of independent interactive sessions

A start activates an unused session. The outside driver can select the
next start, its input, the recipients and values of ordinary requests,
a joint request such as global corruption, or termination as a function
of earlier answers. A dispatch updates the addressed local machines
before returning one tuple of answers. A machine can keep its state
after delivery and answer further requests.

Fixing all but one of the independent tapes compiles this network into
a single interactive driver. The compilation executes other machines
on their fixed tapes as the conversation proceeds. It never reads the
selected tape and never prescribes the selected machine's answers.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay CRTActive.Composition

variable {X Ω Q A S T W : Type} {lam m : ℕ}

/-- A context may terminate before the selected session starts. -/
inductive Context (X Q A W : Type)
| absent (out : W)
| started (input : X) (driver : Driver Q A W)

def Context.run (c : Context X Q A W) (g : Machine X Ω Q A S) (ω : Ω) : W :=
  match c with
  | .absent w => w
  | .started x d => g.execute x d ω

theorem Context.localBound [Fintype Ω] (c : Context X Q A W)
    {real : Machine X Ω Q A S} {ideal : Machine X Ω Q A T}
    (h : Local lam W real ideal) :
    System.TV lam (c.run ideal) (c.run real) := by
  cases c with
  | absent w =>
    have same (f : Ω → W) : System.TV lam f f := by
      intro test _
      simp
    exact same (fun _ => w)
  | started x d => exact h x d

/-- At a start the Boolean indicates whether the identifier was unused.
A dispatch supplies one optional request per identifier. The continuation
receives all answers at once. An inactive identifier returns none. -/
inductive Scheduler (m : ℕ) (X Q A W : Type)
| stop (out : W)
| start (i : Fin m) (x : X) (next : Bool → Scheduler m X Q A W)
| dispatch (q : Fin m → Option Q) (next : (Fin m → Option A) → Scheduler m X Q A W)

def Scheduler.send (i : Fin m) (q : Q) (next : Option A → Scheduler m X Q A W) :
    Scheduler m X Q A W :=
  .dispatch (fun j => if j = i then some q else none) (fun answers => next (answers i))

def Scheduler.global (q : Fin m → Q) (next : (Fin m → Option A) → Scheduler m X Q A W) :
    Scheduler m X Q A W :=
  .dispatch (fun j => some (q j)) next

/-- The public allocation is a finite family of identifiers. Initial
inputs are selected at start time, before any read of the local tape. -/
structure Bank (m : ℕ) (X Q A : Type) (Ω S T : Fin m → Type) where
  real : ∀ i, Machine X (Ω i) Q A (S i)
  ideal : ∀ i, Machine X (Ω i) Q A (T i)

namespace Bank
variable {Ω S T : Fin m → Type} (b : Bank m X Q A Ω S T)

abbrev Store (S T : Fin m → Type) := ∀ j, Option (S j ⊕ T j)
abbrev Tapes (Ω : Fin m → Type) := ∀ j, Ω j
abbrev Outside (Ω : Fin m → Type) (i : Fin m) := ∀ j : {j // j ≠ i}, Ω j.val

/-- Only start consults the mode. Thereafter the stored local state
determines which transition is used. -/
def boot (i : Fin m) (side : Side) (x : X) (ω : Ω i) : S i ⊕ T i :=
  match side with
  | .real => .inl ((b.real i).start x ω)
  | .ideal => .inr ((b.ideal i).start x ω)

def step (i : Fin m) (s : S i ⊕ T i) (q : Q) : (S i ⊕ T i) × A :=
  match s with
  | .inl u =>
    let r := (b.real i).step u q
    (.inl r.1, r.2)
  | .inr v =>
    let r := (b.ideal i).step v q
    (.inr r.1, r.2)

def cell (i : Fin m) (side : Side) : Machine X (Ω i) Q A (S i ⊕ T i) :=
  ⟨b.boot i side, b.step i⟩

theorem left (i : Fin m) (d : Driver Q A W) (s : S i) :
    d.run (b.step i) (.inl s) = d.run (b.real i).step s := by
  induction d generalizing s with
  | stop => rfl
  | ask q next ih => exact ih _ _

theorem right (i : Fin m) (d : Driver Q A W) (s : T i) :
    d.run (b.step i) (.inr s) = d.run (b.ideal i).step s := by
  induction d generalizing s with
  | stop => rfl
  | ask q next ih => exact ih _ _

theorem cellLocal (i : Fin m) [Fintype (Ω i)] (h : Local lam W (b.real i) (b.ideal i)) :
    Local lam W (b.cell i .real) (b.cell i .ideal) := by
  intro x d
  have e₁ : (b.cell i .real).execute x d = (b.real i).execute x d :=
    funext fun ω => b.left i d ((b.real i).start x ω)
  have e₂ : (b.cell i .ideal).execute x d = (b.ideal i).execute x d :=
    funext fun ω => b.right i d ((b.ideal i).start x ω)
  rw [e₁, e₂]
  exact h x d

def route (i : Fin m) (s : Option (S i ⊕ T i)) (q : Option Q) :
    Option (S i ⊕ T i) × Option A :=
  match s, q with
  | some u, some v =>
    let z := b.step i u v
    (some z.1, some z.2)
  | _, _ => (s, none)

def tick (s : Store S T) (q : Fin m → Option Q) : Store S T × (Fin m → Option A) :=
  (fun j => (b.route j (s j) (q j)).1, fun j => (b.route j (s j) (q j)).2)

/-- Each transition occurs on the actual current state. The outside
driver may interleave sessions at every transition. -/
def run (mode : Fin m → Side) (ω : Tapes Ω) :
    Scheduler m X Q A W → Store S T → W
| .stop w, _ => w
| .start j x next, s =>
  match s j with
  | some _ => run mode ω (next false) s
  | none => run mode ω (next true) (Function.update s j (some (b.boot j (mode j) x (ω j))))
| .dispatch q next, s =>
  let z := b.tick s q
  run mode ω (next z.2) z.1

def execute (mode : Fin m → Side) (d : Scheduler m X Q A W) (ω : Tapes Ω) : W :=
  b.run mode ω d (fun _ => none)

theorem tick_update (i : Fin m) (s : Store S T) (u : Option (S i ⊕ T i))
    (q : Fin m → Option Q) :
    b.tick (Function.update s i u) q =
      (Function.update (b.tick s q).1 i (b.route i u (q i)).1,
       Function.update (b.tick s q).2 i (b.route i u (q i)).2) := by
  apply Prod.ext <;> funext j <;> by_cases h : j = i
  all_goals first | subst j; simp [tick] | simp [tick,h]

/-- All coordinates except the selected one are available to the
compiler. They have the same modes in the two adjacent hybrids. -/
def omitTape (i : Fin m) (ω : Tapes Ω) : Outside Ω i := fun j => ω j.val

def otherStart (i : Fin m) (outside : Outside Ω i) (j : Fin m) (hj : j ≠ i) (x : X) :
    S j ⊕ T j :=
  b.boot j (if j.val < i.val then .ideal else .real) x (outside ⟨j,hj⟩)

/-- After the selected start, query the selected machine whenever it
receives a request. Retain all other sessions and their pending answers
in the continuation. The compiler ignores coordinate i in its store. -/
def active (i : Fin m) (outside : Outside Ω i) :
    Scheduler m X Q A W → Store S T → Driver Q A W
| .stop w, _ => .stop w
| .start j x next, s =>
  if h : j = i then active i outside (next false) s
  else match s j with
    | some _ => active i outside (next false) s
    | none => active i outside (next true)
        (Function.update s j (some (b.otherStart i outside j h x)))
| .dispatch q next, s =>
  let z := b.tick s q
  match q i with
  | none => active i outside (next (Function.update z.2 i none)) z.1
  | some req => .ask req fun a =>
      active i outside (next (Function.update z.2 i (some a))) z.1

/-- Until the selected start the outside driver sees only the replies
of the other sessions. In particular it can decide to stop entirely. -/
def waiting (i : Fin m) (outside : Outside Ω i) :
    Scheduler m X Q A W → Store S T → Context X Q A W
| .stop w, _ => .absent w
| .start j x next, s =>
  if h : j = i then .started x (b.active i outside (next true) s)
  else match s j with
    | some _ => waiting i outside (next false) s
    | none => waiting i outside (next true)
        (Function.update s j (some (b.otherStart i outside j h x)))
| .dispatch q next, s =>
  let z := b.tick s q
  waiting i outside (next (Function.update z.2 i none)) z.1

def isolate (i : Fin m) (outside : Outside Ω i) (d : Scheduler m X Q A W) :
    Context X Q A W :=
  b.waiting i outside d (fun _ => none)

/-- Replacing the selected state in the physical network by a live
interactive interface preserves every observation, including after
the selected service has delivered its output. -/
theorem runActive (i : Fin m) (side : Side) (ω : Tapes Ω)
    (d : Scheduler m X Q A W) (s : Store S T) (u : S i ⊕ T i) :
    b.run (profile i side) ω d (Function.update s i (some u)) =
      (b.active i (omitTape i ω) d s).run (b.step i) u := by
  induction d generalizing s u with
  | stop => rfl
  | start j x next ih =>
    by_cases hj : j = i
    · subst j
      simp only [run, active, Function.update_self]
      exact ih false s u
    · rw [run, active, Function.update_of_ne hj, dite_eq_right hj]
      cases h : s j with
      | some _ => exact ih false s u
      | none =>
        rw [Function.update_comm (Ne.symm hj)]
        simp only [otherStart, omitTape, profile, ite_eq_right hj]
        exact ih true _ u
  | dispatch q next ih =>
    cases h : q i with
    | none =>
      simp only [run, active, tick_update, h, route]
      exact ih _ _ _
    | some r =>
      simp only [run, active, tick_update, h, route, Driver.run]
      exact ih _ _ _

/-- Before the selected start the context can be computed without
reading its tape or even inspecting its mode. -/
theorem runWaiting (i : Fin m) (side : Side) (ω : Tapes Ω)
    (d : Scheduler m X Q A W) (s : Store S T) :
    b.run (profile i side) ω d (Function.update s i none) =
      (b.waiting i (omitTape i ω) d s).run (b.cell i side) (ω i) := by
  induction d generalizing s with
  | stop => rfl
  | start j x next ih =>
    by_cases hj : j = i
    · subst j
      simp only [run, waiting, Function.update_self, Function.update_idem]
      rw [show profile i side i = side by simp [profile]]
      exact b.runActive i side ω (next true) s (b.boot i side x (ω i))
    · rw [run, waiting, Function.update_of_ne hj, dite_eq_right hj]
      cases h : s j with
      | some _ => exact ih false s
      | none =>
        rw [Function.update_comm (Ne.symm hj)]
        simp only [otherStart, omitTape, profile, ite_eq_right hj]
        exact ih true _
  | dispatch q next ih =>
    simp only [run, waiting, tick_update, route]
    exact ih _ _

/-- The response equation follows from the execution rules and is
pointwise in all tapes, with no security hypothesis. -/
theorem response (i : Fin m) (side : Side) (ω : Tapes Ω) (d : Scheduler m X Q A W) :
    b.execute (profile i side) d ω =
      (b.isolate i (omitTape i ω) d).run (b.cell i side) (ω i) := by
  have e := b.runWaiting i side ω d (fun _ => none)
  rw [Function.update_eq_self i (fun j => (none : Option (S j ⊕ T j)))] at e
  exact e

variable [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Count over the independent tapes of the actual execution. The
outside lottery may include any joint distribution of adversarial and
environmental choices, including auxiliary input. -/
def probability (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W)
    (mode : Fin m → Side) (test : W → Prop) [DecidablePred test] : ℝ :=
  ρ.mean fun c => System.frequency (b.execute mode (schedule c)) test

/-- Conditioning only on outside tapes retains a fresh selected tape.
Start time and input need no independence hypothesis. -/
theorem isolateFrequency (i : Fin m) (side : Side) (d : Scheduler m X Q A W)
    (test : W → Prop) [DecidablePred test] :
    System.frequency (b.execute (profile i side) d) test =
      (Lottery.uniform (Outside Ω i)).mean fun outside =>
        System.frequency ((b.isolate i outside d).run (b.cell i side)) test := by
  let e := (Equiv.piSplitAt i Ω).trans (Equiv.prodComm _ _)
  rw [splitFrequency e]
  apply congrArg (Lottery.mean _)
  funext outside
  apply congrArg (fun f => System.frequency f test)
  funext u
  rw [b.response]
  change (b.isolate i (e (e.symm (outside,u))).1 d).run (b.cell i side)
    (e (e.symm (outside,u))).2 = _
  rw [e.apply_symm_apply]

/-- At one hybrid step, the only security hypothesis concerns the
selected live machine and an arbitrary local interactive driver. -/
theorem adjacent (i : Fin m) (h : Local lam W (b.real i) (b.ideal i))
    (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W) (test : W → Prop)
    [DecidablePred test] :
    |b.probability ρ schedule (profile i .real) test -
      b.probability ρ schedule (profile i .ideal) test| ≤ 1 / (2:ℝ)^lam := by
  unfold probability
  refine (ρ.compare (error := fun _ => 1 / (2:ℝ)^lam) ?_).trans_eq (ρ.constant _)
  intro c
  rw [b.isolateFrequency, b.isolateFrequency]
  let rest := Lottery.uniform (Outside Ω i)
  refine (rest.compare (error := fun _ => 1 / (2:ℝ)^lam) ?_).trans_eq (rest.constant _)
  intro outside
  rw [abs_sub_comm]
  exact System.frequencyBound ((b.isolate i outside (schedule c)).localBound (b.cellLocal i h)) test

private theorem telescope (f : Fin (m+1) → ℝ) (ε : ℝ)
    (h : ∀ i : Fin m, |f i.castSucc - f i.succ| ≤ ε) :
    |f 0 - f (Fin.last m)| ≤ (m:ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    apply (abs_sub_le _ (f (Fin.succ 0)) _).trans
    exact add_le_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

/-- Statistical distance between the all-real and all-ideal live
networks. The scheduler is unconstrained apart from termination and
access to session state through the stated interfaces. -/
theorem composition (h : ∀ i, Local lam W (b.real i) (b.ideal i))
    (ρ : Lottery) (schedule : ρ.Sample → Scheduler m X Q A W) (test : W → Prop)
    [DecidablePred test] :
    |b.probability ρ schedule (fun _ => .real) test -
      b.probability ρ schedule (fun _ => .ideal) test| ≤ (m:ℝ) * (1 / (2:ℝ)^lam) := by
  have step (i : Fin m) :
      |b.probability ρ schedule (Concurrent.sequence i.castSucc) test -
        b.probability ρ schedule (Concurrent.sequence i.succ) test| ≤ 1 / (2:ℝ)^lam := by
    rw [Concurrent.sequence_real, Concurrent.sequence_ideal]
    exact b.adjacent i (h i) ρ schedule test
  have th := telescope (fun k => b.probability ρ schedule (Concurrent.sequence k) test) _ step
  have first : Concurrent.sequence (0 : Fin (m+1)) = fun _ => .real := by
    funext i
    simp [Concurrent.sequence]
  have last : Concurrent.sequence (Fin.last m) = fun _ => .ideal := by
    funext i
    simp [Concurrent.sequence, i.isLt]
  rw [first, last] at th
  exact th

end Bank
end CRTActive.Network
