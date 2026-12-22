module
public import Adaptive.Starts

/-!
# Registration and global corruption across live sessions

A public naming map identifies each local participant with one global
party. The registry accepts at most one submission per owner before
the public start. It stores no session tape. Missing inputs become zero.
Corruption is permanent and is checked against every named session,
including those still accepting registrations.

At start the scheduler sends all previous notifications before returning
control. A global disclosure first notifies every affected live session,
then reads them all in a second dispatch. The external continuation sees
one tuple, including the available inputs of the registered sessions.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Population
open Network CRTActive.Composition
open scoped Classical
attribute [local instance] Description.finite Description.dec

variable {m k lam : ℕ} {Q A W V : Type}
  {menu : Fin k → Description lam}

/-- Global party identifiers can be shared across any subset of the
session descriptions. Each assignment within a session is injective. -/
abbrev Names (menu : Fin k → Description lam) (m : ℕ) :=
  Fin m → (j : Fin k) → (Fin (menu j).d.n ↪ ℕ)

structure Registry (m k : ℕ) where
  choice : Fin m → Option (Fin k) := fun _ => none
  live : Finset (Fin m) := ∅
  entries : Fin m → ℕ → Option Circuit.Wires := fun _ _ => none
  corrupt : Finset ℕ := ∅

variable (names : Names menu m)

def group (r : Finset ℕ) (i : Fin m) (j : Fin k) : Roster (menu j).d :=
  Finset.univ.filter fun a => names i j a ∈ r

theorem mem_group {r : Finset ℕ} {i : Fin m} {j : Fin k} {a : Fin (menu j).d.n} :
    a ∈ group names r i j ↔ names i j a ∈ r := by simp [group]

def locate (i : Fin m) (j : Fin k) (p : ℕ) : Option (Fin (menu j).d.n) :=
  if h : ∃ a, names i j a = p then some h.choose else none

theorem located (i : Fin m) (j : Fin k) (p : ℕ) (a : Fin (menu j).d.n) :
    locate names i j p = some a ↔ names i j a = p := by
  unfold locate
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => (names i j).injective (h.choose_spec.trans e.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨a,e⟩)

theorem outside {i : Fin m} {j : Fin k} {p : ℕ} (e : locate names i j p = none)
    (r : Finset ℕ) : group names (insert p r) i j = group names r i j := by
  ext a
  have ne : names i j a ≠ p := fun h => by rw [(located names i j p a).mpr h] at e; contradiction
  simp [mem_group, ne]

theorem inside {i : Fin m} {j : Fin k} {p : ℕ} {a : Fin (menu j).d.n}
    (e : locate names i j p = some a) (r : Finset ℕ) :
    group names (insert p r) i j = insert a (group names r i j) := by
  rw [← (located names i j p a).mp e]
  ext b
  simp [mem_group, (names i j).injective.eq_iff]

def admissible (g : Registry m k) (r : Finset ℕ) : Prop :=
  ∀ i j, g.choice i = some j → (group names r i j).card ≤ (menu j).t

def active (g : Registry m k) (i : Fin m) : Option (Fin k) :=
  if i ∈ g.live then g.choice i else none

def owner (i : Fin m) (j : Fin k) (slot : ℕ) : ℕ :=
  names i j ((menu j).spec.owner slot)

def length (i : Fin m) (j : Fin k) (p : ℕ) : ℕ :=
  ((Finset.range (menu j).d.inputs).filter fun l => owner names i j l = p).card

/-- All slots that do not belong to this owner are masked, including
any unused coordinates of the supplied wire function. -/
def restrict (i : Fin m) (j : Fin k) (p : ℕ) (x : Circuit.Wires) : Circuit.Wires :=
  fun l => if l < (menu j).d.inputs ∧ owner names i j l = p then x l else 0

def register (g : Registry m k) (i : Fin m) (j : Fin k) (p : ℕ)
    (x : Circuit.Wires) : Registry m k :=
  {g with entries :=
    Function.update g.entries i (Function.update (g.entries i) p (some (restrict names i j p x)))}

def input (g : Registry m k) (i : Fin m) (j : Fin k) : Circuit.Wires := fun l =>
  if l < (menu j).d.inputs then
    ((g.entries i (owner names i j l)).getD (fun _ => 0)) l
  else 0

theorem missing {g : Registry m k} {i : Fin m} {j : Fin k} {l : ℕ}
    (empty : g.entries i (owner names i j l) = none) : input names g i j l = 0 := by
  simp [input, empty]

theorem registered (g : Registry m k) (i : Fin m) (j : Fin k) (p : ℕ) (x : Circuit.Wires) :
    (register names g i j p x).entries i p = some (restrict names i j p x) := by
  simp [register]

theorem readsRegistered {g : Registry m k} {i : Fin m} {j : Fin k} {p l : ℕ}
    (x : Circuit.Wires) (hl : l < (menu j).d.inputs) (own : owner names i j l = p) :
    input names (register names g i j p x) i j l = x l := by
  simp [input, hl, own, registered, restrict]

theorem otherEntries {g : Registry m k} {i u : Fin m} {j : Fin k} {p b : ℕ}
    (x : Circuit.Wires) (ne : u ≠ i ∨ b ≠ p) :
    (register names g i j p x).entries u b = g.entries u b := by
  by_cases e : u = i
  · simp [e, register, ne.resolve_left (not_not.mpr e)]
  · simp [register, e]

/-- Registration cannot bypass a closed deadline or replace a previous
owner submission. -/
def accept (g : Registry m k) (i : Fin m) (j : Fin k) (p : ℕ) (x : Circuit.Wires) :
    Option (Registry m k) :=
  if g.choice i = some j ∧ i ∉ g.live ∧ g.entries i p = none ∧
      (locate names i j p).isSome then some (register names g i j p x) else none

theorem oneTime {g : Registry m k} {i : Fin m} {p : ℕ} (j : Fin k) (x : Circuit.Wires)
    (full : g.entries i p ≠ none) : accept names g i j p x = none := by
  simp [accept, full]

theorem closed {g : Registry m k} {i : Fin m} (j : Fin k) (p : ℕ) (x : Circuit.Wires)
    (done : i ∈ g.live) : accept names g i j p x = none := by
  simp [accept, done]

/-- Ordinary requests exclude the two privileged state operations.
Ports let the same registry serve a more detailed packet interface. -/
inductive Ordinary (γ : Type)
| advance (p : Payload γ)
| answer (allow : Bool)
| inspect

structure Ports (menu : Fin k → Description lam) (Q : Type) where
  ordinary : ∀ j, Ordinary (menu j).γ → Q
  notify : ∀ j, Fin (menu j).d.n → Q
  read : ∀ j, Fin (menu j).d.n → Q

inductive Event (menu : Fin k → Description lam) (m : ℕ)
| enroll (i : Fin m) (j : Fin k)
| supply (i : Fin m) (j : Fin k) (party : ℕ) (x : Circuit.Wires)
| ready (i : Fin m) (party : ℕ)
| start (i : Fin m)
| act (i : Fin m) (j : Fin k) (q : Ordinary (menu j).γ)
| disclose (party : ℕ)

structure Exposure (A : Type) where
  original : Option Circuit.Wires
  state : Option A

inductive Reply (m : ℕ) (A : Type)
| accepted (ok : Bool)
| status (ready : Bool) (count : ℕ)
| answer (a : Option A)
| disclosed (all : Fin m → Exposure A)

abbrev Outside (menu : Fin k → Description lam) (m : ℕ) (A W : Type) :=
  Driver (Event menu m) (Reply m A) W

abbrev Procedure (m k : ℕ) (Q A V : Type) :=
  Scheduler m (Fin k × Circuit.Wires) Q A V

variable (ports : Ports menu Q)

def batch (op : ∀ j, Fin (menu j).d.n → Q) (g : Registry m k) (p : ℕ) :
    Fin m → Option Q := fun i =>
  match active g i with
  | none => none
  | some j => (locate names i j p).map (op j)

theorem batchParticipant {g : Registry m k} {i : Fin m} {j : Fin k}
    (op : ∀ j, Fin (menu j).d.n → Q) (live : active g i = some j)
    (a : Fin (menu j).d.n) :
    batch names op g (names i j a) i = some (op j a) := by
  simp only [batch, live, (located names i j _ a).mpr rfl, Option.map_some]

theorem batchDormant {g : Registry m k} {i : Fin m}
    (op : ∀ j, Fin (menu j).d.n → Q) (empty : active g i = none) (p : ℕ) :
    batch names op g p i = none := by rw [batch, empty]

def expose (g : Registry m k) (p : ℕ) (a : Fin m → Option A) (i : Fin m) : Exposure A :=
  ⟨g.entries i p, a i⟩

/-- Every session processes the notification before any session answers
a read. The first dispatch's return value is private to the controller. -/
def disclose (g : Registry m k) (p : ℕ) :
    Procedure m k Q A (Registry m k × Reply m A) :=
  if admissible names g (insert p g.corrupt) then
    .dispatch (batch names ports.notify g p) fun _ =>
    .dispatch (batch names ports.read g p) fun a =>
    .stop ({g with corrupt := insert p g.corrupt}, .disclosed (expose g p a))
  else .stop (g, .accepted false)

def initial (i : Fin m) (j : Fin k) : List (Fin (menu j).d.n) →
    Procedure m k Q A V → Procedure m k Q A V
| [], rest => rest
| a::as, rest => .send i (ports.notify j a) (fun _ => initial i j as rest)

def perform (g : Registry m k) : Event menu m →
    Procedure m k Q A (Registry m k × Reply m A)
| .enroll i j =>
  if i ∉ g.live ∧ g.choice i = none ∧ (group names g.corrupt i j).card ≤ (menu j).t then
    .stop ({g with choice := Function.update g.choice i (some j)}, .accepted true)
  else .stop (g, .accepted false)
| .supply i j p x =>
  match accept names g i j p x with
  | some h => .stop (h, .accepted true)
  | none => .stop (g, .accepted false)
| .ready i p =>
  match g.choice i with
  | some j => .stop (g, .status (g.entries i p).isSome (length names i j p))
  | none => .stop (g, .status false 0)
| .start i =>
  if i ∈ g.live then .stop (g, .accepted false)
  else match g.choice i with
    | none => .stop (g, .accepted false)
    | some j =>
      .start i (j, input names g i j) fun ok =>
        if ok then initial ports i j (group names g.corrupt i j).toList
          (.stop ({g with live := insert i g.live}, .accepted true))
        else .stop (g, .accepted false)
| .act i j q =>
  if active g i = some j then
    .send i (ports.ordinary j q) (fun a => .stop (g, .answer a))
  else .stop (g, .accepted false)
| .disclose p => disclose names ports g p

/-! ## Compiling the outside driver -/

def chain (h : V → Procedure m k Q A W) :
    Procedure m k Q A V → Procedure m k Q A W
| .stop v => h v
| .start i x f => .start i x (fun ok => chain h (f ok))
| .dispatch q f => .dispatch q (fun a => chain h (f a))

def compile : Outside menu m A W → Registry m k → Procedure m k Q A W
| .stop w, _ => .stop w
| .ask e f, g => chain (fun z => compile (f z.2) z.1) (perform names ports g e)

def schedule (d : Outside menu m A W) : Procedure m k Q A W :=
  compile names ports d {}

variable {Ω S T : Fin m → Type}

/-- The store is retained internally so that the next activation
uses the actual state of every local machine. -/
def run (b : Bank m (Fin k × Circuit.Wires) Q A Ω S T)
    (mode : Fin m → Side) (ω : Bank.Tapes Ω) :
    Procedure m k Q A V → Bank.Store S T → Bank.Store S T × V
| .stop v, s => (s, v)
| .start i x f, s =>
  match s i with
  | some _ => run b mode ω (f false) s
  | none => run b mode ω (f true) (Function.update s i (some (b.boot i (mode i) x (ω i))))
| .dispatch q f, s =>
  let z := b.tick s q
  run b mode ω (f z.2) z.1

variable (b : Bank m (Fin k × Circuit.Wires) Q A Ω S T)
  (mode : Fin m → Side) (ω : Bank.Tapes Ω)

theorem runChain (h : V → Procedure m k Q A W)
    (d : Procedure m k Q A V) (s : Bank.Store S T) :
    b.run mode ω (chain h d) s =
      let z := run b mode ω d s
      b.run mode ω (h z.2) z.1 := by
  induction d generalizing s with
  | stop => rfl
  | start i x f ih =>
    simp only [chain, Bank.run, run]
    cases s i <;> exact ih _ _
  | dispatch q f ih => exact ih _ _

def execution : Outside menu m A W → Registry m k → Bank.Store S T →
    Bank.Store S T × Registry m k × W
| .stop out, g, s => (s, g, out)
| .ask e f, g, s =>
  let z := run b mode ω (perform names ports g e) s
  execution (f z.2.2) z.2.1 z.1

theorem compile_eq (d : Outside menu m A W) (g : Registry m k) (s : Bank.Store S T) :
    b.run mode ω (compile names ports d g) s = (execution names ports b mode ω d g s).2.2 := by
  induction d generalizing g s with
  | stop => rfl
  | ask e f ih =>
    rw [compile, runChain]
    exact ih _ _ _

theorem dormantDisclosure {g : Registry m k} {p : ℕ} {i : Fin m}
    (ok : admissible names g (insert p g.corrupt)) (before : i ∉ g.live)
    (s : Bank.Store S T) :
    ∃ a, (run b mode ω (perform names ports g (.disclose p)) s).2.2 = .disclosed a ∧
      a i = ⟨g.entries i p, none⟩ := by
  have dormant : active g i = none := by simp [active, before]
  simp only [perform, disclose, ite_eq_left ok, run]
  refine ⟨_, rfl, ?_⟩
  simp only [expose, Bank.tick, batchDormant names _ dormant, Bank.route]
  cases s i <;> rfl

theorem security [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (localBound : ∀ i, Local lam W (b.real i) (b.ideal i))
    (ρ : Lottery) (d : ρ.Sample → Outside menu m A W)
    (test : W → Prop) [DecidablePred test] :
    |b.probability ρ (fun u => schedule names ports (d u)) (fun _ => .real) test -
      b.probability ρ (fun u => schedule names ports (d u)) (fun _ => .ideal) test| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) :=
  b.composition localBound ρ _ test

abbrev Command (menu : Fin k → Description lam) := Σ j, (menu j).command
abbrev Answer (menu : Fin k → Description lam) := Option (Σ j, (menu j).result)

def command (j : Description lam) : Ordinary j.γ → j.command
| .advance p => .advance p
| .answer allow => .answer allow
| .inspect => .inspect

def wirePorts (menu : Fin k → Description lam) : Ports menu (Command menu) where
  ordinary j a := ⟨j,command (menu j) a⟩
  notify j i := ⟨j,.notify i⟩
  read j i := ⟨j,.state i⟩

def environment (d : Outside menu m (Answer menu) W) : Environment menu m W :=
  schedule names (wirePorts menu) d

/-- A fresh start uses exactly the registered input. Registrations,
global disclosures and ordinary interactions can be chosen adaptively. -/
theorem adaptiveUC (ρ : Lottery) (d : ρ.Sample → Outside menu m (Answer menu) W)
    (test : W → Prop) [DecidablePred test] :
    |@Bank.probability _ _ _ _ _ _ _ _ (worlds menu m) (fun _ => inferInstance)
        ρ (fun u => environment names (d u)) (fun _ => .real) test _ -
      @Bank.probability _ _ _ _ _ _ _ _ (worlds menu m) (fun _ => inferInstance)
        ρ (fun u => environment names (d u)) (fun _ => .ideal) test _| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) :=
  Wire.adaptiveUC menu ρ _ test

/-! ## Matching the actual local rosters to the registry

The operational statement below requires only four rules for how a
local interface handles rosters. The distance theorem above has no
such hypotheses. -/

structure Rules where
  label : ∀ i, (S i ⊕ T i) → (j : Fin k) → Roster (menu j).d → Prop
  boot : ∀ i mode j x w, label i (b.boot i mode (j,x) w) j ∅
  notify : ∀ i z j r a, label i z j r → (insert a r).card ≤ (menu j).t →
    label i (b.step i z (ports.notify j a)).1 j (insert a r)
  read : ∀ i z j r a, label i z j r → label i (b.step i z (ports.read j a)).1 j r
  ordinary : ∀ i z j r q, label i z j r →
    label i (b.step i z (ports.ordinary j q)).1 j r

variable {ports b} (rules : Rules ports b)

def aligned (r : Finset ℕ) (i : Fin m) (choice : Option (Fin k))
    (slot : Option (S i ⊕ T i)) : Prop :=
  match choice with
  | none => slot = none
  | some j => ∃ z, slot = some z ∧ rules.label i z j (group names r i j)

def Synced (g : Registry m k) (s : Bank.Store S T) : Prop :=
  admissible names g g.corrupt ∧ ∀ i, aligned names rules g.corrupt i (active g i) (s i)

variable {g : Registry m k} {s : Bank.Store S T}

theorem emptySynced : Synced names rules {} (fun _ => none) := by
  constructor
  · intro i j h
    contradiction
  · intro i
    simp [active, aligned]

theorem activeChoice {i : Fin m} {j : Fin k} (h : active g i = some j) :
    g.choice i = some j := by
  unfold active at h
  split at h <;> first | exact h | contradiction

theorem emptyRoute (i : Fin m) (z : Option (S i ⊕ T i)) :
    b.route i z none = (z, none) := by
  cases z <;> rfl

theorem batchAligned (p : ℕ) (ok : admissible names g (insert p g.corrupt))
    (h : Synced names rules g s) (i : Fin m) :
    let z := (b.tick s (batch names ports.notify g p)).1
    aligned names rules (insert p g.corrupt) i (active g i)
      ((b.tick z (batch names ports.read g p)).1 i) := by
  have atI := h.2 i
  simp only [Bank.tick, batch]
  cases a : active g i with
  | none =>
    simp only [emptyRoute]
    rw [a] at atI
    exact atI
  | some j =>
    rw [a] at atI
    obtain ⟨u, hu, before⟩ := atI
    cases e : locate names i j p with
    | none =>
      simp only [e, Option.map_none, emptyRoute, aligned, outside names e]
      exact ⟨u, hu, before⟩
    | some who =>
      have size := ok i j (activeChoice a)
      rw [inside names e] at size
      have now := rules.notify i u j _ who before size
      simp only [hu, e, Option.map_some, Bank.route, aligned, inside names e]
      exact ⟨_, rfl, rules.read _ _ _ _ who now⟩

theorem singleTick {i : Fin m} {z : S i ⊕ T i} (e : s i = some z) (q : Q) :
    (b.tick s (fun j => if j = i then some q else none)).1 =
      Function.update s i (some (b.step i z q).1) := by
  funext j
  by_cases same : j = i
  · subst j
    simp [Bank.tick, e, Bank.route]
  · simp [Bank.tick, same, emptyRoute]

theorem initialRun (i : Fin m) (j : Fin k) (l : List (Fin (menu j).d.n))
    (out : V) {u : S i ⊕ T i} {r : Roster (menu j).d} (s : Bank.Store S T)
    (label : rules.label i u j r) (small : (r ∪ l.toFinset).card ≤ (menu j).t) :
    ∃ z, run b mode ω (initial ports i j l (.stop out)) (Function.update s i (some u)) =
      (Function.update s i (some z), out) ∧ rules.label i z j (r ∪ l.toFinset) := by
  induction l generalizing u r with
  | nil => exact ⟨u, rfl, by simpa using label⟩
  | cons a l ih =>
    have e : insert a r ∪ l.toFinset = r ∪ (a::l).toFinset := by
      ext x
      simp
    rw [← e] at small ⊢
    have bound : (insert a r).card ≤ (menu j).t :=
      (Finset.card_le_card Finset.subset_union_left).trans small
    rw [initial, Scheduler.send, run]
    simp only [singleTick (Function.update_self i (some u) s), Function.update_idem]
    exact ih (rules.notify _ _ _ _ a label bound) small

/-- Starting a fresh slot notifies each previously compromised
participant. No driver activation occurs between these notifications. -/
theorem started {i : Fin m} {j : Fin k}
    (h : Synced names rules g s) (fresh : i ∉ g.live) (chosen : g.choice i = some j) :
    let z := run b mode ω (perform names ports g (.start i)) s
    z.2 = ({g with live := insert i g.live}, .accepted true) ∧
      Synced names rules z.2.1 z.1 := by
  let out : Registry m k × Reply m A := ({g with live := insert i g.live}, .accepted true)
  have empty : s i = none := by simpa [active, fresh, aligned] using h.2 i
  obtain ⟨u, result, label⟩ := initialRun mode ω rules i j (group names g.corrupt i j).toList
    out s (rules.boot i (mode i) j (input names g i j) (ω i))
    (by simpa using h.1 i j chosen)
  simp only [Finset.toList_toFinset, Finset.empty_union] at label
  simp only [perform, ite_eq_right fresh, chosen, run, empty, ite_true]
  rw [result]
  refine ⟨rfl, h.1, ?_⟩
  intro l
  by_cases e : l = i
  · subst l
    simp only [out, active, Finset.mem_insert_self, ite_true, chosen, Function.update_self, aligned]
    exact ⟨u, rfl, label⟩
  · simpa only [out, active, Finset.mem_insert, e, false_or, Function.update_of_ne e] using h.2 l

theorem ordinarySynced {i : Fin m} {j : Fin k} (h : Synced names rules g s)
    (live : active g i = some j) (q : Ordinary (menu j).γ) :
    let z := run b mode ω (perform names ports g (.act i j q)) s
    Synced names rules z.2.1 z.1 := by
  have slot := h.2 i
  rw [live] at slot
  obtain ⟨u, eq, label⟩ := slot
  simp only [perform, ite_eq_left live, Scheduler.send, run, singleTick eq]
  refine ⟨h.1, ?_⟩
  intro l
  by_cases e : l = i
  · subst l
    rw [live, Function.update_self]
    exact ⟨_, rfl, rules.ordinary _ _ _ _ q label⟩
  · rw [Function.update_of_ne e]
    exact h.2 l

theorem enrollmentSynced {i : Fin m} {j : Fin k} (h : Synced names rules g s)
    (fresh : i ∉ g.live) (ok : (group names g.corrupt i j).card ≤ (menu j).t) :
    Synced names rules {g with choice := Function.update g.choice i (some j)} s := by
  constructor
  · intro l z e
    by_cases atI : l = i
    · subst l
      simp only [Function.update_self, Option.some.injEq] at e
      subst z
      exact ok
    · exact h.1 l z (by simpa only [Function.update_of_ne atI] using e)
  · intro l
    by_cases atI : l = i
    · subst l
      simpa [active, fresh] using h.2 i
    · simpa only [active, Function.update_of_ne atI] using h.2 l

/-- After each public activation, every local roster agrees with the
projection of the same global set and respects its own threshold. -/
theorem stepSynced (h : Synced names rules g s) (e : Event menu m) :
    let z := run b mode ω (perform names ports g e) s
    Synced names rules z.2.1 z.1 := by
  cases e with
  | enroll i j =>
    rw [perform]
    split
    · rename_i ok
      exact enrollmentSynced names rules h ok.1 ok.2.2
    · exact h
  | supply i j p x =>
    by_cases ok : g.choice i = some j ∧ i ∉ g.live ∧ g.entries i p = none ∧
        (locate names i j p).isSome
    · simp only [perform, accept, ite_eq_left ok]
      exact h
    · simp only [perform, accept, ite_eq_right ok]
      exact h
  | ready i p =>
    rw [perform]
    split <;> exact h
  | start i =>
    by_cases live : i ∈ g.live
    · rw [perform, ite_eq_left live]
      exact h
    cases chosen : g.choice i with
    | none =>
      simp only [perform, ite_eq_right live, chosen]
      exact h
    | some j => exact (started names mode ω rules h live chosen).2
  | act i j q =>
    by_cases live : active g i = some j
    · exact ordinarySynced names mode ω rules h live q
    · rw [perform, ite_eq_right live]
      exact h
  | disclose p =>
    rw [perform, disclose]
    split
    · rename_i ok
      exact ⟨ok, batchAligned names rules p ok h⟩
    · exact h

theorem executionSynced (d : Outside menu m A W) (h : Synced names rules g s) :
    let z := execution names ports b mode ω d g s
    Synced names rules z.2.1 z.1 := by
  induction d generalizing g s with
  | stop => exact h
  | ask e f ih => exact ih _ (stepSynced names mode ω rules h e)

theorem synchronized (d : Outside menu m A W) :
    let z := execution names ports b mode ω d {} (fun _ => none)
    Synced names rules z.2.1 z.1 :=
  executionSynced names mode ω rules d (emptySynced names rules)

/-! ## The arithmetic and ideal machines obey the roster rules -/

section Interface
open Protocol
variable {γ Z : Type} {d : Sizes Empty} {t s : ℕ} {c : Spec γ d t s}

structure Interface (c : Spec γ d t s) (machine : Spec.Session γ d t s Z) where
  atRoster : Z → Roster d → Prop
  start : ∀ x w, atRoster (machine.start x w) ∅
  send : ∀ a r q, atRoster a r → ∃ v, (machine.step a (.send q)).2 = some v ∧
    atRoster (machine.step a (.send q)).1 r
  expose : ∀ a r i, atRoster a r → i ∉ r → r.card < t →
    atRoster (machine.step a (.expose i)).1 (insert i r)

def realInterface (c : Spec γ d t s) : Interface c c.realMachine where
  atRoster a r := a.2.roster = r
  start _ _ := rfl
  send _ _ _ h := ⟨_, rfl, h⟩
  expose a r i h new small := by
    simp only [Spec.realMachine, Spec.realStep, h, ite_eq_left (And.intro new small)]

def idealInterface (c : Spec γ d t s) [DecidableEq γ] : Interface c c.idealMachine where
  atRoster a r := a.1.roster = r ∧ a.2.state.roster = r
  start _ _ := ⟨rfl, rfl⟩
  send a r q h := by
    refine ⟨_, rfl, ?_, h.2⟩
    exact (c.serviceStable a.1 _).2.1.trans h.1
  expose a r i h new small := by
    simp only [Spec.idealMachine, Spec.idealStep, Spec.simulator, Spec.interpret, Spec.reveal,
      h.1, h.2, ite_eq_left (And.intro new small), Spec.learn]
    exact ⟨trivial, trivial⟩

namespace Interface
variable {machine : Spec.Session γ d t s Z} (L : Interface c machine)
  {r u : Roster d}

def Preserves (f : Exchange c) (r u : Roster d) : Prop :=
  ∀ a, L.atRoster a r →
    let result := f.runState machine.step a
    result.2.1.r = u ∧ L.atRoster result.1 u

theorem pure (book : Book γ d t s) (notice : Notice c) :
    L.Preserves (.stop (book, notice)) book.r book.r :=
  fun _ h => ⟨rfl, h⟩

theorem observe {f : View γ d s → Exchange c}
    (ok : ∀ v, L.Preserves (f v) r u) : L.Preserves (Wire.observe c f) r u := by
  intro a ha
  obtain ⟨v, eq, after⟩ := L.send a r none ha
  simp only [Wire.observe, Driver.runState, eq]
  exact ok v _ after

theorem submit {f : Exchange c} (qs : List (Submission γ d t)) (ok : L.Preserves f r u) :
    L.Preserves (Wire.submit c qs f) r u := by
  induction qs with
  | nil => exact ok
  | cons q qs ih =>
    intro a ha
    exact ih _ (L.send a r (some q) ha).choose_spec.2

theorem decision (book : Book γ d t s) :
    L.Preserves (Wire.revealAnswer c book) book.r book.r :=
  L.observe fun _ => L.pure _ _

theorem perform (king : Fin d.n) (book : Book γ d t s) (p : Payload γ)
    (v : View γ d s) (phase : Stage γ d t) :
    L.Preserves (Wire.perform c king book v p phase) book.r book.r := by
  cases phase with
  | challenge =>
    apply L.submit
    apply L.observe
    intro fresh
    split <;> exact L.pure _ _
  | readDecision => exact L.decision book
  | _ => exact L.pure _ _

theorem continueWith (book : Book γ d t s) (after : Stage γ d t)
    (orders : Orders γ d t s) (v : View γ d s) :
    L.Preserves (Wire.continueWith c book after orders v) book.r book.r := by
  apply L.submit
  cases after with
  | readDecision => exact L.decision book
  | _ => exact L.pure _ _

theorem read (king : Fin d.n) (book : Book γ d t s) (i : Fin d.n) :
    L.Preserves (Wire.call c king book (.state i)) book.r book.r := by
  rw [Wire.call, Wire.disclose]
  split
  · apply L.observe
    intro v
    split <;> exact L.pure _ _
  · exact L.pure _ _

theorem act (j : Description lam) {Z : Type}
    {machine : Spec.Session j.γ j.d j.t j.s Z} (L : Interface j.spec machine)
    (book : Book j.γ j.d j.t j.s) (q : Ordinary j.γ) :
    L.Preserves (Wire.call j.spec j.king book (command j q)) book.r book.r := by
  cases q with
  | inspect =>
    rw [command, Wire.call]
    split <;> exact L.pure _ _
  | advance p =>
    rw [command, Wire.call]
    split
    · exact L.observe fun v => L.perform j.king book p v _
    · exact L.pure _ _
    · exact L.pure _ _
  | answer allow =>
    rw [command, Wire.call]
    split
    · split
      · exact L.observe fun v => L.continueWith book _ _ v
      · exact L.pure _ _
    · exact L.pure _ _
    · exact L.pure _ _

theorem notify (king : Fin d.n) (book : Book γ d t s) (i : Fin d.n)
    (small : (insert i book.r).card ≤ t) :
    L.Preserves (Wire.call c king book (.notify i)) book.r (insert i book.r) := by
  rw [Wire.call, Wire.notify]
  by_cases old : i ∈ book.r
  · rw [Finset.insert_eq_of_mem old, ite_eq_right (by simp [old])]
    exact L.pure _ _
  · rw [Finset.card_insert_of_notMem old] at small
    have room : book.r.card < t := small
    rw [ite_eq_left (And.intro old room)]
    intro a h
    exact ⟨rfl, L.expose a book.r i h old room⟩

end Interface
end Interface

/-- A real session records the global projection in the public book
and in the arithmetic machine. An ideal session also records it in
the vault, independently of the simulator's memory. -/
inductive Matching (menu : Fin k → Description lam) :
    ((Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated)) →
    (j : Fin k) → Roster (menu j).d → Prop
| real (j : Fin k) (a : (menu j).state) (r : Roster (menu j).d)
    (book : a.2.1.r = r) (internal : (realInterface (menu j).spec).atRoster a.2.2 r) :
    Matching menu (.inl ⟨j,a⟩) j r
| ideal (j : Fin k) (a : (menu j).simulated) (r : Roster (menu j).d)
    (book : a.2.1.r = r) (internal : (idealInterface (menu j).spec).atRoster a.2.2 r) :
    Matching menu (.inr ⟨j,a⟩) j r

def Transition (j : Description lam) (r u : Roster j.d) (q : j.command) : Prop :=
  ∀ {Z : Type} {machine : Spec.Session j.γ j.d j.t j.s Z} (L : Interface j.spec machine)
    (book : Book j.γ j.d j.t j.s), book.r = r →
      L.Preserves (Wire.call j.spec j.king book q) r u

theorem matchingStep (i : Fin m) {j : Fin k} {r u : Roster (menu j).d}
    {z : (Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated)}
    (q : (menu j).command) (h : Matching menu z j r) (t : Transition (menu j) r u q) :
    Matching menu ((worlds menu m).step i z ⟨j,q⟩).1 j u := by
  cases h with
  | real j a r book internal =>
    have e := t (realInterface (menu j).spec) a.2.1 book a.2.2 internal
    simp only [Bank.step, worlds, activate, Family.rightTag]
    exact .real _ _ _ e.1 e.2
  | ideal j a r book internal =>
    have e := t (idealInterface (menu j).spec) a.2.1 book a.2.2 internal
    simp only [Bank.step, worlds, activate, Family.rightTag]
    exact .ideal _ _ _ e.1 e.2

def wireRules (menu : Fin k → Description lam) (m : ℕ) :
    Rules (wirePorts menu) (worlds menu m) where
  label _ := Matching menu
  boot i side j x w := by
    cases side with
    | real => exact .real _ _ _ rfl rfl
    | ideal => exact .ideal _ _ _ rfl ⟨rfl,rfl⟩
  notify i z j r a h room := by
    apply matchingStep i (.notify a) h
    intro Z machine L book eq
    subst r
    exact L.notify _ _ _ room
  read i z j r a h := by
    apply matchingStep i (.state a) h
    intro Z machine L book eq
    subst r
    exact L.read _ _ _
  ordinary i z j r q h := by
    apply matchingStep i (command (menu j) q) h
    intro Z machine L book eq
    subst r
    exact Interface.act _ L _ _

theorem synchronizedWorlds (mode : Fin m → Side)
    (w : Bank.Tapes (fun _ : Fin m => ∀ j, (menu j).paddedTape))
    (d : Outside menu m (Answer menu) W) :
    let z := execution names (wirePorts menu) (worlds menu m) mode w d {} (fun _ => none)
    Synced names (wireRules menu m) z.2.1 z.1 :=
  synchronized names mode w (wireRules menu m) d

/-! ## What the registry retains across an arbitrary continuation -/

structure Extends (g h : Registry m k) : Prop where
  chosen : ∀ i j, g.choice i = some j → h.choice i = some j
  running : g.live ⊆ h.live
  corrupt : g.corrupt ⊆ h.corrupt
  kept : ∀ i p x, g.entries i p = some x → h.entries i p = some x
  frozen : ∀ i ∈ g.live, h.entries i = g.entries i

theorem Extends.refl (g : Registry m k) : Extends g g :=
  ⟨fun _ _ => id, Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ => id, fun _ _ => rfl⟩

theorem Extends.trans {u v : Registry m k} (a : Extends g u) (b : Extends u v) : Extends g v :=
  ⟨fun i j e => b.chosen i j (a.chosen i j e),
    a.running.trans b.running, a.corrupt.trans b.corrupt,
    fun i p x e => b.kept i p x (a.kept i p x e),
    fun i h => (b.frozen i (a.running h)).trans (a.frozen i h)⟩

theorem Extends.inputs {u : Registry m k} (e : Extends g u) {i : Fin m}
    (j : Fin k) (live : i ∈ g.live) : input names u i j = input names g i j := by
  funext l
  simp [input, e.frozen i live]

theorem Extends.register {i : Fin m} {p : ℕ} (j : Fin k) (x : Circuit.Wires)
    (before : i ∉ g.live) (empty : g.entries i p = none) :
    Extends g (Population.register names g i j p x) := by
  refine ⟨fun _ _ => id, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_⟩
  · intro u b y old
    have ne : u ≠ i ∨ b ≠ p := by
      by_contra! eq
      rw [eq.1, eq.2, empty] at old
      contradiction
    rw [otherEntries names x ne, old]
  · intro u hu
    funext b
    exact otherEntries names x (.inl (fun eq => before (eq ▸ hu)))

theorem initialResult (i : Fin m) (j : Fin k) (l : List (Fin (menu j).d.n))
    (out : V) (s : Bank.Store S T) :
    (run b mode ω (initial ports i j l (.stop out)) s).2 = out := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem stepExtends (e : Event menu m) :
    Extends g (run b mode ω (perform names ports g e) s).2.1 := by
  cases e with
  | enroll i j =>
    rw [perform]
    split
    · rename_i ok
      refine ⟨?_, Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ => id, fun _ _ => rfl⟩
      intro u z old
      have ne : u ≠ i := fun eq => by rw [eq,ok.2.1] at old; contradiction
      simpa only [run, Function.update_of_ne ne] using old
    · exact Extends.refl _
  | supply i j p x =>
    by_cases ok : g.choice i = some j ∧ i ∉ g.live ∧ g.entries i p = none ∧
        (locate names i j p).isSome
    · simp only [perform, accept, ite_eq_left ok]
      exact Extends.register names j x ok.2.1 ok.2.2.1
    · simp only [perform, accept, ite_eq_right ok]
      exact Extends.refl _
  | ready i p =>
    rw [perform]
    split <;> exact Extends.refl _
  | start i =>
    rw [perform]
    split
    · exact Extends.refl _
    split
    · exact Extends.refl _
    rw [run]
    cases e : s i with
    | some u => exact Extends.refl _
    | none =>
      simp only [ite_true, initialResult]
      exact ⟨fun _ _ => id, Finset.subset_insert _ _, Finset.Subset.refl _,
        fun _ _ _ => id, fun _ _ => rfl⟩
  | act i j q =>
    rw [perform]
    split <;> exact Extends.refl _
  | disclose p =>
    rw [perform, disclose]
    split
    · exact ⟨fun _ _ => id, Finset.Subset.refl _, Finset.subset_insert _ _,
        fun _ _ _ => id, fun _ _ => rfl⟩
    · exact Extends.refl _

theorem executionExtends (d : Outside menu m A W) :
    Extends g (execution names ports b mode ω d g s).2.1 := by
  induction d generalizing g s with
  | stop => exact Extends.refl _
  | ask e f ih =>
    exact (stepExtends names mode ω e).trans (ih _)

theorem readiness {i : Fin m} {j : Fin k} (p : ℕ) (chosen : g.choice i = some j) :
    perform (A := A) names ports g (.ready i p) =
      .stop (g, .status (g.entries i p).isSome (length names i j p)) := by
  simp only [perform, chosen]

theorem liveDisclosure {i : Fin m} {j : Fin k} (a : Fin (menu j).d.n)
    {u : S i ⊕ T i} (activeSlot : active g i = some j) (stored : s i = some u)
    (ok : admissible names g (insert (names i j a) g.corrupt)) :
    let p := names i j a
    let notified := (b.step i u (ports.notify j a)).1
    ∃ all, (run b mode ω (perform names ports g (.disclose p)) s).2.2 = .disclosed all ∧
      all i = ⟨g.entries i p, some (b.step i notified (ports.read j a)).2⟩ := by
  simp only [perform, disclose, ite_eq_left ok, run]
  refine ⟨_, rfl, ?_⟩
  simp only [expose, Bank.tick, batchParticipant names _ activeSlot a, stored, Bank.route]

/-! ## Distance for the operational execution, including the registry -/

open Replay

def observation [ft : ∀ i, Fintype (Ω i)]
    (ρ : Lottery) (d : ρ.Sample → Outside menu m A W)
    (test : W → Prop) [DecidablePred test] : ℝ :=
  ρ.mean fun u => System.frequency
    (fun w => (execution names ports b mode w (d u) {} (fun _ => none)).2.2) test

theorem observed [∀ i, Fintype (Ω i)] (ρ : Lottery) (d : ρ.Sample → Outside menu m A W)
    (test : W → Prop) [DecidablePred test] :
    observation (b := b) (ports := ports) names mode ρ d test =
      b.probability ρ (fun u => schedule names ports (d u)) mode test := by
  unfold observation Bank.probability
  congr 1
  funext u
  have e : b.execute mode (schedule names ports (d u)) =
      fun w => (execution names ports b mode w (d u) {} (fun _ => none)).2.2 :=
    funext fun w => compile_eq names ports b mode w (d u) {} _
  rw [e]

theorem operationalUC (ρ : Lottery) (d : ρ.Sample → Outside menu m (Answer menu) W)
    (test : W → Prop) [DecidablePred test] :
    |observation (b := worlds menu m) (ports := wirePorts menu)
        (ft := fun _ => inferInstance) names (fun _ => .real) ρ d test -
      observation (b := worlds menu m) (ports := wirePorts menu)
        (ft := fun _ => inferInstance) names (fun _ => .ideal) ρ d test| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) := by
  rw [observed, observed]
  exact adaptiveUC names ρ d test

/-! ## Counting starts independently of pending registrations

The outside driver names any of `n` identifiers. It can collect inputs
or request a disclosure at any identifier before that identifier starts.
A successful start takes the next unused tape out of a budget of `m`.
The two indices need not be in the same order. -/

namespace Allocation
variable {n : ℕ}

structure Map (n m : ℕ) where
  used : ℕ
  within : used ≤ m
  slot : Fin n → Option (Fin m)
  name : Fin m → Option (Fin n)
  inverse : ∀ i p, slot i = some p ↔ name p = some i
  free : ∀ p, name p = none ↔ used ≤ p.val

def empty : Map n m := ⟨0,Nat.zero_le _,fun _ => none,fun _ => none,
  fun _ _ => by simp,fun _ => by simp⟩

variable (a : Map n m)

def allocate (i : Fin n) (h : a.slot i = none ∧ a.used < m) : Map n m where
  used := a.used + 1
  within := h.2
  slot := Function.update a.slot i (some ⟨a.used,h.2⟩)
  name := Function.update a.name ⟨a.used,h.2⟩ (some i)
  inverse j p := by
    let next : Fin m := ⟨a.used,h.2⟩
    have unused : a.name next = none := (a.free next).mpr le_rfl
    by_cases eq : j = i
    · subst j
      by_cases atP : p = next
      · subst p
        simp [next]
      · rw [Function.update_self,Function.update_of_ne atP,← a.inverse]
        change some next = some p ↔ a.slot i = some p
        simp only [h.1,Option.some.injEq,Ne.symm atP,reduceCtorEq]
    · by_cases atP : p = next
      · subst p
        rw [Function.update_of_ne eq,Function.update_self,a.inverse,unused]
        simp [Ne.symm eq]
      · rw [Function.update_of_ne eq,Function.update_of_ne atP,a.inverse]
  free p := by
    by_cases eq : p = ⟨a.used,h.2⟩
    · subst p
      simp
    · have ne : p.val ≠ a.used := fun e => eq (Fin.ext e)
      rw [Function.update_of_ne eq,a.free]
      omega

def send (q : Fin n → Option Q) (p : Fin m) : Option Q := (a.name p).bind q

def collect (z : Fin m → Option A) (i : Fin n) : Option A := (a.slot i).bind z

theorem roundTrip (q : Fin n → Option Q) {i : Fin n} {p : Fin m}
    (h : a.slot i = some p) : send a q p = q i := by
  simp [send,(a.inverse i p).mp h]

def route : Environment menu n W → Map n m → Environment menu m W
| .stop w, _ => .stop w
| .start i x next, f =>
    if h : f.slot i = none ∧ f.used < m then
      .start ⟨f.used,h.2⟩ x (fun ok => route (next ok) (if ok then allocate f i h else f))
    else route (next false) f
| .dispatch q next, f =>
    .dispatch (send f q) (fun ans => route (next (collect f ans)) f)

abbrev Store (menu : Fin k → Description lam) (n : ℕ) :=
  Fin n → Option ((Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated))

abbrev Tapes (menu : Fin k → Description lam) (m : ℕ) :=
  Fin m → ∀ j, (menu j).paddedTape

variable (tapes : Tapes menu m)

/-- Run directly in the larger address space. Dispatch sees precisely
those sessions that have already started. Only start reads a tape. -/
def direct : Environment menu n W → Map n m → Store menu n → W
| .stop w, _, _ => w
| .start i x next, f, state =>
    if h : f.slot i = none ∧ f.used < m then
      let j : Fin m := ⟨f.used,h.2⟩
      let z := (worlds menu n).boot i (mode j) x (tapes j)
      direct (next true) (allocate f i h) (Function.update state i (some z))
    else direct (next false) f state
| .dispatch q next, f, state =>
    let z := (worlds menu n).tick state q
    direct (next z.2) f z.1

def clear (state : Store menu m) : Prop :=
  ∀ p, a.used ≤ p.val → state p = none

theorem freeAfterStart (state : Store menu m) (ok : clear a state)
    (i : Fin n) (h : a.slot i = none ∧ a.used < m)
    (z : (Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated)) :
    clear (allocate a i h) (Function.update state ⟨a.used,h.2⟩ (some z)) := by
  intro p hp
  change a.used + 1 ≤ p.val at hp
  have ne : p ≠ ⟨a.used,h.2⟩ := fun eq => by subst p; simp at hp
  rw [Function.update_of_ne ne]
  exact ok _ (by omega)

theorem afterStart (state : Store menu m) (i : Fin n)
    (h : a.slot i = none ∧ a.used < m)
    (z : (Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated)) :
    collect (allocate a i h) (Function.update state ⟨a.used,h.2⟩ (some z)) =
      Function.update (collect a state) i (some z) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [collect,allocate]
  · simp only [collect,allocate,Function.update_of_ne eq]
    cases u : a.slot j with
    | none => rfl
    | some p =>
      have active := (a.inverse j p).mp u
      have ne : p ≠ ⟨a.used,h.2⟩ := by
        intro e
        subst p
        rw [(a.free _).mpr le_rfl] at active
        contradiction
      simp [ne]

theorem freeAfterDispatch (state : Store menu m) (ok : clear a state)
    (q : Fin n → Option (Command menu)) :
    clear a ((worlds menu m).tick state (send a q)).1 := by
  intro p hp
  simp [Bank.tick,ok p hp,Bank.route]

theorem afterDispatch (state : Store menu m) (q : Fin n → Option (Command menu)) :
    let z := (worlds menu m).tick state (send a q)
    (worlds menu n).tick (collect a state) q = (collect a z.1, collect a z.2) := by
  apply Prod.ext <;> funext i <;> simp only [Bank.tick,collect]
  all_goals
    cases h : a.slot i with
    | none => rfl
    | some p =>
      simp only [Option.bind_some,roundTrip a q h]
      cases q i <;> cases state p with
      | none => rfl
      | some s => cases s <;> rfl

theorem route_eq (d : Environment menu n W) (state : Store menu m) (ok : clear a state) :
    (worlds menu m).run mode tapes (route d a) state =
      direct mode tapes d a (collect a state) := by
  induction d generalizing a state with
  | stop => rfl
  | start i x next ih =>
    by_cases h : a.slot i = none ∧ a.used < m
    · rw [route, direct, dite_eq_left h, dite_eq_left h]
      simp only [Bank.run,ok ⟨a.used,h.2⟩ le_rfl,ite_true]
      rw [ih true _ _ (freeAfterStart a state ok i h _),afterStart]
      cases mode ⟨a.used,h.2⟩ <;> rfl
    · rw [route, direct, dite_eq_right h, dite_eq_right h]
      exact ih false _ _ ok
  | dispatch q next ih =>
    rw [route, direct, Bank.run, afterDispatch a state q]
    exact ih _ _ _ (freeAfterDispatch a state ok q)

theorem execute_eq (d : Environment menu n W) :
    (worlds menu m).execute mode (route d empty) tapes =
      direct mode tapes d empty (fun _ => none) :=
  route_eq mode empty tapes d _ (fun _ _ => rfl)

variable (labels : Names menu n)

def probability (ρ : Lottery) (d : ρ.Sample → Outside menu n (Answer menu) W)
    (test : W → Prop) [DecidablePred test] : ℝ :=
  letI : ∀ _ : Fin m, Fintype (∀ j, (menu j).paddedTape) := fun _ => inferInstance
  ρ.mean fun u => System.frequency
    (fun w => direct mode w (environment labels (d u)) empty (fun _ => none)) test

theorem probability_eq (ρ : Lottery) (d : ρ.Sample → Outside menu n (Answer menu) W)
    (test : W → Prop) [DecidablePred test] :
    probability mode labels ρ d test =
    @Bank.probability _ _ _ _ _ _ _ _ (worlds menu m) (fun _ => inferInstance)
      ρ (fun u => route (environment labels (d u)) empty) mode test _ := by
  let _ : ∀ _ : Fin m, Fintype (∀ j, (menu j).paddedTape) := fun _ => inferInstance
  unfold probability Bank.probability
  dsimp only
  congr 1
  funext u
  exact congrArg (fun f => System.frequency f test)
    (funext fun w => (execute_eq mode w (environment labels (d u))).symm)

/-- The statistical loss counts starts even when the outside driver
registers many more sessions, postpones their activation or changes
their start order after observing earlier sessions. Once the budget
is exhausted the start request is refused without touching a tape. -/
theorem adaptiveStarts (m : ℕ) (ρ : Lottery) (d : ρ.Sample → Outside menu n (Answer menu) W)
    (test : W → Prop) [DecidablePred test] :
    |probability (fun _ : Fin m => .real) labels ρ d test -
      probability (fun _ : Fin m => .ideal) labels ρ d test| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) := by
  rw [probability_eq, probability_eq]
  exact Wire.adaptiveUC menu ρ _ test

end Allocation
/-! ## Contents of the joint disclosure -/

section Contents
open Protocol

theorem readable {γ Z : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
    (king : Fin d.n) (machine : Spec.Session γ d t s Z) (state : Z)
    (book : Book γ d t s) (j : Fin d.n) (member : j ∈ book.r)
    (v : View γ d s) (seen : (machine.step state (.send none)).2 = some v)
    (present : ∃ e, v.1 j = some e) :
    ∃ e mail, (((protocol c king).wrap machine).step (book,state) (.state j)).2 =
      .disclosure e mail := by
  obtain ⟨e,eq⟩ := present
  simp only [Client.wrap,protocol,Wire.call,Wire.disclose,ite_eq_left member,
    Wire.observe,Driver.runState,seen,eq]
  exact ⟨_,_,rfl⟩

theorem stateResponse (i : Fin m) {j : Fin k} {r : Roster (menu j).d}
    {z : (Σ j, (menu j).state) ⊕ (Σ j, (menu j).simulated)}
    (a : Fin (menu j).d.n) (h : Matching menu z j r) (here : a ∈ r) :
    ∃ e mail, ((worlds menu m).step i z ((wirePorts menu).read j a)).2 =
      some ⟨j,(.disclosure e mail,none)⟩ := by
  cases h with
  | real j v r book internal =>
    let c := (menu j).spec
    have inside : a ∈ v.2.1.r := by rw [book]; exact here
    have roster : v.2.2.2.roster = r := internal
    obtain ⟨e,ms,eq⟩ := readable c (menu j).king c.realMachine v.2.2 v.2.1 a inside
      (c.realView v.2.2.1 v.2.2.2) rfl
      (by simp only [Spec.realView,Spec.exposedView,roster,ite_eq_left here]; exact ⟨_,rfl⟩)
    refine ⟨e,ms,?_⟩
    simp only [Bank.step,worlds,activate,wirePorts,Family.rightTag,extend,real]
    rw [eq]
    rfl
  | ideal j v r book internal =>
    let c := (menu j).spec
    have inside : a ∈ v.2.1.r := by rw [book]; exact here
    have roster : v.2.2.2.state.roster = r := internal.2
    obtain ⟨e,ms,eq⟩ := readable c (menu j).king c.idealMachine v.2.2 v.2.1 a inside
      (c.simulatedView v.2.2.2) rfl
      (by simp only [Spec.simulatedView,Spec.exposedView,roster,ite_eq_left here]; exact ⟨_,rfl⟩)
    refine ⟨e,ms,?_⟩
    simp only [Bank.step,worlds,activate,wirePorts,Family.rightTag,extend,ideal]
    rw [eq]
    rfl

/-- The same single reply contains the retained record of every live
participant and only the original registration for dormant sessions. -/
theorem jointDisclosure (w : Allocation.Tapes menu m) (p : ℕ)
    {state : Allocation.Store menu m} (ok : Synced names (wireRules menu m) g state)
    (room : admissible names g (insert p g.corrupt)) :
    ∃ all, (run (worlds menu m) mode w
          (perform names (wirePorts menu) g (.disclose p)) state).2.2 = .disclosed all ∧
      (∀ i ∉ g.live, all i = ⟨g.entries i p,none⟩) ∧
      (∀ i j, active g i = some j → ∀ a, names i j a = p →
        ∃ e mail, all i = ⟨g.entries i p, some (some ⟨j,(.disclosure e mail,none)⟩)⟩) := by
  obtain ⟨ans,eq⟩ : ∃ all, (run (worlds menu m) mode w
      (perform names (wirePorts menu) g (.disclose p)) state).2.2 = .disclosed all := by
    simp only [perform,disclose,ite_eq_left room,run]
    exact ⟨_,rfl⟩
  refine ⟨ans,eq,?_,?_⟩
  · intro i dormant
    obtain ⟨actual,h,read⟩ :=
      dormantDisclosure names (wirePorts menu) (worlds menu m) mode w room dormant state
    rw [Reply.disclosed.inj (eq.symm.trans h)]
    exact read
  · intro i j live a id
    subst p
    have now := ok.2 i
    rw [live] at now
    obtain ⟨s,stored,label⟩ := now
    have size := room i j (activeChoice live)
    rw [inside names ((located names i j _ a).mpr rfl)] at size
    have notified := (wireRules menu m).notify i s j _ a label size
    obtain ⟨e,mail,msg⟩ := stateResponse i a notified (Finset.mem_insert_self _ _)
    obtain ⟨actual,h,read⟩ :=
      liveDisclosure (ports := wirePorts menu) (b := worlds menu m) names mode w a live stored room
    rw [Reply.disclosed.inj (eq.symm.trans h),read,msg]
    exact ⟨e,mail,rfl⟩

end Contents
end CRTActive.Hybrid.Wire.Population
