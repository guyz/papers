module
public import Adaptive.Office

/-!
# A stateful ideal service and its interactive simulator

A simulator holds its private tape, the disclosed part of the input,
and the preview supplied at release. The service alone stores the
registered input. It answers an authorized disclosure with the requested
owner's entries and reveals the output once, after the deadline.

The comparison with the reference kernel is an equality for each tape.
It does not use the challenge or box boundary estimates.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Signals Concrete Interaction

variable {γ W : Type} {d : Sizes Empty} {t s : ℕ}

abbrev Request (γ : Type) (d : Sizes Empty) (t : ℕ) :=
  Action d.n (Option (Submission γ d t))

abbrev Reference (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  State d.n (Coins γ d s) (Clock γ d t)

abbrev Session (γ : Type) (d : Sizes Empty) (t s : ℕ) (S : Type) :=
  Network.Machine Circuit.Wires (Coins γ d s) (Request γ d t) (Option (View γ d s)) S

/-! ## Ideal service

The service fixes the roster at enrollment using its own record.
A subsequent preview refers to that deadline even if additional parties
have been disclosed in the meantime. -/

inductive Record (d : Sizes Empty)
| waiting
| enrolled (deadline : Ideal.Deadline d.n)
| granted (deadline : Ideal.Deadline d.n) (y : List ℤ) (decision : Option Bool)

def Record.lock : Record d → Option (Ideal.Deadline d.n)
  | .waiting => none
  | .enrolled a | .granted a .. => some a

def Record.held : Record d → Option (List ℤ)
  | .granted _ y _ => some y
  | _ => none

def Record.delivery : Record d → Option (Option (List ℤ))
  | .granted _ y (some ok) => some (if ok then some y else none)
  | _ => none

structure Vault (d : Sizes Empty) where
  registered : Circuit.Wires
  roster : Roster d
  record : Record d

inductive Command
| idle
| enroll (replacements : Circuit.Wires)
| preview
| decide (deliver : Bool)

variable (c : Spec γ d t s)

/-- There is no replacement roster in the request. The service takes
the current roster from its own state when it accepts enrollment. -/
def service (v : Vault d) : Command → Vault d × Option (List ℤ)
  | .idle => (v, none)
  | .enroll replacements =>
    match v.record with
    | .waiting =>
      ({v with record := .enrolled ⟨c.owner,v.roster,replacements⟩},none)
    | _ => (v,none)
  | .preview =>
    match v.record with
    | .enrolled a =>
      let y := clear c.pub.p (Ideal.effective a v.registered) c.code
      ({v with record := .granted a y none},some y)
    | _ => (v,none)
  | .decide ok =>
    match v.record with
    | .granted a y none => ({v with record := .granted a y (some ok)},none)
    | _ => (v,none)

abbrev Reply (j : Fin d.n) := (i : ℕ) → c.owner i = j → ℤ

/-- The type of a successful answer permits access only to slots
belonging to j. Both freshness and the budget are checked here. -/
def reveal (v : Vault d) (j : Fin d.n) : Vault d × Option (c.Reply j) :=
  if j ∉ v.roster ∧ v.roster.card < t then
    ({v with roster := insert j v.roster},some (fun i _ => v.registered i))
  else (v,none)

theorem revealRecord (v : Vault d) (j : Fin d.n) :
    (c.reveal v j).1.record = v.record ∧ (c.reveal v j).1.registered = v.registered := by
  unfold reveal
  split <;> exact ⟨rfl,rfl⟩

theorem revealRule (v : Vault d) (j : Fin d.n) :
    (c.reveal v j).2 = some (fun i _ => v.registered i) ↔
      j ∉ v.roster ∧ v.roster.card < t := by
  simp only [reveal]
  split <;> simp_all

theorem previewRule (v : Vault d) (u : Command) (y : List ℤ) :
    (c.service v u).2 = some y ↔
      u = .preview ∧ ∃ a, v.record = .enrolled a ∧
        y = clear c.pub.p (Ideal.effective a v.registered) c.code := by
  obtain ⟨x,r,rec⟩ := v
  cases rec with
  | waiting => cases u <;> simp [service]
  | enrolled a => cases u <;> simp [service,eq_comm]
  | granted a z dec => cases dec <;> cases u <;> simp [service]

theorem serviceStable (v : Vault d) (u : Command) :
    let v' := (c.service v u).1
    v'.registered = v.registered ∧ v'.roster = v.roster ∧
    (v.record.lock ≠ none → v'.record.lock = v.record.lock) ∧
    (v.record.held ≠ none → v'.record.held = v.record.held ∧ (c.service v u).2 = none) ∧
    (v.record.delivery ≠ none → v' = v) ∧
    v'.record.held = ((c.service v u).2.or v.record.held) := by
  obtain ⟨x,r,rec⟩ := v
  cases rec with
  | waiting | enrolled =>
    cases u <;> simp [service,Record.lock,Record.held,Record.delivery]
  | granted a y dec =>
    cases dec <;> cases u <;> simp [service,Record.lock,Record.held,Record.delivery]


/-! ## Local observations

Both machines compute the same arithmetic on the input values currently
available to them. On a real release the only output source is the actual
vector on the tape. The simulator uses its stored preview. -/

def exposedView (a : Circuit.Wires) (z : Deck γ) (r : Roster d)
    (j : Fin d.n) : Option (Exposed γ) :=
  if j ∈ r then some {
    coins := fun k => Distribution.rawCoins (z.gate k) j.val
    owned := fun i => if c.owner i = j then some (a i,z.input i) else none
    columns := fun k i slot =>
      Slots.point (Gates.distributions c.pub.p (z.gate k) i) slot % (c.pub.q j.val : ℤ)
    slots := fun i => (a i + c.pub.p*z.input i) % (c.pub.q j.val : ℤ)
  } else none

def shared (a : Circuit.Wires) (z : Deck γ) (b : Batch γ d t) :=
  wires (c.frame b z) c.pub.p a z

def opened (a : Circuit.Wires) (z : Deck γ) (bits : Coin.Bits s) (b : Batch γ d t) :
    Transcript s where
  aux := Signals.aux (c.masks b.mask z) c.code
  products := Signals.main b.z (c.masks b.mask z) (c.shared a z b) c.code
  bits := some bits
  pre := pending (Nat.ofBits bits) b.z (c.masks b.mask z) (c.shared a z b) c.code

def tested (a : Circuit.Wires) (z : Deck γ) (bits : Coin.Bits s) (b : Batch γ d t)
    (de : Diff (K γ d t)) : Transcript s :=
  {c.opened a z bits b with
    last := residuals de (Nat.ofBits bits) b.z b.c (c.masks b.mask z) c.code}

def logFor (a : Circuit.Wires) (z : Deck γ) (bits : Coin.Bits s)
    (release : Batch γ d t → List ℤ × List ℤ) : Clock γ d t → Transcript s
  | .setup => {}
  | .aux m => {aux := Signals.aux (c.masks m z) c.code}
  | .gates b i =>
    {aux := Signals.aux (c.masks b.mask z) c.code
     products := (Signals.main b.z (c.masks b.mask z) (c.shared a z b) c.code).take (Signals.available c.code i)}
  | .coin b => c.opened a z bits b
  | .test b de => c.tested a z bits b de
  | .released b de flag =>
    {c.tested a z bits b de with
      released := (release b).1
      decision := flag.map fun ok => if ok then some (release b).2 else none}

def rawResult (z : Deck γ) (b : Batch γ d t) : List ℤ × List ℤ :=
  let v := Signals.actual b.z (c.masks b.mask z) c.code
  (v,v.map fun i => i % (c.pub.p:ℤ))

def realView (a : Circuit.Wires) (v : Reference γ d t s) : View γ d s :=
  (c.exposedView a (deck v.tape) v.roster,
    c.logFor a (deck v.tape) v.tape.1 (c.rawResult (deck v.tape)) v.stage)

def programmed (a : Circuit.Wires) (z : Deck γ) (T : Roster d)
    (held : Option (List ℤ)) (b : Batch γ d t) : List ℤ × List ℤ :=
  let y := held.getD []
  (returned c.pub.p (c.pub.D (roster T)) y b.z (c.masks b.mask z)
    (c.shared a z b) c.code, y)

structure Memory (γ : Type) (d : Sizes Empty) (t s : ℕ) where
  state : Reference γ d t s
  learned : Circuit.Wires
  held : Option (List ℤ)

def simulatedView (m : Memory γ d t s) : View γ d s :=
  let z := deck m.state.tape
  (c.exposedView m.learned z m.state.roster,
    c.logFor m.learned z m.state.tape.1
      (c.programmed m.learned z m.state.roster m.held) m.state.stage)

/-- The real party state contains its fixed normalized inputs and
tape. There is no ideal-service state or operation in this transition. -/
abbrev RealState (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  Circuit.Wires × Reference γ d t s

def realStep (u : RealState γ d t s) :
    Request γ d t → RealState γ d t s × Option (View γ d s)
  | .send q =>
    let a := c.realView u.1 u.2
    ((u.1,{u.2 with stage := c.update u.2.roster u.2.stage a q}),some a)
  | .expose j =>
    if j ∉ u.2.roster ∧ u.2.roster.card < t then
      ((u.1,{u.2 with roster := insert j u.2.roster}),none)
    else (u,none)

def realMachine : Session γ d t s (RealState γ d t s) where
  start x w := (c.normalize x,⟨∅,.setup,w⟩)
  step := c.realStep

theorem realView_eq (x : Circuit.Wires) (v : Reference γ d t s) :
    c.realView (c.normalize x) v = c.read x univ v.tape v.roster v.stage := by
  obtain ⟨T,h,w⟩ := v
  apply Prod.ext
  · funext i
    simp only [realView,read,exposedView,disclosedAt,partialInput,Ideal.revealAll]
  cases h <;> simp only [realView,read,trace,logFor,inputs,
    shared,opened,tested,preView,testView,released,output,partialInput,
    Ideal.revealAll,ite_true,rawResult]

theorem rawAgreement (x : Circuit.Wires) (v : Reference γ d t s)
    (b : Batch γ d t) :
    c.released x b (deck v.tape) univ = (c.rawResult (deck v.tape) b).1 ∧
    c.output x b (deck v.tape) univ = (c.rawResult (deck v.tape) b).2 := by
  simp [released,output,rawResult]


/-! ## Simulator and one-call interface

A simulator step produces a request and a continuation. The interpreter
runs the request and passes the reply to the continuation. Neither the
request generator nor the continuation receives the service state. -/

def issue : Clock γ d t → Clock γ d t → Command
  | .aux _, .gates b _ => .enroll b.replacements
  | .test .., .released .. => .preview
  | .released _ _ none, .released _ _ (some ok) => .decide ok
  | _, _ => .idle

def phaseFor (bits : Coin.Bits s) (held : Option (List ℤ)) :
    Clock γ d t → Phase (K γ d t)
  | .setup | .aux _ | .gates .. => .early
  | .coin _ => .coin (Nat.ofBits bits)
  | .test _ de => .test (Nat.ofBits bits) de
  | .released _ de _ => .release (Nat.ofBits bits) de (held.getD [])

def planFor (h : Clock γ d t) (bits : Coin.Bits s) (held : Option (List ℤ)) :
    Concrete.Layout γ d.n t :=
  layout h.data.z h.data.c (phaseFor bits held h) c.code

theorem planFor_unique (h : Clock γ d t) (bits : Coin.Bits s) (held : Option (List ℤ)) :
    ((c.planFor h bits held).map Prod.snd).Nodup := by
  rw [planFor,keys]
  exact c.unique

inductive Effect (c : Spec γ d t s)
| post (msg : Command) (out : View γ d s)
    (resume : Option (List ℤ) → Memory γ d t s)
| ask (j : Fin d.n) (resume : Option (c.Reply j) → Memory γ d t s)

abbrev Joint (γ : Type) (d : Sizes Empty) (t s : ℕ) := Vault d × Memory γ d t s

def interpret (v : Vault d) : Effect c → Joint γ d t s × Option (View γ d s)
  | .post u a resume =>
    let y := c.service v u
    ((y.1,resume y.2),some a)
  | .ask j resume =>
    let ans := c.reveal v j
    ((ans.1,resume ans.2),none)

def propose (m : Memory γ d t s) (q : Option (Submission γ d t)) : Effect c :=
  let a := c.simulatedView m
  let h := c.update m.state.roster m.state.stage a q
  .post (issue m.state.stage h) a fun y =>
    {m with state := {m.state with stage := h}, held := y.or m.held}

variable [DecidableEq γ]

/-- This is the forward change of variables extended by the same
total narrowing rule as the reference, including at the boundary. -/
def moveTape (T U : Roster d) (h : Clock γ d t) (w : Coins γ d s)
    (a b : Circuit.Wires) (held : Option (List ℤ)) : Coins γ d s :=
  if legal : T ⊆ U ∧ T.card ≤ t then
    let u := c.pub.setupFin T U legal.1 legal.2
    let r := schedule u (c.frame h.data (deck w)) (c.planFor h w.1 held)
      (c.planFor_unique h w.1 held) a
    let changed := Branch.run r u.D u.nextD a b (deck w)
    Boxed.narrow _ (w.1,Slots.pack d.n d.inputs changed)
  else w

def learn (m : Memory γ d t s) (j : Fin d.n) :
    Option (c.Reply j) → Memory γ d t s
  | none => m
  | some result =>
    let U := insert j m.state.roster
    let b := Ideal.disclose c.owner m.learned j result
    let z := c.moveTape m.state.roster U m.state.stage m.state.tape m.learned b m.held
    ⟨⟨U,m.state.stage,z⟩,b,m.held⟩

def simulator (m : Memory γ d t s) : Request γ d t → Effect c
  | .send q => c.propose m q
  | .expose j => .ask j (c.learn m j)

def idealStep (state : Joint γ d t s) (q : Request γ d t) :=
  c.interpret state.1 (c.simulator state.2 q)

def idealMachine : Session γ d t s (Joint γ d t s) where
  start x w := (⟨c.normalize x,∅,.waiting⟩,⟨⟨∅,.setup,w⟩,fun _ => 0,none⟩)
  step := c.idealStep


/-! ## Pointwise correspondence

The following definitions describe the hidden records associated to a
reference state. They are used only to prove the correspondence. -/

section Correspondence
omit [DecidableEq γ]
variable (x : Circuit.Wires)

def recordFor : Clock γ d t → Record d
  | .setup | .aux _ => .waiting
  | .gates b _ | .coin b | .test b _ => .enrolled (c.deadline b)
  | .released b _ choice => .granted (c.deadline b) (c.ideal x b) choice

def registered (T : Roster d) (h : Clock γ d t) : Vault d :=
  ⟨c.normalize x,T,c.recordFor x h⟩

def memoryFor (v : Reference γ d t s) : Memory γ d t s :=
  ⟨v,c.partialInput x v.roster,(c.recordFor x v.stage).held⟩

def jointFor (v : Reference γ d t s) : Joint γ d t s :=
  (c.registered x v.roster v.stage,c.memoryFor x v)

include c in
theorem noFull {T : Roster d} (small : T.card ≤ t) : T ≠ univ := by
  intro eq
  rw [eq,card_univ,Fintype.card_fin] at small
  have := c.majority
  omega

theorem simulatedView_eq (v : Reference γ d t s) (small : v.roster.card ≤ t) :
    c.simulatedView (c.memoryFor x v) = c.read x v.roster v.tape v.roster v.stage := by
  obtain ⟨T,h,w⟩ := v
  have ne : T ≠ univ := c.noFull small
  apply Prod.ext
  · rfl
  · cases h <;> try rfl
    simp only [simulatedView,memoryFor,recordFor,Record.held,read,logFor,trace,
      released,output,ne,ite_false,programmed,Option.getD_some]
    rfl

theorem decision_eq (v : Reference γ d t s) :
    (c.simulatedView (c.memoryFor x v)).2.decision =
      (c.registered x v.roster v.stage).record.delivery := by
  obtain ⟨T,h,w⟩ := v
  cases h with
  | released b de choice => cases choice <;> rfl
  | _ => rfl

theorem phaseFor_eq (h : Clock γ d t) (bits : Coin.Bits s) :
    phaseFor bits (c.recordFor x h).held h = c.phase x bits h := by
  cases h <;> rfl

theorem planFor_eq (h : Clock γ d t) (bits : Coin.Bits s) :
    c.planFor h bits (c.recordFor x h).held = c.plan x h bits := by
  rw [planFor,phaseFor_eq,plan]

theorem service_eq (T : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) :
    let h' := c.update T h a q
    (c.service (c.registered x T h) (issue h h')).1 = c.registered x T h' := by
  cases q with
  | none =>
    cases h with
    | released b de choice => cases choice <;> rfl
    | _ => rfl
  | some q =>
    cases h with
    | released b de choice => cases choice <;> rfl
    | _ =>
      simp only [update,tick]
      split <;> first | rfl | (split <;> rfl)

theorem held_eq (T : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) :
    let h' := c.update T h a q
    ((c.service (c.registered x T h) (issue h h')).2.or (c.recordFor x h).held) =
      (c.recordFor x h').held := by
  intro h'
  have z := (c.serviceStable (c.registered x T h) (issue h h')).2.2.2.2.2
  rw [show (c.service (c.registered x T h) (issue h h')).1 =
      c.registered x T h' from c.service_eq x T h a q] at z
  exact z.symm

end Correspondence


variable (x : Circuit.Wires)

theorem moveTape_eq (T U : Roster d) (h : Clock γ d t) (w : Coins γ d s) :
    c.moveTape T U h w (c.partialInput x T) (c.partialInput x U) (c.recordFor x h).held =
      c.translate x false T U h w := by
  unfold moveTape translate
  split
  · rename_i legal
    let u := c.pub.setupFin T U legal.1 legal.2
    have eq :
        schedule u (c.frame h.data (deck w)) (c.planFor h w.1 (c.recordFor x h).held)
            (c.planFor_unique h w.1 (c.recordFor x h).held) (c.partialInput x T) =
          schedule u (c.frame h.data (deck w)) (c.plan x h w.1)
            (c.distinct x h w.1) (c.partialInput x T) := by
      congr 1
      exact c.planFor_eq x h w.1
    dsimp only
    rw [eq]
    rfl
  · rfl

theorem send_eq (v : Reference γ d t s) (q : Option (Submission γ d t))
    (small : v.roster.card ≤ t) :
    let a := c.read x v.roster v.tape v.roster v.stage
    let h' := c.update v.roster v.stage a q
    c.idealStep (c.jointFor x v) (.send q) =
      (c.jointFor x {v with stage := h'},some a) := by
  simp only [idealStep,jointFor,simulator,propose,interpret,simulatedView_eq c x v small]
  dsimp only [memoryFor]
  rw [c.service_eq,c.held_eq]

theorem ask_eq (v : Reference γ d t s) (j : Fin d.n) :
    c.idealStep (c.jointFor x v) (.expose j) =
      if j ∉ v.roster ∧ v.roster.card < t then
        let U := insert j v.roster
        (c.jointFor x ⟨U,v.stage,c.translate x false v.roster U v.stage v.tape⟩,none)
      else (c.jointFor x v,none) := by
  simp only [idealStep,jointFor,simulator,interpret,reveal,registered]
  by_cases valid : j ∉ v.roster ∧ v.roster.card < t
  · simp only [valid,not_false_eq_true,and_self,ite_true,learn,memoryFor,partialInput,Ideal.learn]
    have eq := c.moveTape_eq x v.roster (insert j v.roster) v.stage v.tape
    unfold partialInput at eq
    rw [eq]
  · simp only [valid,ite_false,learn]

theorem idealStep_eq (v : Reference γ d t s) (q : Request γ d t)
    (small : v.roster.card ≤ t) :
    let z := (c.kernel x).step true v q
    c.idealStep (c.jointFor x v) q = (c.jointFor x z.1,z.2) := by
  cases q with
  | send msg => exact c.send_eq x v msg small
  | expose j =>
    rw [c.ask_eq]
    simp only [Kernel.step]
    split <;> rfl

theorem realStep_eq (v : Reference γ d t s) (q : Request γ d t) :
    let z := (c.kernel x).step false v q
    c.realStep (c.normalize x,v) q = ((c.normalize x,z.1),z.2) := by
  cases q with
  | send msg =>
    simp only [realStep,realView_eq]
    rfl
  | expose j =>
    simp only [Kernel.step,realStep]
    split <;> rfl


theorem rosterBound (sim : Bool) (v : Reference γ d t s) (q : Request γ d t)
    (small : v.roster.card ≤ t) :
    ((c.kernel x).step sim v q).1.roster.card ≤ t := by
  cases q with
  | send => exact small
  | expose j =>
    rw [Kernel.step]
    split
    · rename_i yes
      change (insert j v.roster).card ≤ t
      rw [card_insert_of_notMem yes.1]
      exact yes.2
    · exact small

/-- A pointwise equality of elementary transitions applies to an
arbitrary branching driver, including one that continues after delivery. -/
theorem compile {S : Type} (sim : Bool) (embed : Reference γ d t s → S)
    (step : S → Request γ d t → S × Option (View γ d s))
    (agree : ∀ v q, v.roster.card ≤ t →
      let z := (c.kernel x).step sim v q
      step (embed v) q = (embed z.1,z.2))
    (driver : Driver γ d t s W) (v : Reference γ d t s) (small : v.roster.card ≤ t) :
    driver.run step (embed v) = driver.run ((c.kernel x).step sim) v := by
  induction driver generalizing v with
  | stop => rfl
  | ask q next ih =>
    rw [Network.Driver.run,Network.Driver.run,agree v q small]
    exact ih _ _ (c.rosterBound x sim v q small)

theorem initial_eq (w : Coins γ d s) :
    c.idealMachine.start x w = c.jointFor x ((c.kernel x).start w) := by
  have empty : c.partialInput x ∅ = fun _ => 0 := by
    funext i
    simp [partialInput,Ideal.known]
  dsimp only [idealMachine,jointFor,memoryFor,Kernel.start]
  rw [empty]
  rfl

theorem idealMachine_eq (driver : Driver γ d t s W) (w : Coins γ d s) :
    c.idealMachine.execute x driver w =
      driver.run ((c.kernel x).step true) ((c.kernel x).start w) := by
  rw [Network.Machine.execute,c.initial_eq]
  exact c.compile x true (c.jointFor x) c.idealStep (c.idealStep_eq x) driver _
    (Nat.zero_le _)

theorem realMachine_eq (driver : Driver γ d t s W) (w : Coins γ d s) :
    c.realMachine.execute x driver w =
      driver.run ((c.kernel x).step false) ((c.kernel x).start w) := by
  exact c.compile x false (fun v => (c.normalize x,v)) c.realStep
    (fun v q _ => c.realStep_eq x v q) driver ((c.kernel x).start w) (Nat.zero_le _)



/-! ## Timing and persistence of the service calls -/

omit [DecidableEq γ] in
theorem requestsPreview (T : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) :
    issue h (c.update T h a q) = .preview ↔
      (∃ b de, h = .test b de) ∧ q ≠ none ∧ passed c.pub.p a.2.last := by
  cases q with
  | none =>
    cases h with
    | released b de choice => cases choice <;> simp [update,issue]
    | _ => simp [update,issue]
  | some u =>
    cases h with
    | released b de choice => cases choice <;> simp [update,tick,issue]
    | _ =>
      simp only [update,tick]
      split_ifs <;> simp_all [issue]

omit [DecidableEq γ] in
theorem requestsEnrollment (T : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) (z : Circuit.Wires) :
    issue h (c.update T h a q) = .enroll z ↔ (∃ m, h = .aux m) ∧
      ∃ u, q = some u ∧ c.Replace T u.inputs ∧ c.Small u.auxiliary ∧ u.inputs = z := by
  cases q with
  | none =>
    cases h with
    | released b de choice => cases choice <;> simp [update,issue]
    | _ => simp [update,issue]
  | some u =>
    cases h with
    | released b de choice => cases choice <;> simp [update,tick,issue]
    | aux m =>
      simp only [update,tick]
      split
      · rename_i ok
        simp [issue,ok.1,ok.2]
      · rename_i no
        simp [issue]
        exact fun a b _ => no ⟨a,b⟩
    | _ =>
      simp only [update,tick]
      split_ifs <;> simp [issue]

def Persists (a b : Vault d) : Prop :=
  b.registered = a.registered ∧
  (a.record.lock ≠ none → b.record.lock = a.record.lock) ∧
  (a.record.held ≠ none → b.record.held = a.record.held) ∧
  (a.record.delivery ≠ none → b.record.delivery = a.record.delivery)

theorem persistentStep (a : Joint γ d t s) (q : Request γ d t) :
    Persists a.1 (c.idealStep a q).1.1 := by
  unfold idealStep
  cases c.simulator a.2 q with
  | post msg out resume =>
    obtain ⟨reg,_,lock,held,done,_⟩ := c.serviceStable a.1 msg
    exact ⟨reg,lock,fun h => (held h).1,fun h =>
      congrArg (fun v => v.record.delivery) (done h)⟩
  | ask j resume =>
    obtain ⟨keep,reg⟩ := c.revealRecord a.1 j
    exact ⟨reg,fun _ => congrArg Record.lock keep,fun _ => congrArg Record.held keep,
      fun _ => congrArg Record.delivery keep⟩

theorem persistentRun (a : Joint γ d t s) (qs : List (Request γ d t)) :
    Persists a.1 (qs.foldl (fun v q => (c.idealStep v q).1) a).1 := by
  induction qs generalizing a with
  | nil => exact ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨r,l,g,u⟩ := c.persistentStep a q
    obtain ⟨r',l',g',u'⟩ := ih (c.idealStep a q).1
    exact ⟨r'.trans r,fun h => (l' (by rw [l h]; exact h)).trans (l h),
      fun h => (g' (by rw [g h]; exact h)).trans (g h),
      fun h => (u' (by rw [u h]; exact h)).trans (u h)⟩

end CRTActive.Hybrid.Spec
