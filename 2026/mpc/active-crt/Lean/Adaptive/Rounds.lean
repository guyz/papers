module
public import Adaptive.Channels

/-!
# Round controller

One command either advances the clock, answers a frozen offer,
notifies a session, or reads a retained record. A fresh invocation
of the controller has no access to the input vector. The same code
drives the honest residue arithmetic and the ideal relay.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Finset Protocol Network Signals Interaction
open Concrete (roster)
open HybridCalls (Frozen Packet Offer Projection BoundLeak)
open scoped Classical
variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

inductive Job (γ : Type) (d : Sizes Empty) (t : ℕ)
| auxiliary
| layer (i : ℕ) (z : Row (K γ d t))
| differences

inductive Stage (γ : Type) (d : Sizes Empty) (t : ℕ)
| masks
| maskCall (atSend : Roster d)
| openToKing (job : Job γ d t)
| respond (job : Job γ d t) (atSend : Roster d) (xs : List ℤ)
| replyCall (job : Job γ d t) (size : ℕ) (ms : Frames)
| inputs (aux : Row (K γ d t))
| inputCall (aux : Row (K γ d t)) (atSend : Roster d)
| challenge
| prelim (de : Diff (K γ d t))
| residual
| release
| reconstruct (atSend : Roster d) (xs : List ℤ)
| ballot (atSend : Roster d) (bit : ℕ → ℤ)
| readDecision

abbrev Orders (γ : Type) (d : Sizes Empty) (t s : ℕ) :=
  Roster d → View γ d s → List (Submission γ d t)

inductive Status (γ : Type) (d : Sizes Empty) (t s : ℕ)
| ready (phase : Stage γ d t)
| awaiting (ok : Bool) (after : Stage γ d t) (orders : Orders γ d t s)
| stopped (out : Option (List ℤ))

structure Book (γ : Type) (d : Sizes Empty) (t s : ℕ) where
  r : Roster d := ∅
  status : Status γ d t s := .ready .masks
  inbox : List (Inbox d) := []
  maskLog : Option (Roster d × Option (MaskMail γ)) := none
  inputLog : Option (Roster d × Option Frames) := none

abbrev Exchange (c : Spec γ d t s) :=
  Driver (Spec.Request γ d t) (Option (View γ d s)) (Book γ d t s × Notice c)

def observe (f : View γ d s → Exchange c) : Exchange c :=
  .ask (.send none) fun
    | some v => f v
    | none => .stop (⟨∅,.stopped none,[],none,none⟩,.outcome none)

def submit (orders : List (Submission γ d t)) (k : Exchange c) : Exchange c :=
  orders.foldr (fun q next => .ask (.send (some q)) fun _ => next) k

/-- A pending batch contains only the honest sends. At completion the
adversarial coordinates become permanent, including on a later veto. -/
def columns (b : Book γ d t s) (j : Fin d.n) (e : Exposed γ) :
    γ → ℕ → Fin 6 → ℤ :=
  fun g i a => match b.maskLog with
  | none => 0
  | some (old, payload) =>
    if i ∈ roster old then
      (payload.map fun m => Slots.point (m g i j.val) a % (c.pub.q j.val : ℤ)).getD 0
    else e.columns g i a

def slots (b : Book γ d t s) (j : Fin d.n) (e : Exposed γ) : ℕ → ℤ :=
  fun i => match b.inputLog with
  | none => 0
  | some (old, payload) =>
    if c.owner i ∈ old then
      (payload.map fun m => m i j.val % (c.pub.q j.val : ℤ)).getD 0
    else e.slots i

def protect (b : Book γ d t s) (j : Fin d.n) (e : Exposed γ) : Exposed γ :=
  {e with columns := columns c b j e, slots := slots c b j e}

def stop (b : Book γ d t s) (out : Option (List ℤ)) : Exchange c :=
  .stop ({b with status := .stopped out},.outcome out)

def announce (b : Book γ d t s) (next : Stage γ d t) (v : View γ d s) : Exchange c :=
  .stop ({b with status := .ready next},.distribution fun i => (v.1 i).map (protect c b i))

def offer (b : Book γ d t s) (msg : Notice c) (ok : Bool)
    (next : Stage γ d t) (orders : Orders γ d t s) : Exchange c :=
  .stop ({b with status := .awaiting ok next orders},msg)

def mail (b : Book γ d t s) (packets : Inbox d) (next : Stage γ d t) : Exchange c :=
  .stop ({b with status := .ready next, inbox := b.inbox ++ [packets]},
    .privateMail (select b.r packets))

def kingData (v : View γ d s) : Job γ d t → List ℤ
| .auxiliary => v.2.aux
| .layer i _ => v.2.products.drop i
| .differences => Adapter.openings c.code v.2.pre

def nextLayer (i : ℕ) (z : Row (K γ d t)) : Stage γ d t :=
  if i < c.code.length then .openToKing (.layer i z) else .challenge

def joinRows (old : Row (K γ d t)) (os : Code (K γ d t)) (msg : Adapter.Replies γ d t) :
    Row (K γ d t) :=
  fun k => if k ∈ ids os then Adapter.readReply c (msg k) else old k

/-- All messages for the layer are committed in one step. The internal
calls install the same array of replies without outside activations. -/
def afterKing (r : Roster d) (king : Fin d.n) (ms : Frames) :
    Job γ d t → Stage γ d t × List (Submission γ d t)
| .auxiliary =>
    let m := replies r king ms c.code
    (.inputs (Adapter.row c m c.code),[])
| .layer i prior =>
    let j := available c.code i
    let os := (c.code.take j).drop i
    let z := joinRows c prior os (replies r king ms os)
    (nextLayer c j z,List.replicate (j-i) {Adapter.blank with ordinary := z})
| .differences =>
    let a := replies r king ms c.code
    let b := replies r king ms c.code c.code.length
    (.prelim (Adapter.pair c a b),[])

def revealAnswer (b : Book γ d t s) : Exchange c :=
  observe c fun v => stop c b ((v.2.decision.getD none).map (Adapter.published c.code))

def continueWith (b : Book γ d t s) (after : Stage γ d t)
    (orders : Orders γ d t s) (v : View γ d s) : Exchange c :=
  submit c (orders b.r v) (match after with
    | .readDecision => revealAnswer c b
    | _ => .stop ({b with status := .ready after},.idle))

/-- A public step sends one slot per instruction before selection
of the marked outputs. An inconsistent private phase uses the full
zero array of this length. This rule is independent of the verdict. -/
def slotArray (xs : List ℤ) : List ℤ :=
  if xs.length = c.code.length then xs else List.replicate c.code.length 0

theorem slotLength (xs : List ℤ) : (slotArray c xs).length = c.code.length := by
  unfold slotArray
  split <;> simp_all

theorem publishedLength {J : Type} (os : Code J) (xs : List ℤ) (size : xs.length = os.length) :
    (Adapter.published os xs).length = (os.filter Instruction.publish).length := by
  induction os generalizing xs with
  | nil => simp [Adapter.published]
  | cons o os ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      have tail := ih xs (Nat.succ.inj size)
      cases flag : o.publish <;> simp [Adapter.published,flag,tail]

theorem residualWidth (r : Roster d) (v : View γ d s) :
    (zeroChecks c r (slotArray c v.2.last)).length = Adapter.blocks t c.code.length d := by
  simp [zeroChecks,slotLength]

theorem releaseWidth (v : View γ d s) :
    (Adapter.published c.code (slotArray c v.2.released)).length =
      (c.code.filter Instruction.publish).length :=
  publishedLength _ _ (slotLength c _)

/-- The real arithmetic clock always supplies all residual slots. -/
theorem residualIdentity (x : Circuit.Wires) (w : Coins γ d s) (r : Roster d)
    (a : Batch γ d t) (de : Diff (K γ d t)) :
    let v := c.read x univ w r (.test a de)
    slotArray c v.2.last = v.2.last := by
  simp [slotArray,Spec.read,Spec.trace,Spec.testView,residuals]

/-- Every real output vector includes the nonpublished positions. -/
theorem releaseIdentity (x : Circuit.Wires) (w : Coins γ d s) (r : Roster d)
    (a : Batch γ d t) (de : Diff (K γ d t)) :
    let v := c.read x univ w r (.released a de none)
    slotArray c v.2.released = v.2.released := by
  simp [slotArray,Spec.read,Spec.trace,Spec.released,Signals.actual]

def perform (king : Fin d.n) (b : Book γ d t s) (v : View γ d s) (p : Payload γ) :
    Stage γ d t → Exchange c
| .masks => announce c {b with maskLog := some (b.r,none)} (.maskCall b.r) v
| .maskCall old =>
    let P := pack c old b.r v p
    let batch := fun (j : γ) (i : Fin d.n) (k : Fin 4) => Adapter.maskOffer c P j i.val k v
    offer c {b with maskLog := some (old,some p.masks)} (.masks batch)
      (decide (∀ j i k, (batch j i k).eligible = true))
      (.openToKing .auxiliary) (fun _ _ => [Adapter.setup c P])
| .openToKing job =>
    let zs := kingData c v job
    let sent := gather zs b.r {p with king := fun _ _ => 0}
    mail c b (inKing c king zs.length sent) (.respond job b.r zs)
| .respond job old zs =>
    let full := gather zs old p
    let answer := returnRows c king b.r full p
    let history := b.inbox ++ [inKing c king zs.length full]
    mail c {b with inbox := history} (fromKing c zs.length answer)
      (.replyCall job zs.length answer)
| .replyCall job n ms =>
    let offers := kingCheck c b.r king ms n
    let act := afterKing c b.r king ms job
    offer c b (.bounds offers) (eligible offers) act.1 (fun _ _ => act.2)
| .inputs aux => announce c {b with inputLog := some (b.r,none)} (.inputCall aux b.r) v
| .inputCall aux old =>
    let P := pack c old b.r v p
    let offers := (List.range d.inputs).map fun i => Adapter.inputOffer c P i v
    offer c {b with inputLog := some (old,some p.shares)} (.bounds offers) (eligible offers) (nextLayer c 0 (fun _ => 0))
      (fun _ here => [{Adapter.blank with inputs := Adapter.replacement c P here, auxiliary := aux}])
| .challenge =>
    submit c [Adapter.blank] (observe c fun fresh =>
      match fresh.2.bits with
      | none => stop c b none
      | some a => offer c b (.coin a) true (.openToKing .differences) (fun _ _ => []))
| .prelim de =>
    let zs := Adapter.concatenate (Adapter.differences de c.code v.2.pre)
    let offers := zeroChecks c b.r zs
    offer c b (.zero offers) (eligible offers) .residual
      (fun _ _ => [{Adapter.blank with de := de}])
| .residual =>
    let offers := zeroChecks c b.r (slotArray c v.2.last)
    offer c b (.zero offers) (eligible offers) .release (fun _ _ => [Adapter.blank])
| .release =>
    let xs := Adapter.published c.code (slotArray c v.2.released)
    let sends := receive c b.r xs {p with terminal := fun _ _ _ => 0}
    mail c b sends (.reconstruct b.r xs)
| .reconstruct old xs =>
    let bit := flag c old xs p
    let posted := flagPackets b.r bit {p with votes := fun _ _ => 0}
    let history := b.inbox ++ [receive c old xs p]
    mail c {b with inbox := history} (fun j => coords c j.val (posted j.val)) (.ballot b.r bit)
| .ballot old bit =>
    let offers := voteChecks c b.r old bit p
    let history := b.inbox ++ [fun j : Fin d.n => coords c j.val (flagPackets old bit p j.val)]
    offer c {b with inbox := history} (.zero offers) (eligible offers) .readDecision
      (fun _ _ => [{Adapter.blank with deliver := true}])
| .readDecision => revealAnswer c b


def notify (b : Book γ d t s) (i : Fin d.n) : Exchange c :=
  if i ∉ b.r ∧ b.r.card < t then
    .ask (.expose i) fun _ => .stop ({b with r := insert i b.r},.idle)
  else .stop (b,.idle)

def disclose (b : Book γ d t s) (i : Fin d.n) : Exchange c :=
  if i ∈ b.r then observe c fun v =>
    match v.1 i with
    | none => .stop (b,.idle)
    | some e => .stop (b,.disclosure (protect c b i e) (b.inbox.map fun f => f i))
  else .stop (b,.idle)

def call (king : Fin d.n) (b : Book γ d t s) : Action γ d → Exchange c
| .notify i => notify c b i
| .state i => disclose c b i
| .inspect => match b.status with
  | .stopped out => .stop (b,.outcome out)
  | _ => .stop (b,.idle)
| .advance p => match b.status with
  | .ready phase => observe c fun v => perform c king b v p phase
  | .awaiting .. => stop c b none
  | .stopped out => .stop (b,.outcome out)
| .answer allow => match b.status with
  | .awaiting ok after orders =>
    if ok && allow then observe c (continueWith c b after orders)
    else stop c b none
  | .ready _ => .stop (b,.idle)
  | .stopped out => .stop (b,.outcome out)

def protocol (king : Fin d.n) :
    Network.Client (Spec.Request γ d t) (Option (View γ d s))
      (Book γ d t s) (Action γ d) (Notice c) where
  init := {}
  call := call c king

theorem refused (king : Fin d.n) (b : Book γ d t s) (ok : Bool)
    (after : Stage γ d t) (orders : Orders γ d t s) (allow : Bool)
    (pending : b.status = .awaiting ok after orders) (no : (ok && allow) = false) :
    call c king b (.answer allow) = stop c b none := by
  simp only [call,pending,no,Bool.false_eq_true,↓reduceIte]

theorem noReply (king : Fin d.n) (b : Book γ d t s) (ok : Bool)
    (after : Stage γ d t) (orders : Orders γ d t s) (p : Payload γ)
    (pending : b.status = .awaiting ok after orders) :
    call c king b (.advance p) = stop c b none := by
  rw [call,pending]

theorem cannotRead (king : Fin d.n) (b : Book γ d t s) (i : Fin d.n) (honest : i ∉ b.r) :
    call c king b (.state i) = .stop (b,.idle) := by
  rw [call,disclose,ite_eq_right honest]

theorem frozen (king : Fin d.n) (b : Book γ d t s) (i : Fin d.n)
    (legal : i ∉ b.r ∧ b.r.card < t) :
    call c king b (.notify i) =
      .ask (.expose i) (fun _ => .stop ({b with r := insert i b.r},.idle)) := by
  rw [call,notify,ite_eq_left legal]

variable [Fintype γ] [DecidableEq γ] {lam N : ℕ}

def real (king : Fin d.n) := (protocol c king).wrap c.realMachine
def ideal (king : Fin d.n) := (protocol c king).wrap c.idealMachine

theorem adaptive (king : Fin d.n) (budget : c.Budget lam N) :
    Network.Local lam W (real c king) (ideal c king) :=
  c.interactive budget (protocol c king)

def session (king : Fin d.n) (budget : c.Budget lam N) : Session lam where
  γ := γ
  d := d
  t := t
  s := s
  N := N
  spec := c
  budget := budget
  state := Book γ d t s
  actions := Action γ d
  answers := Notice c
  messages := protocol c king

end CRTActive.Hybrid.Wire
