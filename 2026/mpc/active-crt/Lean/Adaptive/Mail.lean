module
public import Adaptive.Latch
public import Adaptive.Veto

/-!
# Retained private deliveries

There are two cuts in a private send. The first commits the then
honest positions, with zero placeholders at the remaining positions.
The second commits the remaining messages before any service decision.
These equations also apply to a read after the controller stops.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Finset Protocol Network Signals Interaction
open Concrete (roster)
open HybridCalls (Frozen Packet Offer Projection BoundLeak)
open scoped Classical
variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

variable {x : Circuit.Wires} {T r : Roster d} {w : Coins γ d s} {h : Clock γ d t}
  {b : Book γ d t s} {e : Exposed γ} {j : Fin d.n}

theorem disclosure (king : Fin d.n) (b : Book γ d t s) (j : Fin d.n)
    (yes : j ∈ b.r) (m : Spec.Session γ d t s W) (a : W) (v : View γ d s)
    (seen : m.step a (.send none) = (a,some v)) (here : v.1 j = some e) :
    ((protocol c king).wrap m).step (b,a) (.state j) =
      ((b,a),.disclosure (protect c b j e) (b.inbox.map fun f => f j)) := by
  simp [Client.wrap,protocol,call,disclose,yes,observe,Driver.runState,seen,here]

theorem pendingColumn {old : Roster d} (pending : b.maskLog = some (old,none))
    (g : γ) (i : Fin d.n) (a : Fin 6) :
    (protect c b j e).columns g i.val a = if i ∈ old then 0 else e.columns g i.val a := by
  simp [protect,columns,pending]

theorem pendingSlot {old : Roster d} (pending : b.inputLog = some (old,none)) (i : ℕ) :
    (protect c b j e).slots i = if c.owner i ∈ old then 0 else e.slots i := by
  simp [protect,slots,pending]

theorem heldColumn (old r₀ : Roster d) (sub : old ⊆ r₀) (p : Payload γ)
    (sent : b.maskLog = some (old,some p.masks))
    (v : View γ d s) (eq : v = c.read x T w r₀ h)
    (read : c.disclosedAt x T (deck w) r j = some e)
    (g : γ) (i : Fin d.n) (a : Fin 6) :
    (protect c b j e).columns g i.val a =
      Slots.point ((pack c old r₀ v p).received c.pub.p (deck w) g i.val j.val) a %
        (c.pub.q j.val : ℤ) := by
  subst v
  simp only [Spec.disclosedAt] at read
  split at read <;> simp only [Option.some.injEq,reduceCtorEq] at read
  subst e
  by_cases was : i ∈ old
  · simp [protect,columns,sent,pack,Concrete.Packets.received,locked,lockedMasks,was,sub was]
  · by_cases now : i ∈ r₀
    · simp only [protect,columns,sent,Concrete.mem_roster,was,↓reduceIte,pack,
        Concrete.Packets.received,locked,now]
      rw [restoredMask c _ _ _ _ _ _ _ _ _ now was]
    · simp [protect,columns,sent,pack,Concrete.Packets.received,locked,was,now]

theorem heldInput (old r₀ : Roster d) (sub : old ⊆ r₀) (p : Payload γ)
    (sent : b.inputLog = some (old,some p.shares))
    (v : View γ d s) (eq : v = c.read x T w r₀ h)
    (read : c.disclosedAt x T (deck w) r j = some e) (i : ℕ) :
    (protect c b j e).slots i =
      Adapter.inputPacket c (pack c old r₀ v p) x T w i j.val % (c.pub.q j.val : ℤ) := by
  subst v
  simp only [Spec.disclosedAt] at read
  split at read <;> simp only [Option.some.injEq,reduceCtorEq] at read
  subst e
  by_cases was : c.owner i ∈ old
  · simp [protect,slots,sent,pack,Adapter.inputPacket,locked,lockedInput,was,sub was]
  · by_cases now : c.owner i ∈ r₀
    · simp only [protect,slots,sent,was,↓reduceIte,pack,Adapter.inputPacket,locked,
        Concrete.mem_roster,now]
      rw [restoredInput c _ _ _ _ _ _ _ _ _ now was]
    · simp [protect,slots,sent,pack,Adapter.inputPacket,locked,was,now]

end CRTActive.Hybrid.Wire

namespace CRTActive.Hybrid.Wire
open Finset Protocol Network
open Concrete (roster)
open scoped Classical

variable {γ S : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

def outgoing (king i : Fin d.n) (l : List ℤ) (j : ℕ) : ℤ :=
  if i = king then mailbox d l j i.val else Adapter.readAt l j

theorem kingMail (king : Fin d.n) {n : ℕ} (msg : Frames) (j : Fin n) (k : Fin d.n) :
    mailbox d (inKing c king n msg king) j.val k.val =
      msg j.val k.val % (c.pub.q k.val : ℤ) := by
  unfold mailbox Adapter.readAt inKing
  rw [ite_eq_left rfl,readFlat _ (fun j k => msg j k % (c.pub.q k : ℤ))
    (by simp : j.val < (List.range n).length) k.isLt]
  simp

theorem senderMail (king i : Fin d.n) {n : ℕ} (msg : Frames) (j : Fin n) :
    outgoing king i (inKing c king n msg i) j.val =
      msg j.val i.val % (c.pub.q i.val : ℤ) := by
  by_cases yes : i = king
  · subst i
    simpa only [outgoing,ite_true] using kingMail c king msg j king
  · simp [outgoing,yes,inKing,coords,Adapter.readAt,j.isLt]

theorem committedSend (king : Fin d.n) (old : Roster d) (zs : List ℤ) (p : Payload γ)
    (i : Fin d.n) (honest : i ∉ old) (j : Fin zs.length) :
    outgoing king i (inKing c king zs.length (gather zs old p) i) j.val =
      Adapter.readAt zs j.val % (c.pub.q i.val : ℤ) := by
  rw [senderMail c king i _ j]
  have hi : i.val ∈ (snapshot old).honest :=
    mem_sdiff.mpr ⟨mem_range.mpr i.isLt,fun e => honest (Concrete.mem_roster.mp e)⟩
  exact congrArg (fun x => x % (c.pub.q i.val : ℤ)) (ite_eq_left hi)

theorem receivedReply {n : ℕ} (msg : Frames) (i : Fin d.n) (j : Fin n) :
    Adapter.readAt (fromKing c n msg i) j.val =
      msg j.val i.val % (c.pub.q i.val : ℤ) := by
  simp [fromKing,coords,Adapter.readAt,j.isLt]

theorem terminalSend (old : Roster d) (xs : List ℤ) (p : Payload γ)
    (i : Fin d.n) (honest : i ∉ old) (j : Fin xs.length) :
    mailbox d (receive c old xs p i) j.val i.val =
      Adapter.readAt xs j.val % (c.pub.q i.val : ℤ) := by
  rw [mailboxAt c _ _ _ _ _ _ i.isLt]
  simp [terminalPackets,honest]

theorem ballotSend (old : Roster d) (bit : ℕ → ℤ) (p : Payload γ)
    (i : Fin d.n) (honest : i ∉ old) :
    Adapter.readAt (coords c i.val (flagPackets old bit p i.val)) i.val =
      bit i.val % (c.pub.q i.val : ℤ) := by
  simp [coords,flagPackets,Adapter.readAt,i.isLt,honest]

structure Log (γ : Type) (d : Sizes Empty) where
  mask : Option (Roster d × Option (MaskMail γ))
  input : Option (Roster d × Option Frames)
  mail : List (Inbox d)

def record (b : Book γ d t s) : Log γ d := ⟨b.maskLog,b.inputLog,b.inbox⟩

def appendLog (b : Book γ d t s) (l : List (Inbox d)) : Log γ d :=
  {record b with mail := b.inbox ++ l}

/-- A description of the new records at a single cut, independent of
the service's verdict and of the next arithmetic state. -/
def posted (king : Fin d.n) (b : Book γ d t s) (v : View γ d s) (p : Payload γ) :
    Stage γ d t → Log γ d
| .masks => {record b with mask := some (b.r,none)}
| .maskCall old => {record b with mask := some (old,some p.masks)}
| .inputs _ => {record b with input := some (b.r,none)}
| .inputCall _ old => {record b with input := some (old,some p.shares)}
| .openToKing job =>
    let zs := kingData c v job
    appendLog b [inKing c king zs.length (gather zs b.r {p with king := fun _ _ => 0})]
| .respond _ old zs =>
    let zs' := gather zs old p
    appendLog b [inKing c king zs.length zs',
      fromKing c zs.length (returnRows c king b.r zs' p)]
| .release =>
    let xs := Adapter.published c.code (slotArray c v.2.released)
    appendLog b [receive c b.r xs {p with terminal := fun _ _ _ => 0}]
| .reconstruct old xs =>
    let votes := flagPackets b.r (flag c old xs p) {p with votes := fun _ _ => 0}
    appendLog b [receive c old xs p,fun j => coords c j.val (votes j.val)]
| .ballot old bit =>
    appendLog b [fun j => coords c j.val (flagPackets old bit p j.val)]
| _ => record b

def updateLog (king : Fin d.n) (b : Book γ d t s) (v : View γ d s) (q : Action γ d) :=
  match q,b.status with
  | .advance p,.ready a => posted c king b v p a
  | _,_ => record b

variable (m : Spec.Session γ d t s S)

def results (a : S) (e : Exchange c) : Log γ d := record (e.runState m.step a).2.1

theorem submittedLog (qs : List (Submission γ d t)) (f : Exchange c) (u : Log γ d)
    (eq : ∀ a, results c m a f = u) (a : S) :
    results c m a (submit c qs f) = u := by
  induction qs generalizing a with
  | nil => exact eq a
  | cons q qs ih => exact ih _

theorem peekLog (ok : consistent m) (b : Book γ d t s) (a : S) :
    results c m a (revealAnswer c b) = record b := by
  obtain ⟨v,peek⟩ := ok a
  unfold results revealAnswer observe
  rw [Driver.runState,peek]
  rfl


theorem advanceLog (ok : consistent m) (king : Fin d.n) (b : Book γ d t s)
    (a : S) (v : View γ d s) (p : Payload γ) (k : Stage γ d t) :
    results c m a (perform c king b v p k) = posted c king b v p k := by
  cases k with
  | readDecision => exact peekLog c m ok b a
  | challenge =>
    rw [perform]
    apply submittedLog
    intro u
    obtain ⟨w,peek⟩ := ok u
    unfold results observe
    rw [Driver.runState,peek]
    dsimp only
    cases w.2.bits <;> rfl
  | respond | reconstruct =>
    simp only [results,perform,mail,Driver.runState,record,posted,appendLog,List.append_assoc,
      List.cons_append,List.nil_append]
  | _ => rfl

theorem everyCut (ok : consistent m) (king : Fin d.n) (b : Book γ d t s) (a : S)
    (v : View γ d s) (peek : m.step a (.send none) = (a,some v)) (q : Action γ d) :
    record (((protocol c king).wrap m).step (b,a) q).1.1 = updateLog c king b v q := by
  change results c m a (call c king b q) = _
  cases q with
  | notify i =>
    rw [call,notify]
    split <;> rfl
  | state i =>
    rw [call,disclose]
    split
    · unfold results observe
      rw [Driver.runState,peek]
      dsimp only
      cases v.1 i <;> rfl
    · rfl
  | advance p =>
    cases eq : b.status with
    | ready k =>
      simp only [call,eq,updateLog,results,observe,Driver.runState,peek]
      exact advanceLog c m ok king b a v p k
    | _ => simp only [call,eq,updateLog]; rfl
  | inspect => cases eq : b.status <;> rw [call,eq] <;> rfl
  | answer allow =>
    cases eq : b.status with
    | awaiting yes k os =>
      simp only [call,eq]
      split
      · unfold results observe
        rw [Driver.runState,peek]
        dsimp only
        change results c m a (continueWith c b k os v) = record b
        unfold continueWith
        apply submittedLog
        intro u
        cases k with
        | readDecision => exact peekLog c m ok b u
        | _ => rfl
      · rfl
    | _ => rw [call,eq]; rfl

end CRTActive.Hybrid.Wire
