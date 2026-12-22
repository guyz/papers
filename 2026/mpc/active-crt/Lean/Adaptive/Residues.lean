module
public import Adaptive.LocalSignals

/-!
# Correspondence at every real channel cut

For arbitrary payloads and adaptive notifications the real controller's
private sends and service offers can be computed on the delivered
residues. The argument covers a failing check at enrollment, before
the adversary decides whether to answer it.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Residues
open Finset Protocol Network Signals
open Concrete (roster)
open Alignment (view raw Legal Margins World)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires) (w : Coins γ d s)
  {r u : Roster d} {h : Clock γ d t} {i : Fin d.n} {l : Log γ d}
  {b : Book γ d t s}

def held (f : Fin d.n → ℤ) : HybridCalls.Packet :=
  fun j => if hj : j < d.n then f ⟨j,hj⟩ else 0

def checkedMasks (r : Roster d) (l : Log γ d) (g : γ) (a : Fin d.n) (k : Fin 4) :=
  HybridCalls.bounds (snapshot r) c.pub.q a.val ((d.R:ℤ)*Concrete.level d ^ Adapter.power k)
    (held fun i => (files c x w l i).columns g a.val (Adapter.field k))

def checkedInputs (r : Roster d) (l : Log γ d) (a : ℕ) :=
  HybridCalls.bounds (snapshot r) c.pub.q (c.owner a).val ((d.R:ℤ)*Concrete.level d ^ 7)
    (held fun i => (files c x w l i).slots a)

theorem dealerCalls (gap : Adapter.Gap c (snapshot r)) {old : Roster d} (sub : old ⊆ r)
    (p : Payload γ) (sent : l.mask = some (old,some p.masks)) (h : Clock γ d t) :
    let v := view c x w r h
    let P := pack c old r v p
    (fun (g : γ) (a : Fin d.n) k => Adapter.maskOffer c P g a.val k v) =
      checkedMasks c x w r l := by
  intro v P
  funext g a k
  have past : P.prep.corrupt ⊆ roster r := (locked r).subset
  rw [show v = c.read x univ w r h from rfl,Adapter.maskLeak c P past gap g a.isLt k]
  apply HybridCalls.boundsFixed (c.pub.valid.mono (snapshot r).subset)
  intro j hj
  have hj' := mem_range.mp (mem_sdiff.mp hj).1
  let b : Book γ d t s := {maskLog := l.mask,inputLog := l.input}
  have done := heldColumn c (b := b) old r sub p sent v rfl
    (personalAt c x w (mem_univ (⟨j,hj'⟩ : Fin d.n))) g a (Adapter.field k)
  unfold held files
  rw [dite_eq_left hj']
  dsimp only
  rw [done,Adapter.remCast]
  rfl

theorem inputCalls (gap : Adapter.Gap c (snapshot r)) {old : Roster d} (sub : old ⊆ r)
    (p : Payload γ) (sent : l.input = some (old,some p.shares)) (h : Clock γ d t) :
    let v := view c x w r h
    let P := pack c old r v p
    (List.range d.inputs).map (fun a => Adapter.inputOffer c P a v) =
      (List.range d.inputs).map (checkedInputs c x w r l) := by
  intro v P
  apply List.map_congr_left
  intro a _
  have past : P.inputs.corrupt ⊆ roster r := (locked r).subset
  rw [show v = c.read x univ w r h from rfl,Adapter.inputLeak c P past gap]
  apply HybridCalls.boundsFixed (c.pub.valid.mono (snapshot r).subset)
  intro j hj
  have hj' := mem_range.mp (mem_sdiff.mp hj).1
  let b : Book γ d t s := {maskLog := l.mask,inputLog := l.input}
  have done := heldInput c (b := b) old r sub p sent v rfl
    (personalAt c x w (mem_univ (⟨j,hj'⟩ : Fin d.n))) a
  unfold held files
  rw [dite_eq_left hj']
  dsimp only
  rw [done,Adapter.remCast]

def latest (l : Log γ d) : Inbox d := l.mail.getLastD (fun _ => [])

def delivered (l : Log γ d) : Frames :=
  fun j => held (fun i => Adapter.readAt (latest l i) j)

theorem replyCalls (king : Fin d.n) (job : Job γ d t) (n : ℕ) (ms : Frames)
    (ok : ∀ i : Fin d.n, i ∉ r → ready c x w l i h (.replyCall job n ms)) :
    kingCheck c r king ms n = kingCheck c r king (delivered l) n := by
  apply List.map_congr_left
  intro j hj
  apply HybridCalls.boundsFixed (c.pub.valid.mono (snapshot r).subset)
  intro k hk
  have lim := mem_range.mp (mem_sdiff.mp hk).1
  let i : Fin d.n := ⟨k,lim⟩
  obtain ⟨hist,a,b,log,_⟩ := ok i (fun e => (mem_sdiff.mp hk).2 (Concrete.mem_roster.mpr e))
  have last : latest l = fromKing c n ms := by
    have eq : l.mail = ((hist ++ [a]) ++ [b]) ++ [fromKing c n ms] := by
      rw [log,List.append_assoc (hist ++ [a]) [b]]
      rfl
    rw [latest,eq,List.getLastD_concat]
  rw [delivered,held,dite_eq_left lim,last,receivedReply c ms i ⟨j,List.mem_range.mp hj⟩,
    Adapter.remCast]

/-- If the king is still honest at the response step, it reduces the
full packet in its own inbox. A corrupt king may supply arbitrary replies. -/
def returnFrom (r : Roster d) (king : Fin d.n) (mail : List ℤ) (p : Payload γ) : Frames :=
  if king ∈ r then p.replies else fun j _ => Adapter.reduce c (mailbox d mail j)

theorem computedReply (r : Roster d) (king : Fin d.n) (n : ℕ) (ms : Frames) (p : Payload γ) :
    fromKing c n (returnRows c king r ms p) =
      fromKing c n (returnFrom c r king (inKing c king n ms king) p) := by
  funext i
  unfold fromKing returnRows returnFrom
  split
  · rfl
  apply congrArg (coords c i.val)
  apply List.map_congr_left
  intro j hj
  apply congrArg (Masks.centered c.pub.p)
  apply HybridCalls.decodeEq c.pub.valid
  intro k hk
  rw [kingMail c king ms ⟨j,List.mem_range.mp hj⟩ ⟨k,mem_range.mp hk⟩,Adapter.remCast]

def lastColumns (l : Log γ d) : Adapter.Columns :=
  fun k => if hk : k < d.n then latest l ⟨k,hk⟩ else []

theorem voteCalls {old : Roster d} {bit : ℕ → ℤ}
    (p : Payload γ) (post : latest l = fun i => coords c i.val (flagPackets old bit p i.val)) :
    voteChecks c r old bit p = batches c r (lastColumns l) d.n := by
  apply List.map_congr_left
  intro j _
  apply HybridCalls.zeroFixed (c.pub.valid.mono (snapshot r).subset)
  intro u k hk
  have lim := mem_range.mp (mem_sdiff.mp hk).1
  have eq : Adapter.image (c.pub.q k) (lastColumns l k) =
      Adapter.image (c.pub.q k) (flagPackets old bit p k) := by
    rw [lastColumns,dite_eq_left lim,post]
    simp only [Adapter.image,coords,List.map_map,Function.comp_def,Adapter.remCast]
  exact (Adapter.readImage eq _).symm


def fromInbox (sent : Roster d) (n : ℕ) (p : Payload γ) (m : Inbox d) (i : ℕ) : ℤ :=
  if hi : i < d.n then
    HybridCalls.recipientVote c.pub.q d.n ((d.R:ℤ)*Concrete.level d^18)
      (if sent = ∅ then true else p.wellFormed i)
      (fun j : Fin n => mailbox d (m ⟨i,hi⟩) j.val)
  else 0

theorem honestVotes (r sent : Roster d) (zs : List ℤ) (p q : Payload γ) :
    flagPackets r (flag c sent zs p) q =
      flagPackets r (fromInbox c sent zs.length p (receive c sent zs p)) q := by
  funext j
  unfold flagPackets
  apply List.map_congr_left
  intro k hk
  have lim := List.mem_range.mp hk
  rw [fromInbox,dite_eq_left lim,flagFromInbox c sent zs p ⟨k,lim⟩]

def visible (r : Roster d) (l : Log γ d) (i : Fin d.n) :=
  if i ∈ r then some (files c x w l i) else none

theorem exposed (b : Book γ d t s) (r : Roster d) (h : Clock γ d t) :
    (fun i => ((view c x w r h).1 i).map (protect c b i)) = visible c x w r (record b) := by
  funext i
  by_cases yes : i ∈ r
  · change (c.disclosedAt x univ (deck w) r i).map _ = _
    rw [personalAt c x w yes,visible,ite_eq_left yes]
    rfl
  · simp [visible,view,Spec.read,Spec.disclosedAt,yes]

/-- A physical interpretation of one actual notice and its new log.
During a sending tick the missing adversarial positions are placeholders.
The equality for every completion also covers later corruption before
the receiving tick. -/
def Physical (king : Fin d.n) (b : Book γ d t s) (v : View γ d s) (p : Payload γ)
    (a : Stage γ d t) (post : Log γ d) (notice : Notice c) : Prop :=
  let cols := localRows c x w (record b) (publicCoin v) a
  let zs := canonical c v a
  match a with
  | .masks | .inputs _ =>
      notice = .distribution (visible c x w b.r post)
  | .maskCall _ => notice = .masks (checkedMasks c x w b.r post)
  | .inputCall _ _ => notice = .bounds ((List.range d.inputs).map (checkedInputs c x w b.r post))
  | .openToKing _ =>
      let provisional := collect b.r cols {p with king := fun _ _ => 0}
      let sent := inKing c king zs.length provisional
      notice = .privateMail (select b.r sent) ∧ latest post = sent ∧
      ∀ q : Payload γ, inKing c king zs.length (gather zs b.r q) =
        inKing c king zs.length (collect b.r cols q)
  | .respond _ old xs =>
      let msg := inKing c king xs.length (gather xs old p)
      let replies := fromKing c xs.length (returnFrom c b.r king (msg king) p)
      post.mail = b.inbox ++ [msg,replies] ∧ notice = .privateMail (select b.r replies)
  | .replyCall _ n _ =>
      notice = .bounds (kingCheck c b.r king (delivered (record b)) n)
  | .challenge => notice = .coin w.1
  | .prelim _ | .residual => notice = .zero (batches c b.r cols zs.length)
  | .release =>
      let sent := outputPackets c b.r cols zs.length {p with terminal := fun _ _ _ => 0}
      notice = .privateMail (select b.r sent) ∧ latest post = sent ∧
      ∀ q : Payload γ, receive c b.r zs q = outputPackets c b.r cols zs.length q
  | .reconstruct old xs =>
      let msg := receive c old xs p
      let flags := flagPackets b.r (fromInbox c old xs.length p msg) {p with votes := fun _ _ => 0}
      let sent := fun i : Fin d.n => coords c i.val (flags i.val)
      post.mail = b.inbox ++ [msg,sent] ∧ notice = .privateMail (select b.r sent)
  | .ballot _ _ => notice = .zero (batches c b.r (lastColumns post) d.n)
  | .readDecision => notice = .outcome ((v.2.decision.getD none).map (Adapter.published c.code))

theorem coin (king : Fin d.n) (b : Book γ d t s) (a : Batch γ d t) (p : Payload γ) :
    let h := Clock.gates a c.code.length
    ((perform c king b (view c x w b.r h) p .challenge).runState
      c.realStep (raw c x w b.r h)).2.2 = .coin w.1 := by
  intro h
  have step : c.realStep (raw c x w b.r h) (.send (some Adapter.blank)) =
      (raw c x w b.r (.coin a),some (view c x w b.r h)) := by
    rw [Spec.realStep,raw,c.realView_eq x]
    simp only [h,Spec.update,Spec.tick,lt_self_iff_false,ite_false]
    rfl
  have read : c.realStep (raw c x w b.r (.coin a)) (.send none) =
      (raw c x w b.r (.coin a),some (view c x w b.r (.coin a))) := by
    rw [Spec.realStep,raw,c.realView_eq x]
    rfl
  simp only [perform,submit,List.foldr_cons,List.foldr_nil,Driver.runState,step,observe,read]
  rfl

theorem enact (margins : Margins c) (king : Fin d.n) (p : Payload γ) (safe : Legal c x w b.r h)
    {a : Stage γ d t} (sync : Alignment.ready c x w b.r h a)
    (live : ∀ i : Fin d.n, i ∉ b.r → ready c x w (record b) i h a) :
    let v := view c x w b.r h
    Physical c x w king b v p a (posted c king b v p a)
      ((perform c king b v p a).runState c.realStep (raw c x w b.r h)).2.2 := by
  intro v
  have eq := shares c x w sync live
  have gap := margins _ safe.budget
  cases a with
  | masks => exact congrArg Notice.distribution (exposed c x w {b with maskLog := some (b.r,none)} b.r h)
  | inputs => exact congrArg Notice.distribution (exposed c x w {b with inputLog := some (b.r,none)} b.r h)
  | maskCall old =>
    exact congrArg Notice.masks (dealerCalls c x w (l := {record b with mask := some (old,some p.masks)})
      gap (old := old) sync.1 p rfl h)
  | inputCall _ old =>
    exact congrArg Notice.bounds (inputCalls c x w (l := {record b with input := some (old,some p.shares)})
      gap (old := old) sync.1 p rfl h)
  | openToKing j =>
    have sent := toKingMail c eq king {p with king := fun _ _ => 0}
    refine ⟨congrArg (fun m => Notice.privateMail (select b.r m)) sent,?_,toKingMail c eq king⟩
    rw [latest,posted,appendLog,List.getLastD_concat]
    exact sent
  | respond _ old xs =>
    have back := computedReply c b.r king xs.length (gather xs old p) p
    exact ⟨congrArg (fun m => b.inbox ++ [_,m]) back,
      congrArg (fun m => Notice.privateMail (select b.r m)) back⟩
  | replyCall j n ms =>
    exact congrArg Notice.bounds (replyCalls c x w king j n ms live)
  | challenge =>
    obtain ⟨a,rfl⟩ := sync.2
    exact coin c x w king b a p
  | prelim => exact congrArg Notice.zero (verifier c eq)
  | residual =>
    obtain ⟨a,de,rfl⟩ := sync.2
    have fixed : slotArray c v.2.last = v.2.last := residualIdentity c x w b.r a de
    rw [perform,fixed]
    exact congrArg Notice.zero (verifier c eq)
  | release =>
    obtain ⟨a,de,rfl⟩ := sync.2
    have fixed : slotArray c v.2.released = v.2.released := releaseIdentity c x w b.r a de
    rw [perform,posted,fixed]
    have sent := outputMail c eq {p with terminal := fun _ _ _ => 0}
    refine ⟨congrArg (fun m => Notice.privateMail (select b.r m)) sent,?_,outputMail c eq⟩
    rw [latest,appendLog,List.getLastD_concat]
    exact sent
  | reconstruct old xs =>
    have eq := honestVotes c b.r old xs p {p with votes := fun _ _ => 0}
    have rows := congrArg (fun f => fun i : Fin d.n => coords c i.val (f i.val)) eq
    exact ⟨congrArg (fun m => b.inbox ++ [_,m]) rows,
      congrArg (fun m => Notice.privateMail (select b.r m)) rows⟩
  | ballot old bit =>
    apply congrArg Notice.zero
    apply voteCalls c (old := old) (bit := bit) p
    rw [latest,posted,appendLog,List.getLastD_concat]
  | readDecision =>
    simp only [Physical,perform,revealAnswer,observe,Driver.runState,raw,Spec.realStep,
      c.realView_eq x]
    rfl


/-- This predicate refers directly to the next transition of the real
machine. The test applies at any live sending stage, independently of
whether the next action will be a send, disclosure or inspection. -/
def Authentic (king : Fin d.n) (z : World γ d t s) : Prop :=
  let v := c.realView z.2.1 z.2.2
  ∀ a, z.1.status = .ready a →
    same c z.1.r (localRows c x w (record z.1) (publicCoin v) a) (canonical c v a) ∧
    ∀ p : Payload γ,
      let next := (real c king).step z (.advance p)
      Physical c x w king z.1 v p a (record next.1.1) next.2

theorem atCut (margins : Margins c) (king : Fin d.n) {z : World γ d t s}
    (sync : Alignment.Good c x w z) (parties : Honest c x w z) :
    Authentic c x w king z := by
  obtain ⟨b,u⟩ := z
  obtain ⟨h,eq,safe,ok⟩ := sync
  change u = raw c x w b.r h at eq
  subst u
  let v := view c x w b.r h
  have reads : c.realView (raw c x w b.r h).1 (raw c x w b.r h).2 = v :=
    c.realView_eq x _
  have peek : c.realMachine.step (raw c x w b.r h) (.send none) =
      (raw c x w b.r h,some v) := by
    change c.realStep (raw c x w b.r h) (.send none) = _
    rw [Spec.realStep,reads]
    rfl
  unfold Authentic
  dsimp only
  rw [reads]
  intro a here
  change Alignment.aligned c x w b.r h b.status at ok
  change ∀ i : Fin d.n, i ∉ b.r → aligned c x w (record b) i b.r h b.status at parties
  rw [here] at ok parties
  refine ⟨shares c x w ok parties,?_⟩
  intro p
  have logged : record ((real c king).step (b,raw c x w b.r h) (.advance p)).1.1 =
      posted c king b v p a := by
    rw [real,everyCut c c.realMachine (peekReal c) king b _ v peek]
    simp only [updateLog,here]
  have notice : ((real c king).step (b,raw c x w b.r h) (.advance p)).2 =
      ((perform c king b v p a).runState c.realStep (raw c x w b.r h)).2.2 := by
    change ((call c king b (.advance p)).runState c.realMachine.step (raw c x w b.r h)).2.2 = _
    rw [call,here]
    simp only [observe,Driver.runState,peek]
    rfl
  rw [logged,notice]
  exact enact c x w margins king p safe ok parties

/-- Every adaptive prefix has consistent local operands and produces
the physical sends and service offers. At a delivered result the
terminal mailbox additionally satisfies the receipt relation. -/
theorem adaptive {W : Type} (margins : Margins c) (king : Fin d.n)
    (outside : Driver (Action γ d) (Notice c) W) :
    let z := (outside.runState (real c king).step ((real c king).start x w)).1
    Alignment.Good c x w z ∧ Honest c x w z ∧ Authentic c x w king z ∧
      (∀ out, z.1.status = .stopped (some out) → Alignment.receipt c z.1.r z.1.inbox out) := by
  have good := allHolders c x w margins king outside
  exact ⟨good.1,good.2,atCut c x w margins king good.1 good.2,
    fun out => Alignment.delivery c x w margins king outside out⟩

theorem description {lam : ℕ} {W : Type} (j : Description lam) (x : Circuit.Wires)
    (w : j.tape) (outside : Driver j.command (Notice j.spec) W) :
    let z := (outside.runState (real j.spec j.king).step ((real j.spec j.king).start x w)).1
    Authentic j.spec x w j.king z :=
  (adaptive j.spec x w j.frozenGap j.king outside).2.2.1

end CRTActive.Hybrid.Wire.Residues
