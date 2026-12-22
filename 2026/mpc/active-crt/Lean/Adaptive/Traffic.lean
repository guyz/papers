module
public import Adaptive.Scale
public import Adaptive.Encoding

/-!
# Communication along the real execution

We read the service batches in the actual notices and the allocated
private sends in the most recent mailbox. A provisional row and its
completed row use the same channel slots. The sender allocates them
at the first cut. The receiver's record at the second cut only fills
those slots. Replies and votes have their own sends.

We count the protocol traffic of one session. The outside driver's
inspection requests, state disclosures and local bookkeeping are
outside the channel budget. Each service reserves the worst-case
leakage and verdict fields specified by the fixed-length format.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Traffic
open Finset Protocol Network Signals HybridCost
open Alignment (World raw view)
open scoped Classical

variable {γ : Type} [Fintype γ] {d : Sizes Empty} {t s : ℕ}
  (c : Spec γ d t s) (lam w : ℕ) (king : Fin d.n)
  (x : Circuit.Wires) (ω : Coins γ d s)

/-- One slot for every addressed coordinate. A private opening is
recorded in full at the king. The other holders' copies of their
own outgoing coordinates are local records. -/
def latest (b : Book γ d t s) : Inbox d := b.inbox.getLastD (fun _ => [])

def recipients (m : Inbox d) := ∑ i : Fin d.n, (m i).length

def privateSlots (king : Fin d.n) (phase : Stage γ d t) (after : Book γ d t s) : ℕ :=
  match phase with
  | .openToKing _ => (latest after king).length
  | _ => recipients (latest after)

/-- Dealer packets have six components per group per dealer.
Input distributions have one component per input slot. -/
def distributed (phase : Stage γ d t) :=
  match phase with
  | .masks => Fintype.card (γ × Fin d.n × Fin 6 × Fin d.n)
  | .inputs _ => Fintype.card (Fin d.inputs × Fin d.n)
  | _ => 0

/-- The numbers of bound and zero calls are read from the offer
arrays. Each zero batch carries a slot for every row, including its
padding. The four checked dealer components are indexed by the mask
service itself. -/
def fee (phase : Stage γ d t) (after : Book γ d t s) : Notice c → ℕ
  | .privateMail _ => privateSlots king phase after * w
  | .distribution _ => distributed phase * w
  | .masks _ => Fintype.card (γ × Fin d.n × Fin 4) * boundBits d.n (d.n*w)
  | .bounds offers => offers.length * boundBits d.n (d.n*w)
  | .zero offers => offers.length * (d.n-t) * zeroBits d.n (d.n*w)
  | .coin _ => Fintype.card (Fin (s ⌈/⌉ lam)) * ((d.n+1)*lam + (d.n+1))
  | _ => 0

omit [Fintype γ] in
theorem toKingLength (n : ℕ) (ms : Frames) :
    (inKing c king n ms king).length = n*d.n := by
  rw [inKing,ite_eq_left rfl]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.succ_mul]

theorem addressed {m : Inbox d} {k : ℕ} (same : ∀ i, (m i).length = k) :
    recipients m = d.n*k := by
  simp [recipients,same]

omit [Fintype γ] in
theorem repliesLength (n : ℕ) (ms : Frames) :
    recipients (fromKing c n ms) = d.n*n :=
  addressed fun i => by simp [fromKing,coords]

omit [Fintype γ] in
theorem terminalLength (r : Roster d) (ys : List ℤ) (p : Payload γ) :
    recipients (receive c r ys p) = d.n*(ys.length*d.n) :=
  addressed (receiveLength c r ys p)

omit [Fintype γ] in
theorem votesLength (r : Roster d) (bit : ℕ → ℤ) (p : Payload γ) :
    recipients (d := d) (fun j => coords c j.val (flagPackets r bit p j.val)) = d.n*d.n :=
  addressed fun _ => by simp [coords,flagPackets]

/-! ## Unused channel slots

Each operation has one opening, one reply and one bound call.
The auxiliary and two difference reductions are accounted for as
separate jobs. An ordinary layer can have any positive width.
-/

def perRow (n w : ℕ) := n*w + (n*w + boundBits n (n*w))

def zeroBudget (n t w k : ℕ) := padded (n-t) k * zeroBits n (n*w)

def releaseBudget :=
  d.n*(c.code.filter Instruction.publish).length*(d.n*w) +
    (d.n*(d.n*w) + zeroBudget d.n t w d.n)

def residualBudget := zeroBudget d.n t w c.code.length + releaseBudget c w

def firstBudget := zeroBudget d.n t w (2*c.code.length) + residualBudget c w

def challengeBudget :=
  coinBits d.n s lam + (2*c.code.length*perRow d.n w + firstBudget c w)

def gateBudget (i : ℕ) :=
  (c.code.length-i)*perRow d.n w + challengeBudget c lam w

def inputBudget :=
  d.inputs*(d.n*w) + (d.inputs*boundBits d.n (d.n*w) + gateBudget c lam w 0)

def after : Job γ d t → ℕ
  | .auxiliary => inputBudget c lam w
  | .layer i _ => gateBudget c lam w (available c.code i)
  | .differences => firstBudget c w

def stage : Stage γ d t → ℕ
  | .masks =>
      6*(d.n*Fintype.card γ)*(d.n*w) +
      (4*(d.n*Fintype.card γ)*boundBits d.n (d.n*w) +
       (c.code.length*perRow d.n w + inputBudget c lam w))
  | .maskCall _ =>
      4*(d.n*Fintype.card γ)*boundBits d.n (d.n*w) +
       (c.code.length*perRow d.n w + inputBudget c lam w)
  | .openToKing j => Alignment.width c j*perRow d.n w + after c lam w j
  | .respond j _ _ =>
      Alignment.width c j*(d.n*w + boundBits d.n (d.n*w)) + after c lam w j
  | .replyCall j n _ => n*boundBits d.n (d.n*w) + after c lam w j
  | .inputs _ => inputBudget c lam w
  | .inputCall .. => d.inputs*boundBits d.n (d.n*w) + gateBudget c lam w 0
  | .challenge => challengeBudget c lam w
  | .prelim _ => firstBudget c w
  | .residual => residualBudget c w
  | .release => releaseBudget c w
  | .reconstruct .. => d.n*(d.n*w) + zeroBudget d.n t w d.n
  | .ballot .. => zeroBudget d.n t w d.n
  | .readDecision => 0

def remaining : Status γ d t s → ℕ
  | .ready a | .awaiting _ a _ => stage c lam w a
  | .stopped _ => 0

theorem nextLayerCost (i : ℕ) (z : Row (K γ d t)) :
    stage c lam w (nextLayer c i z) = gateBudget c lam w i := by
  unfold nextLayer
  split
  · rename_i yes
    have inc := lt_available c.code yes
    have room := available_le c.code i
    have count : available c.code i - i + (c.code.length - available c.code i) =
        c.code.length - i := by omega
    rw [stage,Alignment.width,after,gateBudget,gateBudget,← add_assoc,← add_mul,count]
  · rw [stage,gateBudget,Nat.sub_eq_zero_of_le (by omega),zero_mul,zero_add]

theorem afterCost (r : Roster d) (ms : Frames) (j : Job γ d t) :
    stage c lam w (afterKing c r king ms j).1 = after c lam w j := by
  cases j with
  | layer => exact nextLayerCost c lam w _ _
  | _ => rfl

omit [Fintype γ] in
theorem zeroLength (r : Roster d) (ys : List ℤ) :
    (zeroChecks c r ys).length * (d.n-t) = padded (d.n-t) ys.length := by
  simp only [zeroChecks,List.length_map,List.length_range,Adapter.blocks,padded,mul_comm]

omit [Fintype γ] in
theorem paddedVotes (r old : Roster d) (bit : ℕ → ℤ) (p : Payload γ) :
    (voteChecks c r old bit p).length * (d.n-t) = padded (d.n-t) d.n := by
  simp only [voteChecks,List.length_map,List.length_range,Adapter.blocks,padded,mul_comm]

theorem prelimLength {J : Type} (de : Diff J) (a : ℕ) (z : Row J) (v : J → Gates.Tape)
    (wires : Circuit.Wires) (os : Code J) :
    (Adapter.concatenate (Adapter.differences de os (Signals.pending a z v wires os))).length = 2*os.length := by
  have sep (l : List ℤ) :
      (Adapter.concatenate l).length = l.length := by
    unfold Adapter.concatenate
    rw [List.length_append]
    induction l using Adapter.splitPairs.induct with
    | case1 => rfl
    | case2 => rfl
    | case3 a b l ih =>
      simp only [Adapter.splitPairs,List.length_cons]
      omega
  rw [sep]
  induction os generalizing wires with
  | nil => rfl
  | cons o os ih =>
    rw [Signals.pending,Adapter.differences,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

/-- Advancing a ready stage consumes exactly its own reservation.
No matrix rank, challenge outcome or successful verification is
required. Even a rejected service call has its full allocated size. -/
theorem advancing (b : Book γ d t s) (p : Payload γ) {a : Stage γ d t}
    {h : Clock γ d t} (now : Alignment.ready c x ω b.r h a) :
    let y := ((perform c king b (view c x ω b.r h) p a).runState c.realStep
      (raw c x ω b.r h)).2
    fee c lam w king a y.1 y.2 + remaining c lam w y.1.status = stage c lam w a := by
  have sync := now.2
  cases a with
  | masks =>
    simp only [perform,announce,Driver.runState,fee,remaining,stage,distributed,
      Fintype.card_prod,Fintype.card_fin]
    ring
  | maskCall =>
    simp only [perform,offer,Driver.runState,fee,remaining,stage,Fintype.card_prod,
      Fintype.card_fin,Alignment.width,after]
    ring
  | inputs =>
    simp only [perform,announce,Driver.runState,fee,remaining,stage,distributed,
      Fintype.card_prod,Fintype.card_fin,inputBudget]
    ring
  | inputCall =>
    simp only [perform,offer,Driver.runState,fee,remaining,List.length_map,
      List.length_range,nextLayerCost]
    rfl
  | openToKing j =>
    simp only [perform,mail,Driver.runState,fee,remaining,stage,privateSlots,latest,
      List.getLastD_concat,toKingLength,Alignment.widthAt c x ω sync,perRow]
    ring
  | respond j r zs =>
    have size : zs.length = Alignment.width c j := by
      rw [sync.2]
      exact Alignment.widthAt c x ω sync.1 _
    simp only [perform,mail,Driver.runState,fee,remaining,stage,privateSlots,latest,
      List.getLastD_concat,repliesLength,size]
    ring
  | replyCall =>
    simp only [perform,offer,Driver.runState,fee,remaining,kingCheck,
      List.length_map,List.length_range,afterCost]
    rfl
  | challenge =>
    obtain ⟨a,rfl⟩ := sync
    have move : c.realStep (raw c x ω b.r (.gates a c.code.length)) (.send (some Adapter.blank)) =
        (raw c x ω b.r (.coin a),some (view c x ω b.r (.gates a c.code.length))) := by
      rw [Spec.realStep,raw,c.realView_eq x]
      simp only [Spec.update,Spec.tick,lt_self_iff_false,ite_false]
      rfl
    have read : c.realStep (raw c x ω b.r (.coin a)) (.send none) =
        (raw c x ω b.r (.coin a),some (view c x ω b.r (.coin a))) := by
      rw [Spec.realStep,raw,c.realView_eq x]
      rfl
    simp only [perform,submit,List.foldr_cons,List.foldr_nil,Driver.runState,move,observe,read]
    change Fintype.card (Fin (s ⌈/⌉ lam)) * ((d.n+1)*lam + (d.n+1)) +
      stage c lam w (.openToKing .differences) = challengeBudget c lam w
    rw [Fintype.card_fin]
    rfl
  | prelim de =>
    obtain ⟨⟨a,rfl⟩,_⟩ := sync
    let zs := Alignment.earlyRows c x ω a de
    have size : zs.length = 2*c.code.length :=
      prelimLength de _ _ _ _ _
    change (zeroChecks c b.r zs).length*(d.n-t)*zeroBits d.n (d.n*w) +
      residualBudget c w = firstBudget c w
    rw [zeroLength,size]
    rfl
  | residual =>
    simp only [perform,offer,Driver.runState,fee,remaining,stage,zeroLength,slotLength]
    rfl
  | release =>
    simp only [perform,mail,Driver.runState,fee,remaining,stage,privateSlots,latest,
      List.getLastD_concat,terminalLength,releaseWidth,releaseBudget]
    ring
  | reconstruct =>
    simp only [perform,mail,Driver.runState,fee,remaining,stage,privateSlots,latest,
      List.getLastD_concat,votesLength]
    ring
  | ballot =>
    simp only [perform,offer,Driver.runState,fee,remaining,stage,paddedVotes,add_zero]
    rfl
  | readDecision =>
    simp only [perform,revealAnswer,observe,Driver.runState,raw,Spec.realStep,
      c.realView_eq x]
    rfl

/-! ## Arbitrary prefixes, answers and adaptive requests -/

def charge (before : Status γ d t s) (request : Action γ d)
    (y : Book γ d t s × Notice c) : ℕ :=
  match request,before with
  | .advance _,.ready a => fee c lam w king a y.1 y.2
  | _,_ => 0

def balanced (before : Status γ d t s) (request : Action γ d)
    (y : Book γ d t s × Notice c) : Prop :=
  charge c lam w king before request y + remaining c lam w y.1.status =
      remaining c lam w before ∨
    (y.1.status = .stopped none ∧ charge c lam w king before request y = 0)

omit [Fintype γ] in
theorem peek (r : Roster d) (h : Clock γ d t) (f : View γ d s → Exchange c) :
    ((observe c f).runState c.realStep (raw c x ω r h)).2 =
      ((f (view c x ω r h)).runState c.realStep (raw c x ω r h)).2 := by
  rw [observe,Driver.runState,raw,Spec.realStep,c.realView_eq x]
  rfl

omit [Fintype γ] in
theorem install (r : Roster d) (h : Clock γ d t)
    (orders : List (Submission γ d t)) (rest : Exchange c) :
    ((submit c orders rest).runState c.realStep (raw c x ω r h)).2 =
    (rest.runState c.realStep (raw c x ω r (Adapter.install c x univ ω r h orders))).2 := by
  induction orders generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [show submit c (q :: qs) rest =
        .ask (.send (some q)) (fun _ => submit c qs rest) from rfl]
    rw [Driver.runState,raw,Spec.realStep,c.realView_eq x]
    exact ih (c.update r h (view c x ω r h) (some q))

theorem acknowledged (b : Book γ d t s) (h : Clock γ d t) (a : Stage γ d t)
    (orders : Orders γ d t s) :
    remaining c lam w (((continueWith c b a orders (view c x ω b.r h)).runState
      c.realStep (raw c x ω b.r h)).2.1.status) = stage c lam w a := by
  unfold continueWith
  rw [install]
  cases a with
  | readDecision =>
    rw [revealAnswer,peek]
    rfl
  | _ => rfl

theorem paying (b : Book γ d t s) (h : Clock γ d t) (q : Action γ d)
    (sync : Alignment.aligned c x ω b.r h b.status) :
    balanced c lam w king b.status q
      ((call c king b q).runState c.realStep (raw c x ω b.r h)).2 := by
  cases q with
  | notify i =>
    rw [call,notify]
    split <;> exact Or.inl (zero_add _)
  | state i =>
    rw [call,disclose]
    split
    · rw [peek]
      split <;> exact Or.inl (zero_add _)
    · exact Or.inl (zero_add _)
  | inspect =>
    rw [call]
    split <;> exact Or.inl (zero_add _)
  | advance p =>
    unfold call
    cases e : b.status with
    | ready a =>
      rw [e] at sync
      rw [peek]
      exact Or.inl (advancing c lam w king x ω b p sync)
    | awaiting => exact Or.inr ⟨rfl,rfl⟩
    | stopped out =>
      left
      change 0 + remaining c lam w b.status = _
      rw [e,zero_add]
  | answer allow =>
    unfold call
    cases e : b.status with
    | ready | stopped =>
      left
      change 0 + remaining c lam w b.status = _
      rw [e,zero_add]
    | awaiting ok a orders =>
      simp only
      split
      · rw [peek]
        left
        exact (zero_add _).trans (acknowledged c lam w x ω b h a orders)
      · exact Or.inr ⟨rfl,rfl⟩

theorem step (q : Action γ d) {z : World γ d t s} (good : Alignment.Good c x ω z) :
    let y := (real c king).step z q
    balanced c lam w king z.1.status q (y.1.1,y.2) := by
  obtain ⟨b,u⟩ := z
  obtain ⟨h,eq,_,sync⟩ := good
  change u = raw c x ω b.r h at eq
  subst u
  exact paying c lam w king x ω b h q sync

variable {V : Type}

abbrev DriverWithCoins (V : Type) :=
  Driver (Action γ d) (Notice c × Option (Blocks lam s)) V

abbrev Register (γ : Type) (d : Sizes Empty) (t s lam : ℕ) :=
  Spare lam s × World γ d t s

/-- Drive the real session with the actual outside continuation. At
the coin stage that continuation sees the full challenge blocks. -/
def spent : DriverWithCoins c lam V → Register γ d t s lam → ℕ
  | .stop _,_ => 0
  | .ask q next,z =>
    let y := (extend (allCoins c lam) (real c king)).step z q
    charge c lam w king z.2.1.status q (y.1.2.1,y.2.1) + spent (next y.2) y.1

/-- Every prefix is within budget. Until and unless a refusal aborts
the run, all the unused channel slots are accounted for by the current
stage. A stopped run with a delivered output has no unused slots. -/
theorem total (margins : Alignment.Margins c)
    (outside : DriverWithCoins c lam V) (z : Register γ d t s lam)
    (good : Alignment.Good c x ω z.2) :
    let final := (outside.runState (extend (allCoins c lam) (real c king)).step z).1
    let used := spent c lam w king outside z + remaining c lam w final.2.1.status
    used ≤ remaining c lam w z.2.1.status ∧
    (final.2.1.status ≠ .stopped none →
      used = remaining c lam w z.2.1.status ∧ z.2.1.status ≠ .stopped none) := by
  induction outside generalizing z with
  | stop =>
    simp only [Driver.runState,spent,zero_add,le_refl,true_and]
    exact fun h => h
  | ask q next ih =>
    let m := extend (allCoins c lam) (real c king)
    let y := m.step z q
    let old := z.2.1.status
    let new := y.1.2.1.status
    let debit := charge c lam w king old q (y.1.2.1,y.2.1)
    have localPay : debit + remaining c lam w new = remaining c lam w old ∨
        new = .stopped none ∧ debit = 0 := step c lam w king x ω q good
    have later := ih y.2 y.1 (Alignment.step c x ω margins king q good)
    rw [Driver.runState,spent]
    let final := ((next y.2).runState m.step y.1).1
    let tail := spent c lam w king (next y.2) y.1 + remaining c lam w final.2.1.status
    change tail ≤ remaining c lam w new ∧
      (final.2.1.status ≠ .stopped none → tail = remaining c lam w new ∧
        new ≠ .stopped none) at later
    simp only [add_assoc]
    change debit + tail ≤ remaining c lam w old ∧
      (final.2.1.status ≠ .stopped none → debit + tail = remaining c lam w old ∧
        old ≠ .stopped none)
    constructor
    · apply (Nat.add_le_add_left later.1 debit).trans
      rcases localPay with same | ⟨aborted,free⟩
      · exact same.le
      · rw [aborted,free,remaining,zero_add]
        exact Nat.zero_le _
    · intro success
      obtain ⟨eq,live⟩ := later.2 success
      refine ⟨?_,?_⟩
      · rw [eq]
        exact localPay.resolve_right (fun refused => live refused.1)
      · intro stopped
        exact live (retained c c.realMachine (peekReal c) king z.2.1 z.2.2 none q stopped).1

/-- The initial reservation plus public constants agrees exactly with
the closed form when all dealer groups are allocated. -/
theorem reserve (groups : Fintype.card γ = c.code.length ⌈/⌉ (d.n-t)) :
    remaining c lam w (.ready .masks) + (d.n+2*c.code.length)*(d.n*w) =
      traffic d.n t d.inputs c.code.length (c.code.filter Instruction.publish).length
        s lam (d.n*w) := by
  simp only [remaining,stage,perRow,inputBudget,gateBudget,Nat.sub_zero,challengeBudget,
    firstBudget,residualBudget,releaseBudget,zeroBudget,traffic,privateVectors,boundCalls,
    zeroSlots,dealerDraws,groups]
  ring

end CRTActive.Hybrid.Wire.Traffic

namespace CRTActive.Hybrid.Wire.Source.Program
open Protocol Network Signals Traffic Parameters
variable {lam : ℕ} {V : Type} (a : Program lam)

/-- Each local modulus fits the slot used for its residues. -/
theorem slotCapacity (i : Fin a.n) :
    a.design.protocol.pub.q i.val ≤ 2^a.design.w :=
  (primePower_bounds (w := a.design.w) (a.primes i.val (Finset.mem_range.mpr i.isLt)).one_lt
    (a.cap i.val (Finset.mem_range.mpr i.isLt))).1

theorem scheduled :
    remaining a.design.protocol lam a.design.w (.ready .masks) +
      (a.n+2*a.design.code.length)*(a.n*a.design.w) = a.bits := by
  have full : Fintype.card a.groups =
      a.design.protocol.code.length ⌈/⌉ (a.design.sizes.n-a.t) := by
    change Fintype.card (Fin (a.ops.length ⌈/⌉ (a.n-a.t))) =
      (place a.ops a.room).length ⌈/⌉ (a.n-a.t)
    rw [Fintype.card_fin,count]
  refine (reserve a.design.protocol lam a.design.w full).trans ?_
  change HybridCost.traffic a.n a.t a.inputs a.design.code.length
    (a.design.code.filter Instruction.publish).length a.s lam (a.n*a.design.w) = _
  rw [a.countOutputs]
  rfl

/-- Count the channel and service allocations made by the actual run.
The fixed header reserves one public vector per party and two public
constant vectors per instruction. -/
def allocated (x : Circuit.Wires) (tape : a.design.describe.paddedTape)
    (outside : DriverWithCoins a.design.protocol lam V) :=
  let c := a.design.protocol
  spent c lam a.design.w a.king outside
      ((extend (allCoins c lam) (real c a.king)).start x tape) +
    (a.n+2*a.design.code.length)*(a.n*a.design.w)

/-- The traffic bound holds pointwise, even for executions that abort.
For a completed delivery, the chosen worst-case field reservations
agree exactly with the expression in the bit estimate. -/
theorem realTraffic (x : Circuit.Wires) (tape : a.design.describe.paddedTape)
    (outside : DriverWithCoins a.design.protocol lam V) :
    let c := a.design.protocol
    let m := extend (allCoins c lam) (real c a.king)
    let final := (outside.runState m.step (m.start x tape)).1
    a.allocated x tape outside ≤ a.bits ∧
      (∀ ys, final.2.1.status = .stopped (some ys) → a.allocated x tape outside = a.bits) := by
  intro c m final
  let z := m.start x tape
  have h := total c lam a.design.w a.king x tape.2 a.design.describe.frozenGap outside z
    (Alignment.start c x tape.2 a.king)
  let used := spent c lam a.design.w a.king outside z
  let reserve := remaining c lam a.design.w (.ready .masks)
  have upper : used + remaining c lam a.design.w final.2.1.status ≤ reserve := h.1
  unfold allocated
  rw [← a.scheduled]
  constructor
  · exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans upper) _
  · intro ys done
    have live : final.2.1.status ≠ .stopped none := by rw [done]; simp
    have exactCost : used + remaining c lam a.design.w final.2.1.status = reserve :=
      (h.2 live).1
    rw [done,remaining,add_zero] at exactCost
    exact congrArg (· + _) exactCost

theorem realAccounting (x : Circuit.Wires) (tape : a.design.describe.paddedTape)
    (outside : DriverWithCoins a.design.protocol lam V)
    {κ : ℕ} (cap : a.c ≤ κ * Nat.clog 2 (a.n+1)) :
    a.ε * (a.allocated x tape outside:ℝ) ≤
      (94:ℝ)*(a.N+a.n+a.n*a.output.length : ℕ)*(257+(κ:ℝ))*a.design.B :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.realTraffic x tape outside).1)
    a.positive.le).trans (a.accounting cap)

theorem realLinear (x : Circuit.Wires) (tape : a.design.describe.paddedTape)
    (outside : DriverWithCoins a.design.protocol lam V)
    {κ d k : ℕ} (cap : a.c ≤ κ * Nat.clog 2 (a.n+1)) (security : lam ≤ a.n)
    (poly : a.N+2 ≤ (a.n+1)^k) (size : (24+2*k)*a.n*Nat.clog 2 (a.n+1) ≤ Nat.clog 2 a.p)
    (output : 1 ≤ a.output.length) (io : a.inputs+a.n*a.output.length ≤ d*a.gates.length) :
    a.ε * (a.allocated x tape outside:ℝ) ≤
      94*(1+2*(d:ℝ))*(257+(κ:ℝ))*(1+(1:ℝ))*a.gates.length*Nat.clog 2 a.p :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.realTraffic x tape outside).1)
    a.positive.le).trans (a.linear cap security poly size output io)

open HybridCalls Finset

/-! ## Fixed-width residue fields

The support sets of the projected messages are already known from
the enrollment roster and the owner. Every blank coordinate is encoded
as zero. Thus encoding an optional disclosure depends only on the
prescribed disclosure itself. -/

abbrev Q := a.design.protocol.pub.q
abbrev VectorBits := Coin.Bits (a.n*a.design.w)

def toField (i : Fin a.n) (z : ZMod (a.Q i.val)) : Coin.Bits a.design.w :=
  letI : NeZero (a.Q i.val) :=
    ⟨a.design.protocol.params.valid.1 i.val (mem_range.mpr i.isLt)⟩
  (Coin.binaryWord a.design.w)
    ⟨z.val,(ZMod.val_lt z).trans_le (a.slotCapacity i)⟩

def fromField (i : Fin a.n) (v : Coin.Bits a.design.w) : ZMod (a.Q i.val) :=
  (((Coin.binaryWord a.design.w).symm v).val : ℕ)

theorem fieldRoundTrip (i : Fin a.n) (z : ZMod (a.Q i.val)) :
    a.fromField i (a.toField i z) = z := by
  let _ : NeZero (a.Q i.val) :=
    ⟨a.design.protocol.params.valid.1 i.val (mem_range.mpr i.isLt)⟩
  simp only [fromField,toField,Equiv.symm_apply_apply,ZMod.natCast_zmod_val]

/-- A receiver may reject a word before reducing it modulo the slot's
modulus. The accepted words are exactly the canonical sender words. -/
theorem canonicalWord (i : Fin a.n) (z : ZMod (a.Q i.val)) (v : Coin.Bits a.design.w) :
    letI : NeZero (a.Q i.val) :=
      ⟨a.design.protocol.params.valid.1 i.val (mem_range.mpr i.isLt)⟩
    Coin.takeResidue (a.Q i.val) v = some ⟨z.val,ZMod.val_lt z⟩ ↔
      a.toField i z = v :=
  Coin.accept_iff (a.slotCapacity i) _ v

theorem privateRoundTrip (i : Fin a.n) (z : ℤ) :
    ((a.fromField i (a.toField i z)).val : ℤ) = z % (a.Q i.val : ℤ) := by
  let _ : NeZero (a.Q i.val) :=
    ⟨a.design.protocol.params.valid.1 i.val (mem_range.mpr i.isLt)⟩
  rw [fieldRoundTrip,ZMod.val_intCast]

def writeVector (v : Projection a.Q) : a.VectorBits :=
  (Coin.flatten a.n a.design.w Bool) fun i => a.toField i ((v i.val).getD 0)

def readVector (A : Finset ℕ) (v : a.VectorBits) : Projection a.Q :=
  fun i => if hi : i < a.n then
    if i ∈ A then some (a.fromField ⟨i,hi⟩ ((Coin.flatten a.n a.design.w Bool).symm v ⟨i,hi⟩))
    else none
  else none

theorem readOn {A : Finset ℕ} (sub : A ⊆ range a.n) (msg : Packet) (v : Projection a.Q)
    (same : ∀ i ∈ A, v i = some (msg i : ZMod (a.Q i))) :
    a.readVector A (a.writeVector v) = project a.Q A msg := by
  funext i
  by_cases hi : i ∈ A
  · have hv := mem_range.mp (sub hi)
    simp [readVector,writeVector,project,hi,hv,fieldRoundTrip,same i hi]
  · simp [readVector,project,hi]

theorem vectorRoundTrip {A : Finset ℕ} (sub : A ⊆ range a.n) (msg : Packet) :
    a.readVector A (a.writeVector (project a.Q A msg)) = project a.Q A msg :=
  a.readOn sub msg _ fun i hi => by simp [project,hi]

/-- Submitted and rebuilt disclosures have disjoint supports. Their
union fits in a single vector even when the dealer is corrupt. -/
def combine (f : Frozen a.n) (v : BoundLeak a.Q) : Projection a.Q :=
  fun i => if i ∈ f.honest then v.submitted.bind (fun u => u i) else v.rebuilt i

def readBounds (f : Frozen a.n) (owner : ℕ) (v : a.VectorBits) : BoundLeak a.Q :=
  ⟨if owner ∈ f.corrupt then some (a.readVector f.honest v) else none,
    a.readVector f.corrupt v⟩

/-- One vector of submissions and one of leakage work for arbitrary
submissions, whether accepted or refused. -/
theorem boundRoundTrip (f : Frozen a.n) (owner : ℕ) (M : ℤ) (msg : Packet) :
    let sent := project a.Q f.honest msg
    let leak := (bounds f a.Q owner M msg).leak
    a.readVector f.honest (a.writeVector sent) = sent ∧
      a.readBounds f owner (a.writeVector (a.combine f leak)) = leak := by
  intro sent leak
  refine ⟨a.vectorRoundTrip f.subset msg,?_⟩
  have rebuilt : a.readVector f.corrupt (a.writeVector (a.combine f leak)) =
      coordinates a.Q f.corrupt (Checks.decode a.Q f.honest msg) := by
    apply a.readOn sdiff_subset
    intro i hi
    have mem : i ∈ f.corrupt := hi
    simp [combine,leak,bounds,coordinates,project,mem,(mem_sdiff.mp hi).2]
  unfold readBounds
  rw [rebuilt]
  by_cases o : owner ∈ f.corrupt
  · have submitted : a.readVector f.honest (a.writeVector (a.combine f leak)) = sent := by
      apply a.readOn f.subset
      intro i hi
      simp [combine,leak,bounds,o,hi,project]
    rw [ite_eq_left o,submitted]
    simp [leak,bounds,o,sent]
  · simp [leak,bounds,o]

/-- Each row of a zero batch needs one vector of submissions and one
of leakage, including any padded row. -/
theorem zeroRoundTrip {h : ℕ} (f : Frozen a.n) (p : ℕ) (msgs : HybridCalls.Batch h) :
    let sent := fun j => project a.Q f.honest (msgs j)
    let leak := (HybridCalls.zero f a.Q p msgs).leak
    (fun j => a.readVector f.honest (a.writeVector (sent j))) = sent ∧
      (fun j => a.readVector (range a.n) (a.writeVector (leak j))) = leak :=
  ⟨funext fun _ => a.vectorRoundTrip f.subset _,
    funext fun _ => a.vectorRoundTrip Subset.rfl _⟩

/-- The control fields even permit sending an explicit eligibility bit
to the adversary, a veto bit back and a verdict to every party. The
bound test has one spare vector. The zero test has at least two rows
per batch, with a single common verdict for the entire batch. -/
theorem serviceCapacity :
    let W := a.n*a.design.w
    let h := a.n-a.t
    2*W + a.n + 2 ≤ HybridCost.boundBits a.n W ∧
    h*(2*W) + a.n + 2 ≤ h*HybridCost.zeroBits a.n W := by
  intro W h
  have parties := a.parties
  have room : 2 ≤ h := by
    have majority : 2*a.t < a.n := a.design.majority
    unfold h
    omega
  have size : a.n ≤ W := by
    have pos : 0 < a.design.B := by
      have seed : a.n ≤ a.s := a.design.seed
      change 0 < budgetBits a.n a.p a.s
      unfold budgetBits
      omega
    exact (HybridCost.widthLower (c := a.c) (by omega) pos a.positive a.threshold).1
  constructor
  · unfold HybridCost.boundBits
    omega
  · unfold HybridCost.zeroBits
    rw [mul_add,mul_add,mul_one]
    have : a.n ≤ h*a.n := Nat.le_mul_of_pos_left _ (by omega)
    omega

end CRTActive.Hybrid.Wire.Source.Program
