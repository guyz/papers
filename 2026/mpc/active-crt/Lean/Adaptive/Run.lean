module
public import Adaptive.CellVerification

@[expose] public section
noncomputable section
namespace CRTActive.Run
open Finset HybridCalls HybridCost Gates



/-!
# A fixed-set run of the three-service protocol

The independent tape components are separated at the verification coin.
Inputs, dealer packets, arithmetic and all earlier decisions use the
remaining tape. After the coin the replies and vetoes are arbitrary
functions of the entire tape. A packet may be different at each holder.
Only the short dealer columns enter the authenticated gate equations.
The large masks and all king behavior are unrestricted.
-/

structure Config (s : ℕ) extends Challenge.GateData s where
  large : 4 ≤ L
  fieldFits : (p : ℤ) ≤ L
  batch : 0 < h
  king : Fin n

variable {s : ℕ} {c : Config s}

/-- Every frozen roster contains the fixed honest set of the reference trial. -/
structure Roster (c : Config s) where
  f : Frozen c.n
  cover : c.H ⊆ f.honest

namespace Roster
variable (r : Roster c)

theorem valid : Checks.Valid c.q r.f.honest := c.params.valid.mono r.f.subset

theorem gap : c.R*c.L^128 < (Checks.modulus c.q r.f.honest : ℤ) := by
  have dvd : Checks.modulus c.q c.H ∣ Checks.modulus c.q r.f.honest :=
    prod_dvd_prod_of_subset _ _ c.q r.cover
  have pos : 0 < Checks.modulus c.q r.f.honest := Nat.pos_of_ne_zero r.valid.nezero.out
  exact c.params.gap.trans_le (by exact_mod_cast Nat.le_of_dvd pos dvd)

end Roster

/-- The roster and packet are fixed before the veto. A veto may be a
response to the offer, including the recovered corrupted coordinates. -/
structure Submission (c : Config s) where
  atCall : Roster c
  msg : Packet
  veto : Bool

namespace Submission
variable (a : Submission c)

def answer (owner : ℕ) (M : ℤ) :=
  (bounds a.atCall.f c.q owner M a.msg).answer a.veto

def read := Checks.decode c.q c.H a.msg

def kingPass : Prop := a.answer c.king.val c.p = true

theorem checked (h : a.kingPass) : CheckedReply c.n c.q c.H c.p a.read :=
  ⟨a.atCall.f,c.king.val,a.msg,a.veto,a.atCall.cover,h,rfl⟩

theorem kingVisible (h : a.kingPass) {i : ℕ} (hi : i ∈ a.atCall.f.honest) :
    (a.msg i : ZMod (c.q i)) = (a.read : ZMod (c.q i)) := by
  have pass := (singleton _ _).mpr (boundsPass.mp (show
    (bounds a.atCall.f c.q c.king.val c.p a.msg).answer a.veto = true from h)).1
  rw [read,shrinkReply a.atCall.valid a.atCall.cover c.params.r c.large c.params.gap
    c.fieldFits pass,Checks.decodeAt a.atCall.valid a.msg hi]

theorem inputVisible {owner : ℕ} (h : a.answer owner (c.R*c.L^7) = true)
    {i : ℕ} (hi : i ∈ a.atCall.f.honest) :
    (a.msg i : ZMod (c.q i)) = (a.read : ZMod (c.q i)) := by
  unfold answer at h
  rw [read,(inputAt a.atCall.valid a.atCall.cover c.params.r c.large c.params.gap h).1,
    Checks.decodeAt a.atCall.valid a.msg hi]

end Submission

/-- The four serviced columns for an entire group. -/
structure Preparation (c : Config s) where
  atCall : Roster c
  rows : ShortRows
  veto : ℕ → Fin 4 → Bool

namespace Preparation
variable (a : Preparation c)

def pass : Prop :=
  ∀ j < c.n,
    (bounds a.atCall.f c.q j (c.R*c.L^5) (a.rows.u j)).answer (a.veto j 0) = true ∧
    (bounds a.atCall.f c.q j (c.R*c.L^14) (a.rows.a j)).answer (a.veto j 1) = true ∧
    (bounds a.atCall.f c.q j (c.R*c.L^14) (a.rows.b j)).answer (a.veto j 2) = true ∧
    (bounds a.atCall.f c.q j (c.R*c.L^14) (a.rows.uAux j)).answer (a.veto j 3) = true

theorem accepted (h : a.pass) : ShortAccepted a.atCall.f c.q c.R c.L a.rows :=
  fun j hj => ⟨a.veto j 0,a.veto j 1,a.veto j 2,a.veto j 3,h j hj⟩

theorem rowVisible {u : Contributions} {e k i : ℕ} (hk : k < c.n) (he : e+2 < 128)
    (h : ∀ j < c.n, accepts (c.R*c.L^e) (column c.q a.atCall.f.honest u j))
    (hi : i ∈ a.atCall.f.honest) :
    (localRow c.n k u i : ZMod (c.q i)) =
    (Checks.decode c.q c.H (localRow c.n k u) : ZMod (c.q i)) := by
  rw [(decodeRow a.atCall.valid a.atCall.cover c.params.r c.large c.params.growth
    c.params.gap hk he h).1]
  simp only [localRow,Masks.moment,Int.cast_sum,Int.cast_mul,column,
    Checks.decodeAt a.atCall.valid _ hi]

end Preparation

/-- A gate can read a literal, one wire, or a sum or difference.
The literal bound is a syntactic condition on public constants. -/
def LiteralOK (c : Config s) : Circuit.Arg → Prop
  | .literal z => |z| ≤ c.L
  | _ => True

structure Step (c : Config s) where
  left : Circuit.Arg
  right : Circuit.Arg
  leftOK : LiteralOK c left
  rightOK : LiteralOK c right
  prep : Preparation c
  k : Fin c.h
  v : ℤ
  vAux : ℤ
  ordinary : Submission c
  auxiliary : Submission c

namespace Step
variable (r : Step c)

theorem index : r.k.val < c.n :=
  r.k.isLt.trans_le (c.params.size.trans ((card_le_card c.params.holders).trans_eq (card_range _)))

def tape : Tape := readRow c.q c.H c.n r.k.val r.prep.rows r.v r.vAux

def localTape (i : ℕ) : Tape :=
  ⟨localRow c.n r.k.val r.prep.rows.u i,r.v,localRow c.n r.k.val r.prep.rows.a i,
    localRow c.n r.k.val r.prep.rows.b i,localRow c.n r.k.val r.prep.rows.uAux i,r.vAux⟩

def out := output r.ordinary.read r.tape

def localOut (i : ℕ) := output (r.ordinary.msg i) (r.localTape i)

structure Valid : Prop where
  prep : r.prep.pass
  ordinary : r.ordinary.kingPass
  auxiliary : r.auxiliary.kingPass

structure Present (i : ℕ) : Prop where
  prep : i ∈ r.prep.atCall.f.honest
  ordinary : i ∈ r.ordinary.atCall.f.honest
  auxiliary : i ∈ r.auxiliary.atCall.f.honest

theorem outBound (ok : r.Valid) : |r.out| ≤ c.R*c.L^16 := by
  have u := (decodeRow r.prep.atCall.valid r.prep.atCall.cover c.params.r c.large c.params.growth
    c.params.gap r.index (by decide) (shortPassed (r.prep.accepted ok.prep)).u).2
  have bounded : |r.tape.u| ≤ c.R*c.L^15 :=
    u.trans (c.params.increase (by decide : 5+2 ≤ 15))
  have ans := checkedReply c.params.valid c.params.r c.large c.params.gap c.fieldFits
    (r.ordinary.checked ok.ordinary)
  exact Parameters.wire c.params.r c.params.l (replySlack c.large c.fieldFits ans).2 bounded

theorem visible (ok : r.Valid) {i : ℕ} (atHolder : r.Present i) :
    (r.localOut i : ZMod (c.q i)) = (r.out : ZMod (c.q i)) ∧
    ((r.localTape i).a : ZMod (c.q i)) = (r.tape.a : ZMod (c.q i)) ∧
    ((r.localTape i).b : ZMod (c.q i)) = (r.tape.b : ZMod (c.q i)) ∧
    (auxOutput (r.auxiliary.msg i) (r.localTape i) : ZMod (c.q i)) =
      (auxOutput r.auxiliary.read r.tape : ZMod (c.q i)) := by
  have pass := shortPassed (r.prep.accepted ok.prep)
  have u := r.prep.rowVisible r.index (by decide) pass.u atHolder.prep
  have a := r.prep.rowVisible r.index (by decide) pass.a atHolder.prep
  have b := r.prep.rowVisible r.index (by decide) pass.b atHolder.prep
  have aux := r.prep.rowVisible r.index (by decide) pass.uAux atHolder.prep
  simp only [localOut,out,output,auxOutput,Int.cast_sub,
    r.ordinary.kingVisible ok.ordinary atHolder.ordinary,
    r.auxiliary.kingVisible ok.auxiliary atHolder.auxiliary]
  exact ⟨congrArg (_ - ·) u,a,b,congrArg (_ - ·) aux⟩

end Step


/-- The prefix can depend on all coins except the public verification
coin. The order of steps is topological, including the terminal copies. -/
structure Prefix (c : Config s) where
  inputs : ℕ
  owner : Fin inputs → Fin c.n
  input : Fin inputs → Submission c
  deadline : Roster c
  atDeadline : ∀ j, deadline.f.honest ⊆ (input j).atCall.f.honest
  count : ℕ
  step : Fin count → Step c

namespace Prefix
variable (b : Prefix c)

def prepared : Prop :=
  ∀ j, (b.step j).prep.pass ∧ (b.step j).auxiliary.kingPass

def inputPassed : Prop :=
  ∀ j, (b.input j).answer (b.owner j).val (c.R*c.L^7) = true

def locked : Prop := b.prepared ∧ b.inputPassed

/-- A deadline keeper submits replacements only for already-corrupt
owners and only after acceptance. It decodes on the actual deadline roster. -/
def selection (values : Fin b.inputs → ℤ) (j : Fin b.inputs) : Option (ZMod c.p) :=
  if (b.owner j).val ∈ b.deadline.f.corrupt then some (values j : ZMod c.p) else none

open scoped Classical in
def extraction : Option (Fin b.inputs → Option (ZMod c.p)) :=
  if b.locked then some (b.selection fun j => Checks.decode c.q b.deadline.f.honest (b.input j).msg)
  else none

theorem extractAt (lock : b.locked) (j : Fin b.inputs) :
    Checks.decode c.q b.deadline.f.honest (b.input j).msg = (b.input j).read := by
  have pass := lock.2 j
  unfold Submission.answer at pass
  have deadline := inputAt (b.input j).atCall.valid (b.atDeadline j)
    c.params.r c.large b.deadline.gap pass
  have frozen := inputAt (b.input j).atCall.valid (b.input j).atCall.cover
    c.params.r c.large c.params.gap pass
  exact deadline.1.trans frozen.1.symm

open scoped Classical in
theorem extractionRule :
    b.extraction =
      (if b.locked then some (b.selection fun j => (b.input j).read) else none) := by
  unfold extraction
  split
  · rename_i h
    simp only [b.extractAt h]
  · rfl

theorem extractHonest (lock : b.locked) {j : Fin b.inputs} {x ξ : ℤ}
    (xBound : |x| ≤ c.p) (random : |ξ| ≤ c.R*c.L^5)
    (sent : Agree c.q b.deadline.f.honest (b.input j).msg (fun _ => x + c.p*ξ)) :
    ((b.input j).read : ZMod c.p) = (x : ZMod c.p) := by
  rw [← b.extractAt lock j]
  exact (Checks.honestInput b.deadline.valid c.params.toScale b.deadline.gap
    c.fieldFits xBound random _ sent).2

def ready : Prop := b.locked ∧ ∀ j, (b.step j).ordinary.kingPass

theorem stepValid (ok : b.ready) (j : Fin b.count) : (b.step j).Valid :=
  ⟨(ok.1.1 j).1,ok.2 j,(ok.1.1 j).2⟩

def initial (i : ℕ) : ℤ := if hi : i < b.inputs then (b.input ⟨i,hi⟩).read else 0

def localInitial (r i : ℕ) : ℤ :=
  if hi : i < b.inputs then (b.input ⟨i,hi⟩).msg r else 0

def wires : ℕ → Circuit.Wires
  | 0 => b.initial
  | k+1 => if hk : k < b.count then Circuit.push (b.step ⟨k,hk⟩).out (wires k) else wires k

def localWires (r : ℕ) : ℕ → Circuit.Wires
  | 0 => b.localInitial r
  | k+1 => if hk : k < b.count then
      Circuit.push ((b.step ⟨k,hk⟩).localOut r) (localWires r k) else localWires r k

theorem wiresBound (ok : b.ready) (k i : ℕ) : |b.wires k i| ≤ c.R*c.L^16 := by
  induction k generalizing i with
  | zero =>
    rw [wires,initial]
    split
    · rename_i hi
      let j : Fin b.inputs := ⟨i,hi⟩
      have pass := ok.1.2 j
      unfold Submission.answer at pass
      exact (inputAt (b.input j).atCall.valid (b.input j).atCall.cover c.params.r c.large
        c.params.gap pass).2.trans (c.params.increase (by decide))
    · rw [abs_zero]
      exact mul_nonneg c.params.r0 (pow_nonneg c.params.l0 _)
  | succ k ih =>
    rw [wires]
    split
    · rename_i hk
      cases i with
      | zero => exact (b.step ⟨k,hk⟩).outBound (b.stepValid ok _)
      | succ i => exact ih i
    · exact ih i

theorem readBound (ok : b.ready) (k : ℕ) {arg : Circuit.Arg} (valid : LiteralOK c arg) :
    |arg.read (b.wires k)| ≤ c.R*c.L^18 := by
  cases arg with
  | literal z =>
    have hz : |z| ≤ c.L^1 := by simpa [LiteralOK] using valid
    exact (Parameters.unitScale c.params.r hz).trans (c.params.increase (by decide))
  | wire i => exact (b.wiresBound ok k i).trans (c.params.increase (by decide))
  | plus i j => exact (Parameters.factors c.params.r c.params.l
      (b.wiresBound ok k i) (b.wiresBound ok k j)).1
  | minus i j => exact (Parameters.factors c.params.r c.params.l
      (b.wiresBound ok k i) (b.wiresBound ok k j)).2

/-- A holder participating in verification was present at every prior
call that supplied one of its input or wire coordinates. -/
structure Present (r : ℕ) : Prop where
  input : r ∈ b.deadline.f.honest
  steps : ∀ j, (b.step j).Present r

theorem agrees (ok : b.ready) {r : ℕ} (present : b.Present r) (k : ℕ) :
    Circuit.agrees (c.q r) (b.localWires r k) (b.wires k) := by
  induction k with
  | zero =>
    intro i
    rw [localWires,wires,localInitial,initial]
    split
    · rename_i hi
      let j : Fin b.inputs := ⟨i,hi⟩
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((b.input j).inputVisible (ok.1.2 j) (b.atDeadline j present.input))
    · exact Int.ModEq.refl _
  | succ k ih =>
    rw [localWires,wires]
    split
    · rename_i hk
      exact Circuit.pushEq ih ((ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((b.step ⟨k,hk⟩).visible (b.stepValid ok _) (present.steps _)).1)
    · exact ih

def gate (j : Fin b.count) : Checks.Gate :=
  let r := b.step j
  let x := b.wires j.val
  ⟨r.left.read x,r.right.read x,r.out,r.tape.a,r.tape.b,auxOutput r.auxiliary.read r.tape⟩

/-- Evaluating an expression over integer representatives and casting
at a holder gives its arithmetic in the corresponding residue ring. -/
def localGate (j : Fin b.count) (i : ℕ) : Checks.Gate :=
  let r := b.step j
  let x := b.localWires i j.val
  let t := r.localTape i
  ⟨r.left.read x,r.right.read x,r.localOut i,t.a,t.b,auxOutput (r.auxiliary.msg i) t⟩

def gates := List.ofFn b.gate

theorem gateAt (ok : b.ready) {i : ℕ} (v : b.Present i) (j : Fin b.count) :
    let localG := b.localGate j i
    let g := b.gate j
    (localG.x : ZMod (c.q i)) = (g.x : ZMod (c.q i)) ∧
    (localG.y : ZMod (c.q i)) = (g.y : ZMod (c.q i)) ∧
    (localG.z : ZMod (c.q i)) = (g.z : ZMod (c.q i)) ∧
    (localG.a : ZMod (c.q i)) = (g.a : ZMod (c.q i)) ∧
    (localG.b : ZMod (c.q i)) = (g.b : ZMod (c.q i)) ∧
    (localG.c : ZMod (c.q i)) = (g.c : ZMod (c.q i)) := by
  have wire := b.agrees ok v j.val
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr (Circuit.readEq wire (b.step j).left),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Circuit.readEq wire (b.step j).right),
    (b.step j).visible (b.stepValid ok j) (v.steps j)⟩

end Prefix


/-- Fill the last zero-test batch with explicit zero packets. -/
def packBatch (h length : ℕ) (rows : ℕ → Packet) (k : ℕ) : Batch h :=
  fun j => if k*h+j.val < length then rows (k*h+j.val) else fun _ => 0

def allZero (r : Roster c) (length : ℕ) (rows : ℕ → Packet) (veto : ℕ → Bool) : Prop :=
  ∀ k < length ⌈/⌉ c.h,
    (zero r.f c.q c.p (packBatch c.h length rows k)).answer (veto k) = true

theorem zeroEntry {r : Roster c} {length i : ℕ} {rows : ℕ → Packet} {veto : ℕ → Bool}
    {z : ℤ} (passed : allZero r length rows veto) (hi : i < length)
    (matchRow : Agree c.q r.f.honest (rows i) (fun _ => z)) :
    ZeroPassed r.f c.q c.p c.h z := by
  let j : Fin c.h := ⟨i%c.h,Nat.mod_lt _ c.batch⟩
  have size := (paddedBounds c.batch length).1
  have hk : i / c.h < length ⌈/⌉ c.h := by
    apply (Nat.div_lt_iff_lt_mul c.batch).mpr
    rw [mul_comm]
    exact hi.trans_le size
  have eq : i/c.h*c.h + j.val = i := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  refine ⟨packBatch c.h length rows (i/c.h),j,veto (i/c.h),?_,passed _ hk⟩
  simpa only [packBatch,eq,ite_eq_left hi]

/-- The last two short replies may depend on the full revealed challenge.
Each recorded roster includes every future honest holder.
The preliminary and final zero steps have their own veto vectors. -/
structure Post (b : Prefix c) where
  coinVeto : ℕ → Bool
  d : Fin b.count → Submission c
  e : Fin b.count → Submission c
  pre : Roster c
  final : Roster c
  surviving : ∀ i ∈ pre.f.honest, b.Present i
  dHeld : ∀ j, pre.f.honest ⊆ (d j).atCall.f.honest
  eHeld : ∀ j, pre.f.honest ⊆ (e j).atCall.f.honest
  nested : final.f.honest ⊆ pre.f.honest
  preVeto : ℕ → Bool
  finalVeto : ℕ → Bool

inductive Decision
  | preprocessingFailed
  | inputFailed
  | gateFailed
  | coinFailed
  | replyFailed
  | differencesFailed
  | residualFailed
  | verified
  deriving DecidableEq

namespace Post
variable {b : Prefix c} (u : Post b)

def replies : Prop := ∀ j, (u.d j).kingPass ∧ (u.e j).kingPass

def left (a : ℕ) (j : Fin b.count) (i : ℕ) :=
  let g := b.localGate j i
  (a : ℤ)*g.x-g.a-(u.d j).msg i

def right (j : Fin b.count) (i : ℕ) :=
  let g := b.localGate j i
  g.y-g.b-(u.e j).msg i

def last (a : ℕ) (j : Fin b.count) (i : ℕ) :=
  let g := b.localGate j i
  check ((u.d j).msg i) ((u.e j).msg i) g.a g.b g.c g.z (a : ℤ)

/-- Concatenate the two difference lists before padding. A row of
either list may occur at any position in a batch. -/
def differences (a k : ℕ) : Packet :=
  if hk : k < b.count then u.left a ⟨k,hk⟩
  else if h : k-b.count < b.count then u.right ⟨k-b.count,h⟩
  else fun _ => 0

def residuals (a k : ℕ) : Packet :=
  if hk : k < b.count then u.last a ⟨k,hk⟩ else fun _ => 0

def prePass (a : ℕ) := allZero u.pre (2*b.count) (u.differences a) u.preVeto

def finalPass (a : ℕ) := allZero u.final b.count (u.residuals a) u.finalVeto

open scoped Classical in
/-- The final zero test waits for every preliminary call. A refusal
of any coin delivery terminates the attempt. -/
def decideRun (rounds a : ℕ) : Decision :=
  if b.prepared then
    if b.inputPassed then
      if ∀ j, (b.step j).ordinary.kingPass then
        if ∀ k < rounds, u.coinVeto k = false then
          if u.replies then
            if u.prePass a then
              if u.finalPass a then .verified
              else .residualFailed
            else .differencesFailed
          else .replyFailed
        else .coinFailed
      else .gateFailed
    else .inputFailed
  else .preprocessingFailed

theorem decisions {rounds a : ℕ} :
    u.decideRun rounds a = .verified ↔
      b.ready ∧ (∀ k < rounds, u.coinVeto k = false) ∧ u.replies ∧ u.prePass a ∧ u.finalPass a := by
  classical
  unfold decideRun Prefix.ready Prefix.locked
  split_ifs <;> simp_all

theorem deadline {rounds a : ℕ} (passed : u.decideRun rounds a = .verified) :
    b.extraction = some (b.selection fun j => (b.input j).read) := by
  exact b.extractionRule.trans (ite_eq_left (u.decisions.mp passed).1.1)


theorem leftAt (ready : b.ready) (ok : u.replies) (a : ℕ) (j : Fin b.count) :
    Agree c.q u.pre.f.honest (u.left a j) (fun _ =>
      sx a ⟨(b.gate j).x,(b.gate j).y⟩ (b.step j).tape - (u.d j).read) := by
  intro i hi
  obtain ⟨hx,_,_,ha,_⟩ := b.gateAt ready (u.surviving i hi) j
  have hd := (u.d j).kingVisible (ok j).1 (u.dHeld j hi)
  change (((a : ℤ)*(b.localGate j i).x-(b.localGate j i).a-(u.d j).msg i : ℤ) :
    ZMod (c.q i)) = (((a : ℤ)*(b.gate j).x-(b.gate j).a-(u.d j).read : ℤ) : ZMod (c.q i))
  simp only [Int.cast_sub,Int.cast_mul,hx,ha,hd]

theorem rightAt (ready : b.ready) (ok : u.replies) (j : Fin b.count) :
    Agree c.q u.pre.f.honest (u.right j) (fun _ =>
      sy ⟨(b.gate j).x,(b.gate j).y⟩ (b.step j).tape - (u.e j).read) := by
  intro i hi
  obtain ⟨_,hy,_,_,hb,_⟩ := b.gateAt ready (u.surviving i hi) j
  have he := (u.e j).kingVisible (ok j).2 (u.eHeld j hi)
  change (((b.localGate j i).y-(b.localGate j i).b-(u.e j).msg i : ℤ) : ZMod (c.q i)) =
    (((b.gate j).y-(b.gate j).b-(u.e j).read : ℤ) : ZMod (c.q i))
  simp only [Int.cast_sub,hy,hb,he]

theorem lastAt (ready : b.ready) (ok : u.replies) (a : ℕ) (j : Fin b.count) :
    Agree c.q u.final.f.honest (u.last a j) (fun _ =>
      verification a (u.d j).read (u.e j).read (b.step j).ordinary.read
        (b.step j).auxiliary.read (b.step j).tape) := by
  intro i hi
  have pre := u.nested hi
  obtain ⟨_,_,hz,ha,hb,hc⟩ := b.gateAt ready (u.surviving i pre) j
  have hd := (u.d j).kingVisible (ok j).1 (u.dHeld j pre)
  have he := (u.e j).kingVisible (ok j).2 (u.eHeld j pre)
  change ((check ((u.d j).msg i) ((u.e j).msg i) (b.localGate j i).a (b.localGate j i).b
    (b.localGate j i).c (b.localGate j i).z (a : ℤ) : ℤ) : ZMod (c.q i)) =
    ((check (u.d j).read (u.e j).read (b.gate j).a (b.gate j).b (b.gate j).c (b.gate j).z
      (a : ℤ) : ℤ) : ZMod (c.q i))
  simp only [check,Int.cast_add,Int.cast_mul,Int.cast_sub,hz,ha,hb,hc,hd,he]


theorem checkedDifferences (ready : b.ready) (ok : u.replies) {a : ℕ} (ha : u.prePass a)
    (j : Fin b.count) :
    ZeroPassed u.pre.f c.q c.p c.h
      (sx a ⟨(b.gate j).x,(b.gate j).y⟩ (b.step j).tape - (u.d j).read) ∧
    ZeroPassed u.pre.f c.q c.p c.h
      (sy ⟨(b.gate j).x,(b.gate j).y⟩ (b.step j).tape - (u.e j).read) := by
  have eq : u.differences a (b.count+j.val) = u.right j := by
    rw [differences, dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg u.right (Fin.ext (by simp))
  constructor
  · apply zeroEntry ha (show j.val < 2*b.count by omega)
    rw [differences, dite_eq_left j.isLt]
    exact u.leftAt ready ok a j
  · apply zeroEntry ha (show b.count+j.val < 2*b.count by omega)
    rw [eq]
    exact u.rightAt ready ok j

theorem checkedResidual (ready : b.ready) (ok : u.replies) {a : ℕ} (ha : u.finalPass a)
    (j : Fin b.count) :
    ZeroPassed u.final.f c.q c.p c.h
      (verification a (u.d j).read (u.e j).read (b.step j).ordinary.read
        (b.step j).auxiliary.read (b.step j).tape) := by
  apply zeroEntry ha j.isLt
  rw [residuals,dite_eq_left j.isLt]
  exact u.lastAt ready ok a j

/-- Build the complete gate receipt from successful service answers.
All bounds and coordinate equalities follow from the packets above. -/
def receipt {rounds a : ℕ} (passed : u.decideRun rounds a = .verified) (j : Fin b.count) :
    HybridChallenge.Receipt c.params (b.gate j) a :=
  let ready := (u.decisions.mp passed).1
  let ok := (u.decisions.mp passed).2.2.1
  let early := (u.decisions.mp passed).2.2.2.1
  let late := (u.decisions.mp passed).2.2.2.2
  let r := b.step j
  let valid := b.stepValid ready j
  { large := c.large
    fieldFits := c.fieldFits
    prep := r.prep.atCall.f
    prior := r.prep.atCall.cover
    rows := r.prep.rows
    k := r.k.val
    idx := r.index
    submitted := r.prep.accepted valid.prep
    v := r.v
    vAux := r.vAux
    t := r.tape
    read := rfl
    ordinary := r.ordinary.read
    auxiliary := r.auxiliary.read
    d := (u.d j).read
    e := (u.e j).read
    smallX := b.readBound ready j.val r.leftOK
    smallY := b.readBound ready j.val r.rightOK
    out := rfl
    first := rfl
    second := rfl
    aux := rfl
    dr := (u.d j).checked (ok j).1
    er := (u.e j).checked (ok j).2
    zr := r.ordinary.checked valid.ordinary
    cr := r.auxiliary.checked valid.auxiliary
    pre := u.pre.f
    final := u.final.f
    preGap := u.pre.gap
    finalGap := u.final.gap
    left := (u.checkedDifferences ready ok early j).1
    right := (u.checkedDifferences ready ok early j).2
    last := u.checkedResidual ready ok late j }

end Post

/-- For a fixed set, the service tape splits into all other randomness
and the requisite independent coin blocks. Stop on a request outside
the set, a suspended execution, or any earlier termination. Even this
choice may depend on the full coin tape. -/
structure Trial (Ω : Type) (s : ℕ) where
  coins : HybridChallenge.Coins Ω s
  cfg : Config s
  before : coins.Rest → Prefix cfg
  after : (w : Ω) → Post (before (coins.tape w).1)
  stopped : Ω → Bool

namespace Trial
variable {Ω : Type} (t : Trial Ω s) {D : ℕ}

def alpha (w : Ω) := Nat.ofBits (t.coins.prefixBits w)

def verified (w : Ω) : Prop :=
  t.stopped w = false ∧ (t.after w).decideRun (s ⌈/⌉ t.coins.lam) (t.alpha w) = .verified

def service : Challenge.Call Ω s :=
  .service t.coins t.cfg.toGateData (fun r => (t.before r).gates)

/-- Only the product verification uses a probabilistic call. -/
def calls (D : ℕ) (i : Fin (D+10)) : Challenge.Call Ω s :=
  if i.val = 0 then t.service else .skip

def passed (D : ℕ) (i : Fin (D+10)) (w : Ω) : Prop :=
  i.val = 0 ∧ t.verified w

theorem received {w : Ω} (h : t.verified w) : t.service.received w := by
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  exact ⟨(t.after w).receipt h.2 j⟩

theorem run (D : ℕ) : Challenge.Call.Run (t.calls D) (t.passed D) := by
  intro w i pass _
  rw [calls,ite_eq_left pass.1]
  exact t.received pass.2


def correct (w : Ω) : Prop :=
  ∀ g ∈ (t.before (t.coins.tape w).1).gates,
    (g.z : ZMod t.cfg.p) = (g.x : ZMod t.cfg.p) * (g.y : ZMod t.cfg.p)

theorem rawCorrect (w : Ω) : t.service.raw.correct w ↔ t.correct w := Iff.rfl

variable [Fintype Ω]

open scoped Classical in
def bad : Finset Ω := univ.filter fun w => t.verified w ∧ ¬t.correct w

theorem memBad {w : Ω} : w ∈ t.bad ↔ t.verified w ∧ ¬t.correct w := by
  classical
  simp [bad]

theorem exactEvent (D : ℕ) :
    Checks.RawCall.falseAcceptance (fun i => (t.calls D i).raw) (t.passed D) = t.bad := by
  classical
  ext w
  rw [Checks.RawCall.falseAcceptance,mem_filter,memBad]
  constructor
  · rintro ⟨_,i,⟨slot,hw⟩,err⟩
    rw [calls,ite_eq_left slot,rawCorrect] at err
    exact ⟨hw,err⟩
  · rintro ⟨hw,err⟩
    exact ⟨mem_univ _,⟨0,by omega⟩,⟨rfl,hw⟩,fun h => err ((t.rawCorrect _).mp h)⟩

/-- The single service challenge is the only probabilistic test in this
schedule. This count includes an arbitrary decision to stop after the
challenge. No probability is conditioned on reaching verification. -/
theorem bound : 2^s * t.bad.card ≤ Fintype.card Ω := by
  have sub : t.bad ⊆ t.service.raw.bad := by
    intro w hw
    obtain ⟨verified,wrong⟩ := t.memBad.mp hw
    exact Checks.RawCall.mem_bad.mpr ⟨Challenge.Call.accepts (t.received verified),
      fun h => wrong ((t.rawCorrect w).mp h)⟩
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans t.service.raw.toTrial.rate

theorem trialBound (D : ℕ) :
    2^s * (Checks.RawCall.falseAcceptance (fun i => (t.calls D i).raw) (t.passed D)).card ≤
      Fintype.card Ω := by
  rw [t.exactEvent]
  exact t.bound

theorem sound {w : Ω} (hw : w ∉ t.bad) (ok : t.verified w) : t.correct w :=
  Classical.byContradiction fun e => hw (t.memBad.mpr ⟨ok,e⟩)

end Trial


namespace Step
variable (r : Step c)

theorem sizes (verified : r.Valid) :
    |r.tape.u| ≤ c.R*c.L^15 ∧ |r.tape.uAux| ≤ c.R*c.L^24 ∧
    |r.ordinary.read| ≤ c.L^4 ∧ |r.auxiliary.read| ≤ c.L^4 := by
  have short := shortPassed (r.prep.accepted verified.prep)
  have u := (decodeRow r.prep.atCall.valid r.prep.atCall.cover c.params.r c.large
    c.params.growth c.params.gap r.index (by decide) short.u).2
  have aux := (decodeRow r.prep.atCall.valid r.prep.atCall.cover c.params.r c.large
    c.params.growth c.params.gap r.index (by decide) short.uAux).2
  have x := checkedReply c.params.valid c.params.r c.large c.params.gap c.fieldFits
    (r.ordinary.checked verified.ordinary)
  have y := checkedReply c.params.valid c.params.r c.large c.params.gap c.fieldFits
    (r.auxiliary.checked verified.auxiliary)
  exact ⟨u.trans (c.params.increase (by decide)),aux.trans (c.params.increase (by decide)),
    (replySlack c.large c.fieldFits x).2,(replySlack c.large c.fieldFits y).2⟩

end Step

private theorem dropFn {α : Type} {n k : ℕ} (v : Fin n → α) (h : k < n) :
    (List.ofFn v).drop k = v ⟨k,h⟩ :: (List.ofFn v).drop (k+1) := by
  rw [List.drop_eq_getElem_cons (by simpa)]
  rw [List.getElem_ofFn]

namespace Post
variable {b : Prefix c} (u : Post b)

def cell (a : ℕ) (j : Fin b.count) : Circuit.Cell :=
  let r := b.step j
  ⟨⟨r.left,r.right,r.ordinary.read,r.auxiliary.read,
    .checked a (u.d j).read (u.e j).read,none⟩,r.tape⟩

def cells (a : ℕ) := List.ofFn (u.cell a)

/-- Adversarial replies d and e and the current stage do not change
the operand list that the coin challenges. -/
theorem aligned (a k : ℕ) :
    Checks.gateList (b.wires k) ((u.cells a).drop k) = b.gates.drop k := by
  by_cases hk : k < b.count
  · have tail := aligned a (k+1)
    rw [Prefix.wires, dite_eq_left hk] at tail
    rw [cells,Prefix.gates,dropFn _ hk,dropFn b.gate hk,Checks.gateList]
    exact congrArg (List.cons (b.gate ⟨k,hk⟩)) tail
  · rw [List.drop_eq_nil_of_le (by simpa [cells] using le_of_not_gt hk),
      List.drop_eq_nil_of_le (by simpa [Prefix.gates] using le_of_not_gt hk)]
    rfl
termination_by b.count-k

theorem gateList (a : ℕ) : Checks.gateList b.initial (u.cells a) = b.gates := by
  simpa only [Prefix.wires,List.drop_zero] using u.aligned a 0

theorem perCell {rounds a : ℕ} (ha : a < 2^s) (passed : u.decideRun rounds a = .verified) (j : Fin b.count) :
    let cell := u.cell a j
    cell.op.stage.controlled c.R c.L (Circuit.args cell.op (b.wires j.val)) cell.tape := by
  have ok := u.decisions.mp passed
  have ready := ok.1
  have replies := ok.2.2.1
  have bound : |(a : ℤ)| ≤ c.L := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast ha.le) c.params.bits
  have valid := b.stepValid ready j
  let r := b.step j
  exact (serviceGrowth c.params.valid r.prep.atCall.cover c.params.r c.large c.params.growth
    c.params.gap r.index (r.prep.accepted valid.prep) r.v r.vAux
    (x := ⟨(b.gate j).x,(b.gate j).y⟩)
    (b.readBound ready j.val r.leftOK) (b.readBound ready j.val r.rightOK) c.fieldFits bound
    ((u.d j).checked (replies j).1) ((u.e j).checked (replies j).2)
    (r.ordinary.checked valid.ordinary) (r.auxiliary.checked valid.auxiliary)).2.1


theorem cellsAt {rounds a : ℕ} (ha : a < 2^s)
    (pass : u.decideRun rounds a = .verified) (k : ℕ) :
    Circuit.bounded c.R c.L (b.wires k) ((u.cells a).drop k) ∧
    CellSizes c.R c.L ((u.cells a).drop k) ∧
    CellTests u.pre.f u.final.f c.q c.p c.h a (b.wires k) ((u.cells a).drop k) := by
  by_cases hk : k < b.count
  · have tail := cellsAt ha pass (k+1)
    rw [Prefix.wires,dite_eq_left hk] at tail
    let j : Fin b.count := ⟨k,hk⟩
    have ok := (u.decisions.mp pass).1
    let r := u.receipt pass j
    rw [cells,dropFn _ hk,Circuit.bounded,CellSizes,List.forall_mem_cons,CellTests]
    exact ⟨⟨u.perCell ha pass j,tail.1⟩,
      ⟨(b.step j).sizes (b.stepValid ok j),tail.2.1⟩,
      ⟨(u.d j).read,(u.e j).read,rfl,r.left,r.right,r.last⟩,tail.2.2⟩
  · rw [List.drop_eq_nil_of_le (by simpa [cells] using le_of_not_gt hk)]
    simp [Circuit.bounded,CellSizes,CellTests]
termination_by b.count-k

theorem cellProof {rounds a : ℕ} (ha : a < 2^s)
    (pass : u.decideRun rounds a = .verified) :
    Circuit.bounded c.R c.L b.initial (u.cells a) ∧ CellSizes c.R c.L (u.cells a) ∧
    CellTests u.pre.f u.final.f c.q c.p c.h a b.initial (u.cells a) := by
  simpa only [Prefix.wires,List.drop_zero] using u.cellsAt ha pass 0

theorem authenticated {rounds a : ℕ} (ha : a < 2^s)
    (pass : u.decideRun rounds a = .verified) :
    Circuit.authenticated c.p b.initial (u.cells a) := by
  obtain ⟨hb,sz,tests⟩ := u.cellProof ha pass
  exact (cellIdentity c.params.valid c.params.r c.large u.pre.gap u.final.gap
    a b.initial (u.cells a) hb sz tests).1

end Post

namespace Trial
variable {Ω : Type} [Fintype Ω] (t : Trial Ω s)

theorem acceptedCircuit {w : Ω} (hw : w ∉ t.bad) (ok : t.verified w) :
    let b := t.before (t.coins.tape w).1
    let cs := (t.after w).cells (t.alpha w)
    Circuit.authenticated t.cfg.p b.initial cs ∧ Circuit.correct t.cfg.p b.initial cs := by
  intro b cs
  refine ⟨(t.after w).authenticated (Nat.ofBits_lt_two_pow _) ok.2,Checks.circuitCorrect _ _ ?_⟩
  rw [show Checks.gateList b.initial cs = b.gates from (t.after w).gateList _]
  exact t.sound hw ok

theorem evaluation {w : Ω} (hw : w ∉ t.bad) (ok : t.verified w) :
    let b := t.before (t.coins.tape w).1
    let cs := (t.after w).cells (t.alpha w)
    Circuit.agrees t.cfg.p (Circuit.actual b.initial cs)
      (Circuit.compute b.initial (cs.map Circuit.Cell.op)) := by
  intro b cs
  exact Circuit.evaluate cs (fun _ => Int.ModEq.refl _) (t.acceptedCircuit hw ok).2

end Trial


namespace Prefix
variable (b : Prefix c)

/-- Honest input senders at the deadline distributed their actual input
plus a multiple of the field order. No condition is imposed on a slot
whose owner may be replaced at that deadline. -/
def HonestInputs (x ξ : Fin b.inputs → ℤ) : Prop :=
  ∀ j, (b.owner j).val ∉ b.deadline.f.corrupt →
    |x j| ≤ c.p ∧ |ξ j| ≤ c.R*c.L^5 ∧
    Agree c.q b.deadline.f.honest (b.input j).msg (fun _ => x j + c.p*ξ j)

/-- The evaluated input vector keeps the honest entries and uses the
field elements submitted by the extractor for all replacements. -/
def effective (x : Fin b.inputs → ℤ) (chosen : Fin b.inputs → Option (ZMod c.p))
    (i : ℕ) : ℤ :=
  if h : i < b.inputs then
    let j := (⟨i,h⟩ : Fin b.inputs)
    ((chosen j).getD (x j)).val
  else 0

theorem agreesExtracted {x ξ : Fin b.inputs → ℤ} (sent : b.HonestInputs x ξ)
    {chosen : Fin b.inputs → Option (ZMod c.p)}
    (picked : b.extraction = some chosen) :
    Circuit.agrees c.p b.initial (b.effective x chosen) := by
  classical
  have : NeZero c.p := ⟨c.prime.ne_zero⟩
  rw [b.extractionRule] at picked
  split at picked
  · rename_i lock
    have pick := Option.some.inj picked
    subst chosen
    intro i
    by_cases hi : i < b.inputs
    · let j : Fin b.inputs := ⟨i,hi⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ c.p).mp
      simp only [initial,effective,dite_eq_left hi,Int.cast_natCast,ZMod.natCast_zmod_val]
      by_cases hc : (b.owner j).val ∈ b.deadline.f.corrupt
      · rw [selection,ite_eq_left hc]
        rfl
      · obtain ⟨hx,hξ,dist⟩ := sent j hc
        rw [selection,ite_eq_right hc]
        exact b.extractHonest lock hx hξ dist
    · rw [initial,effective,dite_eq_right hi,dite_eq_right hi]
  · contradiction

end Prefix

namespace Post
variable {b : Prefix c} (u : Post b)

theorem actualFrom (a k : ℕ) (hk : k ≤ b.count) :
    Circuit.actual (b.wires k) ((u.cells a).drop k) = b.wires b.count := by
  by_cases h : k < b.count
  · have tail := actualFrom a (k+1) h
    rw [Prefix.wires,dite_eq_left h] at tail
    rw [cells,dropFn _ h,Circuit.actual]
    exact tail
  · have eq : k = b.count := by omega
    rw [eq,List.drop_eq_nil_of_le (by simp [cells]),Circuit.actual]
termination_by b.count-k

theorem actual (a : ℕ) :
    Circuit.actual b.initial (u.cells a) = b.wires b.count := by
  simpa only [Prefix.wires,List.drop_zero] using u.actualFrom a 0 (Nat.zero_le _)

end Post

namespace Trial
variable {Ω : Type} [Fintype Ω] (t : Trial Ω s)

/-- Every verified run off the counted error set has a defined deadline
selection. The canonical wires match the field computation on these
replacements together with the unmodified honest inputs. -/
theorem extractedEvaluation {w : Ω} (hw : w ∉ t.bad) (ok : t.verified w) :
    let b := t.before (t.coins.tape w).1
    let cs := (t.after w).cells (t.alpha w)
    ∀ x ξ, b.HonestInputs x ξ →
    ∃ chosen, b.extraction = some chosen ∧
      Circuit.agrees t.cfg.p (b.wires b.count)
        (Circuit.compute (b.effective x chosen) (cs.map Circuit.Cell.op)) := by
  intro b cs x ξ sent
  have picked := (t.after w).deadline ok.2
  refine ⟨_,picked,?_⟩
  rw [← (t.after w).actual (t.alpha w)]
  exact Circuit.evaluate cs (b.agreesExtracted sent picked) (t.acceptedCircuit hw ok).2

end Trial
end CRTActive.Run
