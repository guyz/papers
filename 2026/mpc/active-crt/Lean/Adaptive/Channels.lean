module
public import Adaptive.UC
public import Adaptive.Adapter

/-!
# Synchronous channel actions

A sending tick fixes the then-honest coordinates first. Only subsequent
ticks consume the other submissions. A held offer records the entire
batch before a decision. A disclosure never changes its roster.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Finset Protocol Network Signals Interaction
open Concrete (roster)
open HybridCalls (Frozen Packet Offer Projection BoundLeak)
open scoped Classical
variable {γ W : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

abbrev Frames := ℕ → Packet
abbrev MaskMail (γ : Type) := γ → ℕ → ℕ → Gates.Tape
abbrev Inbox (d : Sizes Empty) := Fin d.n → List ℤ

structure Payload (γ : Type) where
  masks : MaskMail γ
  shares : Frames
  king : Frames
  replies : Frames
  terminal : ℕ → Frames
  wellFormed : ℕ → Bool
  votes : Frames

inductive Action (γ : Type) (d : Sizes Empty)
| notify (i : Fin d.n)
| state (i : Fin d.n)
| advance (p : Payload γ)
| answer (allow : Bool)
| inspect

def snapshot (r : Roster d) : Frozen d.n :=
  ⟨range d.n \ roster r,sdiff_subset⟩

theorem locked (r : Roster d) : (snapshot r).corrupt = roster r :=
  Finset.sdiff_sdiff_eq_self (Concrete.roster_sub _)

def select (r : Roster d) (messages : Inbox d) (j : Fin d.n) : List ℤ :=
  if j ∈ r then messages j else []

def coords (i : ℕ) (xs : List ℤ) := xs.map (fun x => x % (c.pub.q i : ℤ))

def openedColumn (p : ℤ) (a : Gates.Tape) : Gates.Tape :=
  ⟨a.u,a.u+p*a.v,a.a,a.b,a.uAux,a.uAux+p*a.vAux⟩

theorem rawColumn (p : ℤ) (a : Gates.Dealers) (j : ℕ) :
    openedColumn p (Distribution.rawCoins a j) = Gates.distributions p a j := rfl

/-- If the owner was still honest at the sending tick, subsequent
corruption cannot change the committed submission. -/
def lockedMasks (old : Roster d) (v : View γ d s) (m : MaskMail γ) : MaskMail γ :=
  fun j i k => if i ∈ roster old then m j i k
    else if hi : i < d.n then
      ((v.1 ⟨i,hi⟩).map fun e => openedColumn c.pub.p (e.coins j)).getD Circuit.blank
    else Circuit.blank

def lockedInput (old : Roster d) (v : View γ d s) (m : Frames) : Frames :=
  fun i k => if c.owner i ∈ old then m i k
    else
      let a := ((v.1 (c.owner i)).bind fun e => e.owned i).getD (0,0)
      a.1+c.pub.p*a.2

theorem restoredMask (old r : Roster d) (x : Circuit.Wires) (T : Roster d)
    (w : Coins γ d s) (h : Clock γ d t) (m : MaskMail γ) (j : γ)
    (i : Fin d.n) (now : i ∈ r) (thenHonest : i ∉ old) (k : ℕ) :
    lockedMasks c old (c.read x T w r h) m j i.val k =
      Gates.distributions c.pub.p ((deck w).gate j) i.val := by
  simp [lockedMasks,thenHonest,Spec.read,Spec.disclosedAt,now,rawColumn]

theorem restoredInput (old r : Roster d) (x : Circuit.Wires) (T : Roster d)
    (w : Coins γ d s) (h : Clock γ d t) (m : Frames) (i k : ℕ)
    (now : c.owner i ∈ r) (thenHonest : c.owner i ∉ old) :
    lockedInput c old (c.read x T w r h) m i k =
      c.partialInput x T i + c.pub.p*(deck w).input i := by
  simp [lockedInput,thenHonest,Spec.read,Spec.disclosedAt,now]

def pack (old r : Roster d) (v : View γ d s) (q : Payload γ) : Adapter.Pack γ d :=
  ⟨snapshot r,snapshot r,fun i => (c.owner i).val,
    lockedMasks c old v q.masks,lockedInput c old v q.shares⟩

/-- A mask or input leak contains the actual offer, with no projection
of the honest private submissions beyond the service specification. -/
inductive Notice (c : Spec γ d t s)
| idle
| masks (leaks : γ → Fin d.n → Fin 4 → Offer (BoundLeak c.pub.q))
| bounds (leaks : List (Offer (BoundLeak c.pub.q)))
| zero (leaks : List (Offer (Fin (d.n-t) → Projection c.pub.q)))
| coin (bits : Coin.Bits s)
| privateMail (visible : Inbox d)
| distribution (exposed : Fin d.n → Option (Exposed γ))
| disclosure (state : Exposed γ) (received : List (List ℤ))
| outcome (result : Option (List ℤ))

def gather (z : List ℤ) (old : Roster d) (q : Payload γ) : Frames :=
  fun j => Adapter.gathered (snapshot old) (q.king j) (fun _ => z) j

def returnRows (king : Fin d.n) (r : Roster d) (msg : Frames) (q : Payload γ) : Frames :=
  if king ∈ r then q.replies else fun j _ => Adapter.reduce c (msg j)

def inKing (king : Fin d.n) (count : ℕ) (msg : Frames) : Inbox d :=
  fun i => if i = king then (List.range count).flatMap fun j =>
    (List.range d.n).map fun k => msg j k % (c.pub.q k : ℤ)
  else coords c i.val ((List.range count).map fun j => msg j i.val)

def fromKing (count : ℕ) (msg : Frames) : Inbox d :=
  fun i => coords c i.val ((List.range count).map fun j => msg j i.val)

def ids (os : Code (K γ d t)) := os.map Instruction.key

def replies (r : Roster d) (king : Fin d.n) (ms : Frames)
    (os : Code (K γ d t)) (off : ℕ := 0) : Adapter.Replies γ d t :=
  fun k => ⟨snapshot r,king,ms (off+(ids os).idxOf k),false⟩

def kingCheck (r : Roster d) (king : Fin d.n) (ms : Frames) (n : ℕ) :=
  (List.range n).map fun j => HybridCalls.bounds (snapshot r) c.pub.q king.val c.pub.p (ms j)

def zeroChecks (r : Roster d) (xs : List ℤ) :=
  (List.range (Adapter.blocks t xs.length d)).map
    (Adapter.test c ⟨fun _ => snapshot r,fun _ => false⟩ (fun _ => xs))

def eligible {V : Type} (l : List (Offer V)) := l.all Offer.eligible

def terminalPackets (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i j : ℕ) : Packet :=
  fun k => if k ∈ roster sent then p.terminal i j k else Adapter.readAt xs j

def receive (sent : Roster d) (xs : List ℤ) (p : Payload γ) : Inbox d :=
  fun i => (List.range xs.length).flatMap fun j =>
    (List.range d.n).map fun k => terminalPackets sent xs p i.val j k % (c.pub.q k : ℤ)

def flag (sent : Roster d) (xs : List ℤ) (p : Payload γ) (i : ℕ) :=
  HybridCalls.recipientVote c.pub.q d.n ((d.R:ℤ)*Concrete.level d^18) (if sent = ∅ then true else p.wellFormed i)
    (fun j : Fin xs.length => terminalPackets sent xs p i j.val)

def flagPackets (old : Roster d) (bit : ℕ → ℤ) (p : Payload γ) : Adapter.Columns :=
  fun k => (List.range d.n).map fun i => if i ∈ roster old then p.votes i k else bit i

def voteChecks (r old : Roster d) (bit : ℕ → ℤ) (p : Payload γ) :=
  (List.range (Adapter.blocks t d.n d)).map
    (Adapter.test c ⟨fun _ => snapshot r,fun _ => false⟩ (flagPackets old bit p))

end CRTActive.Hybrid.Wire
