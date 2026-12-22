module
public import Adaptive.Causal
public import Adaptive.Concrete
public import Adaptive.Freeze
public import Adaptive.Signals
public import Adaptive.Layers
public import Adaptive.Ideal

/-!
# Interactive arithmetic in the three-service hybrid

We enlarge the adversarial interface. It gives the outside driver the
full integer statistics for openings, even when the real king is honest.
The driver may supply any replies admitted by the singleton checks.
The public circuit, row numbers and input owners are fixed before play.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid
open Finset Protocol Replay Signals Concrete Interaction

variable {γ : Type} {d : Sizes Empty} {t s : ℕ}
abbrev K (γ : Type) (d : Sizes Empty) (t : ℕ) := Concrete.Key γ d.n t
abbrev Roster (d : Sizes Empty) := Replay.SetOf d.n
abbrev Coins (γ : Type) (d : Sizes Empty) (s : ℕ) := Space γ (Coin.Bits s) d

structure Spec (γ : Type) (d : Sizes Empty) (t s : ℕ) where
  pub : Public d s t
  prime : pub.p.Prime
  large : 2^s < pub.p
  majority : 2*t < d.n
  params : Checks.Parameters pub.q (range d.n) d.n (d.n-t) pub.p s d.R (level d)
  owner : ℕ → Fin d.n
  code : Code (K γ d t)
  unique : (code.map Instruction.key).Nodup
  literals : ∀ o ∈ code, literal (level d) o.left ∧ literal (level d) o.right

structure Deal (γ : Type) where
  senders : Finset ℕ
  supplied : γ → ℕ → Gates.Tape

structure Batch (γ : Type) (d : Sizes Empty) (t : ℕ) where
  mask : Deal γ
  frozen : Roster d
  replacements : Circuit.Wires
  z : Row (K γ d t)
  c : Row (K γ d t)

inductive Clock (γ : Type) (d : Sizes Empty) (t : ℕ)
| setup
| aux (mask : Deal γ)
| gates (b : Batch γ d t) (i : ℕ)
| coin (b : Batch γ d t)
| test (b : Batch γ d t) (de : Diff (K γ d t))
| released (b : Batch γ d t) (de : Diff (K γ d t)) (decision : Option Bool)

def Clock.anchor : Clock γ d t → Option (Batch γ d t)
| .setup | .aux _ | .gates .. => none
| .coin b | .test b _ | .released b _ _ => some b

/-- At the input deadline all replacements are irrevocable. Each gate
reply is fixed before the next masked product can be inspected. -/
structure Submission (γ : Type) (d : Sizes Empty) (t : ℕ) where
  mask : Deal γ
  inputs : Circuit.Wires
  auxiliary : Row (K γ d t)
  ordinary : Row (K γ d t)
  de : Diff (K γ d t)
  deliver : Bool

structure Exposed (γ : Type) where
  coins : γ → Gates.Tape
  owned : ℕ → Option (ℤ × ℤ)
  columns : γ → ℕ → Fin 6 → ℤ
  slots : ℕ → ℤ

structure Transcript (s : ℕ) where
  aux : List ℤ := []
  products : List ℤ := []
  bits : Option (Coin.Bits s) := none
  pre : List (ℤ × ℤ) := []
  last : List ℤ := []
  released : List ℤ := []
  decision : Option (Option (List ℤ)) := none

abbrev View (γ : Type) (d : Sizes Empty) (s : ℕ) :=
  (Fin d.n → Option (Exposed γ)) × Transcript s

def blankDeal (γ : Type) : Deal γ := ⟨∅,fun _ _ => Circuit.blank⟩

def beginning (m : Deal γ) : Batch γ d t :=
  ⟨m,∅,fun _ => 0,fun _ => 0,fun _ => 0⟩

def Clock.data : Clock γ d t → Batch γ d t
| .setup => beginning (blankDeal _)
| .aux m => beginning m
| .gates b _ | .coin b | .test b _ | .released b _ _ => b

namespace Spec
variable (c : Spec γ d t s) (x : Circuit.Wires)

def normalize (i : ℕ) : ℤ :=
  if i < d.inputs then Masks.centered c.pub.p (x i) else 0

def partialInput (T : Roster d) : Circuit.Wires := Ideal.known c.owner T (c.normalize x)
def deadline (b : Batch γ d t) : Ideal.Deadline d.n := ⟨c.owner,b.frozen,b.replacements⟩
def ideal (b : Batch γ d t) : List ℤ :=
  clear c.pub.p (Ideal.effective (c.deadline b) (c.normalize x)) c.code

def frame (b : Batch γ d t) (w : Deck γ) : Frame γ where
  corrupt := b.mask.senders
  dealer := b.mask.supplied
  owner i := (c.owner i).val
  replace := roster b.frozen
  submitted := b.replacements
  saved i := if c.owner i ∈ b.frozen then w.input i else 0

def inputs (T : Roster d) (b : Batch γ d t) (w : Deck γ) :=
  wires (c.frame b w) c.pub.p (c.partialInput x T) w
def masks (m : Deal γ) (w : Deck γ) :=
  table (c.frame (beginning m) w) d.n t c.pub.p w

def disclosedAt (T : Roster d) (w : Deck γ) (r : Roster d)
    (j : Fin d.n) : Option (Exposed γ) :=
  if j ∈ r then some {
    coins := fun k => Distribution.rawCoins (w.gate k) j.val
    owned := fun i => if c.owner i = j then some (c.partialInput x T i,w.input i) else none
    columns := fun k i a =>
      Slots.point (Gates.distributions c.pub.p (w.gate k) i) a % (c.pub.q j.val : ℤ)
    slots := fun i => (c.partialInput x T i + c.pub.p*w.input i) % (c.pub.q j.val : ℤ)
  } else none

def preView (b : Batch γ d t) (w : Deck γ) (a : Coin.Bits s) (T : Roster d) :
    Transcript s where
  aux := Signals.aux (c.masks b.mask w) c.code
  products := Signals.main b.z (c.masks b.mask w) (c.inputs x T b w) c.code
  bits := some a
  pre := pending (Nat.ofBits a) b.z (c.masks b.mask w) (c.inputs x T b w) c.code

def testView (b : Batch γ d t) (w : Deck γ) (a : Coin.Bits s) (T : Roster d)
    (de : Diff (K γ d t)) : Transcript s :=
  {c.preView x b w a T with
    last := residuals de (Nat.ofBits a) b.z b.c (c.masks b.mask w) c.code}

def released (b : Batch γ d t) (w : Deck γ) (T : Roster d) : List ℤ :=
  if T = univ then Signals.actual b.z (c.masks b.mask w) c.code
  else returned c.pub.p (c.pub.D (roster T)) (c.ideal x b) b.z
    (c.masks b.mask w) (c.inputs x T b w) c.code

def output (b : Batch γ d t) (w : Deck γ) (T : Roster d) : List ℤ :=
  if T = univ then (c.released x b w T).map (fun v => v % (c.pub.p:ℤ))
  else c.ideal x b

def trace (T : Roster d) (w : Deck γ) (a : Coin.Bits s) : Clock γ d t → Transcript s
| .setup => {}
| .aux m => {aux := Signals.aux (c.masks m w) c.code}
| .gates b i =>
    {aux := Signals.aux (c.masks b.mask w) c.code
     products := (Signals.main b.z (c.masks b.mask w) (c.inputs x T b w) c.code).take (Signals.available c.code i)}
| .coin b => c.preView x b w a T
| .test b de => c.testView x b w a T de
| .released b de flag =>
    {c.testView x b w a T de with
      released := c.released x b w T
      decision := flag.map fun ok => if ok then some (c.output x b w T) else none}

def read (T : Roster d) (w : Coins γ d s) (r : Roster d) (h : Clock γ d t) :
    View γ d s :=
  (c.disclosedAt x T (deck w) r,c.trace x T (deck w) w.1 h)


def Small (z : Row (K γ d t)) : Prop := ∀ k, HybridCost.accepts c.pub.p (z k)
def Pair (de : Diff (K γ d t)) : Prop :=
  ∀ k, HybridCost.accepts c.pub.p (de k).1 ∧ HybridCost.accepts c.pub.p (de k).2

def LegalMask (r : Roster d) (m : Deal γ) : Prop :=
  m.senders ⊆ roster r ∧ ∀ j i, i ∈ m.senders →
    HybridCost.accepts ((d.R:ℤ)*level d^5) (m.supplied j i).u ∧
    HybridCost.accepts ((d.R:ℤ)*level d^14) (m.supplied j i).a ∧
    HybridCost.accepts ((d.R:ℤ)*level d^14) (m.supplied j i).b ∧
    HybridCost.accepts ((d.R:ℤ)*level d^14) (m.supplied j i).uAux

def Replace (r : Roster d) (input : Circuit.Wires) : Prop :=
  ∀ i, c.owner i ∈ r → HybridCost.accepts ((d.R:ℤ)*level d^7) (input i)

def PrefixOK (b : Batch γ d t) (i : ℕ) (z : Row (K γ d t)) : Prop :=
  ∀ o ∈ c.code.take i, z o.key = b.z o.key

open scoped Classical in
def tick (r : Roster d) (log : Transcript s) (q : Submission γ d t) :
    Clock γ d t → Clock γ d t
| .setup =>
    if LegalMask r q.mask then .aux q.mask else .setup
| .aux m =>
    if c.Replace r q.inputs ∧ c.Small q.auxiliary then
      .gates ⟨m,r,q.inputs,fun _ => 0,q.auxiliary⟩ 0 else .aux m
| .gates b i =>
    if i < c.code.length then
      if c.Small q.ordinary ∧ c.PrefixOK b i q.ordinary then
        .gates {b with z := q.ordinary} (i+1) else .gates b i
    else .coin b
| .coin b =>
    if c.Pair q.de ∧ prelim c.pub.p q.de c.code log.pre then .test b q.de else .coin b
| .test b de =>
    if passed c.pub.p log.last then .released b de none else .test b de
| .released b de none => .released b de (some q.deliver)
| .released b de (some choice) => .released b de (some choice)

def update (r : Roster d) (h : Clock γ d t) (a : View γ d s)
    (q : Option (Submission γ d t)) : Clock γ d t :=
  match q with
  | none => h
  | some u => c.tick r a.2 u h

theorem saved (b : Batch γ d t) (w : Deck γ) : Saved (c.frame b w) w := by
  intro i hi
  simp only [frame,mem_roster] at hi
  simp [frame,hi]

theorem exposed {r : Roster d} {b : Batch γ d t} {u : Setup d s t}
    (old : u.old = roster r) (deal : b.mask.senders ⊆ roster r)
    (input : b.frozen ⊆ r) (w : Deck γ) : Concrete.Exposed u (c.frame b w) := by
  rw [← old] at deal
  exact ⟨deal,old.symm ▸ roster_mono input⟩

theorem smallInput (T : Roster d) (i : ℕ) : 2*|c.partialInput x T i| < c.pub.p := by
  have pos : (0:ℤ) < c.pub.p := by exact_mod_cast c.pub.pos
  have odd : (c.pub.p:ℤ) % 2 = 1 := by exact_mod_cast c.pub.odd
  simp only [partialInput,Ideal.known,normalize]
  split
  · split
    · exact Masks.centeredBound pos odd _
    · simpa using pos
  · simpa using pos

theorem assignment (b : Batch γ d t) (w : Deck γ) (T U : Roster d)
    (sub : T ⊆ U) (small : T.card ≤ t) :
    Assign (c.pub.setupFin T U sub small) (c.frame b w) (c.partialInput x T)
      (c.partialInput x U) := by
  refine ⟨?_,?_,c.smallInput x T,c.smallInput x U⟩
  · intro i hi
    have m := mem_roster.mp (show (c.owner i).val ∈ roster T from hi)
    simp [partialInput,Ideal.known,m,sub m]
  · intro i hi
    simp [partialInput,Ideal.known,normalize, Nat.not_lt.mpr hi]

theorem effective (T : Roster d) (b : Batch γ d t) (w : Deck γ) :
    Circuit.agrees c.pub.p (c.inputs x T b w)
      (Ideal.effective (c.deadline b) (c.partialInput x T)) := by
  intro i
  by_cases e : c.owner i ∈ b.frozen <;>
    simp [inputs,wires,frame,Ideal.effective,deadline,e,Int.modEq_iff_dvd]

def phase (a : Coin.Bits s) : Clock γ d t → Phase (K γ d t)
| .setup | .aux _ | .gates .. => .early
| .coin _ => .coin (Nat.ofBits a)
| .test _ de => .test (Nat.ofBits a) de
| .released b de _ => .release (Nat.ofBits a) de (c.ideal x b)

def plan (h : Clock γ d t) (a : Coin.Bits s) : Concrete.Layout γ d.n t :=
  layout h.data.z h.data.c (c.phase x a h) c.code

theorem keys {J : Type} (os : Code J) (z v : Row J) (u : Phase J) :
    (layout z v u os).map Prod.snd = os.map Instruction.key := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih => simp only [layout,List.map_cons,ih]

theorem distinct (h : Clock γ d t) (a : Coin.Bits s) :
    ((c.plan x h a).map Prod.snd).Nodup := by
  rw [plan,keys]
  exact c.unique

def window (T U : Roster d) (h : Clock γ d t) (w : Coins γ d s)
    (sub : T ⊆ U) (small : T.card ≤ t) : Cut γ d :=
  Concrete.cut (c.pub.setupFin T U sub small) (c.frame h.data (deck w))
    (c.plan x h w.1) (c.distinct x h w.1) _ _ (c.assignment x h.data (deck w) T U sub small)

variable [DecidableEq γ]
def translate (back : Bool) (T U : Roster d) (h : Clock γ d t) (w : Coins γ d s) :
    Coins γ d s :=
  if legal : T ⊆ U ∧ T.card ≤ t then
    let f := c.window x T U h w legal.1 legal.2
    if back then f.backward w else f.forward w
  else w

def kernel : Kernel d.n t (Coins γ d s) (Clock γ d t)
    (Option (Submission γ d t)) (View γ d s) where
  initial := .setup
  read := c.read x
  update := c.update
  shift := c.translate x false
  undo := c.translate x true

abbrev Driver (γ : Type) (d : Sizes Empty) (t s : ℕ) (W : Type) :=
  Outside d.n (Option (Submission γ d t)) (View γ d s) W

end Spec
end CRTActive.Hybrid
