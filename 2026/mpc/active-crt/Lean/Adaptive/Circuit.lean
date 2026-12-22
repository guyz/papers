module
public import Adaptive.Gates

/-!
A circuit in topological order. Wire zero is the latest result.
Replies in an instruction are the data already fixed on the current
branch. Missing replies in a partial layer can have any fixed value.
No later gate has read them. Unused instructions retain their tape.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Circuit
open Masks Gates

abbrev Wires := ℕ → ℤ

inductive Arg
| literal (z : ℤ)
| wire (i : ℕ)
| plus (i j : ℕ)
| minus (i j : ℕ)

def Arg.read (x : Wires) : Arg → ℤ
| .literal z => z
| .wire i => x i
| .plus i j => x i + x j
| .minus i j => x i - x j

def agrees (m : ℤ) (x y : Wires) := ∀ i, x i ≡ y i [ZMOD m]

theorem readEq {m : ℤ} {x y : Wires} (h : agrees m x y) (a : Arg) :
    a.read x ≡ a.read y [ZMOD m] := by
  cases a with
  | literal z => exact Int.ModEq.refl _
  | wire i => exact h i
  | plus i j => exact (h i).add (h j)
  | minus i j => exact (h i).sub (h j)

def push (z : ℤ) (x : Wires) : Wires
| 0 => z
| i+1 => x i

theorem pushEq {m a b : ℤ} {x y : Wires} (h : agrees m x y) (hab : a ≡ b [ZMOD m]) :
    agrees m (push a x) (push b y) := by
  rintro (_|i)
  · exact hab
  · exact h i

structure Op where
  left : Arg
  right : Arg
  reply : ℤ
  auxReply : ℤ
  stage : Stage
  release : Option ℤ

structure Cell where
  op : Op
  tape : Tape

def args (o : Op) (x : Wires) : Factors := ⟨o.left.read x, o.right.read x⟩
def eval (o : Op) (x : Wires) := product (args o x)
def wire (c : Cell) := output c.op.reply c.tape
def extend (c : Cell) (x : Wires) := push (wire c) x

def move (p D A B : ℤ) (o : Op) (x y : Wires) : ℤ :=
  match o.release with
  | none => regularMove p D (args o x) (args o y)
  | some r => terminalMove p A B r (eval o x) (eval o y)

def change (p D A B : ℤ) (x y : Wires) (c : Cell) : Cell :=
  ⟨c.op, translate p D c.op.stage (args c.op x) (args c.op y)
    (move p D A B c.op x y) c.tape⟩

def shift (p D A B : ℤ) (x y : Wires) : List Cell → List Cell
| [] => []
| c::cs =>
  let b := change p D A B x y c
  b :: shift p D A B (extend c x) (extend b y) cs

variable {p D A B : ℤ} {x y : Wires}

theorem moveReverse (hp : 0 < p) (odd : p % 2 = 1) (o : Op) (x y : Wires) :
    move p D B A o y x = -move p D A B o x y := by
  unfold move
  cases o.release with
  | none => exact regularReverse hp odd _ _ _
  | some r => exact terminalReverse _ _ _ _ _ _

theorem changeReverse (hp : 0 < p) (odd : p % 2 = 1) (c : Cell) :
    change p D B A y x (change p D A B x y c) = c := by
  simp only [change, moveReverse (D := D) (B := B) (A := A) hp odd c.op x y,
    Gates.replay hp odd]

/-- The inverse recomputes all integer differences on the new tape. -/
theorem reverse (hp : 0 < p) (odd : p % 2 = 1) (cs : List Cell) :
    shift p D B A y x (shift p D A B x y cs) = cs := by
  induction cs generalizing x y with
  | nil => rfl
  | cons c cs ih =>
    rw [shift, shift]
    simp only [changeReverse hp odd, ih]

def terminal (p A : ℤ) (o : Op) (x : Wires) (t : Tape) : List ℤ :=
  match o.release with
  | none => []
  | some r => [output o.reply t + signedLift p A (r-eval o x)]

/-- These are sufficient integer statistics for every raw gate opening.
They include the king's data even when the king is honest. The actual
coordinates are their reductions, with the other senders held fixed. -/
def raw (p A : ℤ) (x : Wires) (c : Cell) : List ℤ :=
  let o := c.op
  let a := args o x
  let t := c.tape
  let m := mainMessage a t
  auxMessage t :: (match o.stage with
  | .unused => []
  | .reduced => [m]
  | .challenged α => [m, sx α a t, sy a t]
  | .checked α d e => m :: sx α a t :: sy a t ::
    verification α d e o.reply o.auxReply t :: terminal p A o x t)

def openings (p A : ℤ) (x : Wires) : List Cell → List (List ℤ)
| [] => []
| c::cs => raw p A x c :: openings p A (extend c x) cs

theorem rawEq (p D A B : ℤ) (x y : Wires) (c : Cell) :
    raw p B y (change p D A B x y c) = raw p A x c := by
  obtain ⟨o,t⟩ := c
  let z := move p D A B o x y
  let a := args o x
  let b := args o y
  have term (s : Stage) (hs : s ≠ .unused) :
      terminal p B o y (translate p D s a b z t) = terminal p A o x t := by
    unfold terminal
    cases h : o.release with
    | none => rfl
    | some r =>
      have hmove : z = terminalMove p A B r (eval o x) (eval o y) := by
        simp only [z,move,h]
      simp only [hmove, outputExact _ _ _ _ _ _ hs,terminalVisible]
  have main (s : Stage) (h : s ≠ .unused) := mainVisible p D a b z t h
  have pre (s : Stage) (α : ℤ) (h : s.hasChallenge α) := preliminaryVisible p D a b z t h
  dsimp only [a,b,z] at term main pre
  simp only [raw, change, auxVisible]
  cases o.stage with
  | unused => rfl
  | reduced => simp only [main .reduced (by simp)]
  | challenged α =>
    have h := pre (.challenged α) α (Or.inl rfl)
    simp only [main (.challenged α) (by simp),h.1,h.2]
  | checked α d e =>
    have h := pre (.checked α d e) α (Or.inr ⟨_,_,rfl⟩)
    simp only [main (.checked α d e) (by simp),h.1,h.2,verificationVisible,
      term (.checked α d e) (by simp)]

theorem openingsEq (p D A B : ℤ) (x y : Wires) (cs : List Cell) :
    openings p B y (shift p D A B x y cs) = openings p A x cs := by
  induction cs generalizing x y with
  | nil => rfl
  | cons c cs ih => simp only [shift, openings, rawEq, ih]

/-- Each row request of the translated circuit is solvable on the same
set of honest dealers. The preliminary equations are required only
where their votes have completed successfully. -/
def authenticated (p : ℤ) (x : Wires) : List Cell → Prop
| [] => True
| c::cs => Authenticated p c.op.stage (args c.op x) c.tape ∧
    authenticated p (extend c x) cs

def requests (p D A B : ℤ) (x y : Wires) : List Cell → List Tape
| [] => []
| c::cs =>
    requested p D c.op.stage (args c.op x) (args c.op y) (move p D A B c.op x y) c.tape ::
      requests p D A B (extend c x) (extend (change p D A B x y c) y) cs

theorem validRow (cop : IsCoprime p D) (cop' : IsCoprime p B) (nested : D ∣ B)
    (h : agrees D x y) (c : Cell) (ha : Authenticated p c.op.stage (args c.op x) c.tape) :
    Valid p D c.op.stage (args c.op x) (args c.op y) (move p D D B c.op x y) c.tape := by
  have dx := (readEq h c.op.left).dvd
  have dy := (readEq h c.op.right).dvd
  unfold move
  cases c.op.release with
  | none => exact regularValid cop dx dy ha
  | some r =>
    exact terminalValid cop cop' nested dx dy ha (Int.ModEq.refl _) (Int.ModEq.refl _) r

theorem solvable (cop : IsCoprime p D) (cop' : IsCoprime p B) (nested : D ∣ B)
    (h : agrees D x y) (cs : List Cell) (ha : authenticated p x cs) :
    ∀ r ∈ requests p D D B x y cs, Admissible p D r := by
  induction cs generalizing x y with
  | nil => simp [requests]
  | cons c cs ih =>
    rw [authenticated] at ha
    have a := Gates.admissible cop (validRow cop cop' nested h c ha.1)
    rw [requests]
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · exact e.symm ▸ a
    apply ih _ ha.2 _ e
    apply pushEq h
    have e : ∀ r : Tape, D ∣ r.u → c.tape.u ≡ c.tape.u + r.u [ZMOD D] := by
      intro z hz
      rwa [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact (Int.ModEq.refl c.op.reply).sub (e _ a.u)

theorem backRequests (hp : 0 < p) (odd : p % 2 = 1) (cs : List Cell) :
    requests p D B A y x (shift p D A B x y cs) =
    (requests p D A B x y cs).map Neg.neg := by
  induction cs generalizing x y with
  | nil => rfl
  | cons c cs ih =>
    simp only [shift, requests, changeReverse hp odd, ih, List.map_cons]
    simp only [change, moveReverse (D := D) (A := A) (B := B) hp odd c.op x y,
      backRequest hp odd]

/-- A check of all the field equations implies equality with ordinary
circuit evaluation on the submitted inputs, for every output wire. -/
def correct (p : ℤ) (x : Wires) : List Cell → Prop
| [] => True
| c::cs => wire c ≡ eval c.op x [ZMOD p] ∧ correct p (extend c x) cs

def compute (x : Wires) : List Op → Wires
| [] => x
| o::os => compute (push (eval o x) x) os

def actual (x : Wires) : List Cell → Wires
| [] => x
| c::cs => actual (extend c x) cs

theorem evaluate (cs : List Cell) (h : agrees p x y) (hc : correct p x cs) :
    agrees p (actual x cs) (compute y (cs.map Cell.op)) := by
  induction cs generalizing x y with
  | nil => exact h
  | cons c cs ih =>
    rw [correct] at hc
    apply ih _ hc.2
    exact pushEq h (hc.1.trans ((readEq h _).mul (readEq h _)))

theorem transfer (cop : IsCoprime p D) (cop' : IsCoprime p B)
    (nested : D ∣ B) (h : agrees D x y) (cs : List Cell) (ha : authenticated p x cs)
    (hc : correct p x cs) (used : ∀ c ∈ cs, c.op.stage ≠ .unused) :
    correct p y (shift p D D B x y cs) := by
  induction cs generalizing x y with
  | nil => trivial
  | cons c cs ih =>
    rw [correct] at hc
    rw [authenticated] at ha
    have v := validRow cop cop' nested h c ha.1
    have hw : wire (change p D D B x y c) = wire c + move p D D B c.op x y :=
      outputExact _ _ _ _ _ _ (used c List.mem_cons_self) _
    rw [shift, correct]
    constructor
    · rw [hw]
      exact (hc.1.add v.correct).trans (by
        unfold eval
        rw [add_sub_cancel]; exact Int.ModEq.refl _)
    · apply ih _ ha.2 hc.2 (fun z hz => used z (List.mem_cons_of_mem _ hz))
      apply pushEq h
      rw [hw, Int.modEq_iff_dvd, add_sub_cancel_left]
      exact v.z

end CRTActive.Circuit
