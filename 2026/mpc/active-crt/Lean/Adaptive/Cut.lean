module
public import Adaptive.Branch
public import Adaptive.Slots
public import Adaptive.Boxed
public import Adaptive.Tree

@[expose] public section
noncomputable section
namespace CRTActive.Protocol
open Slots Distribution Branch Replay

/-- A uniform draw for every potential role, even after early termination.
Rest contains all field coins for the public challenges. -/
structure Sizes (δ : Type) where
  n : ℕ
  inputs : ℕ
  R : ℕ
  B : ℕ
  level : δ → ℕ
  hr : 1 ≤ R
  hl : 2 ≤ 2^B

variable {γ δ Rest Q A : Type}

abbrev Index (γ : Type) (d : Sizes δ) := Slot γ δ d.n d.inputs
def rad (d : Sizes δ) : Index γ d → ℕ := radius d.R (2^d.B) d.level
abbrev Space (γ Rest : Type) (d : Sizes δ) := Boxed.Tape (rad (γ := γ) d) Rest

instance (d : Sizes δ) (i : Index γ d) : NeZero (rad d i) :=
  ⟨(radius_pos d.hr d.hl d.level i).ne'⟩

/-- Data determined by a fixed prefix and two assignments. The inverse
uses the same dealer subset and exchanges the two assignments. -/
structure Cut (γ : Type) (d : Sizes δ) where
  cfg : Conf γ δ
  sched : Schedule cfg
  nextD : ℤ
  before : Circuit.Wires
  after : Circuit.Wires
  covers : cfg.m+1 ≤ d.n
  unused : ∀ i, d.inputs ≤ i → after i = before i

abbrev deck {d : Sizes δ} (w : Space γ Rest d) := unpack (Boxed.widen w).2

namespace Cut
variable {d : Sizes δ} (f : Cut γ d) (w : Space γ Rest d)

def source := (w.1,visible f.sched f.cfg.D f.before (deck w))
def target := (w.1,visible f.sched f.nextD f.after (deck w))

def OK : Prop :=
  Ready f.sched f.nextD f.before f.after (deck w) ∧
    Scaled f.sched f.nextD d.R (↑(2^d.B : ℕ)) d.level f.before f.after (deck w)

variable [DecidableEq γ]

def changed := run f.sched f.cfg.D f.nextD f.before f.after (deck w)
def forward : Space γ Rest d :=
  Boxed.narrow _ (w.1,pack d.n d.inputs (f.changed w))
def backward : Space γ Rest d :=
  Boxed.narrow _ (w.1,pack d.n d.inputs
    (run f.sched f.nextD f.cfg.D f.after f.before (deck w)))

variable [Fintype γ] [Fintype δ] [DecidableEq δ] [Fintype Rest]

theorem exactMove (h : f.OK w) (he : w ∉ Boxed.edge (rad d) Rest d.B) :
    Boxed.widen (f.forward w) = (w.1,pack d.n d.inputs (f.changed w)) := by
  apply Boxed.fit he
  intro i
  have b := displacement h.1 h.2
  have e := Slots.close (n := d.n) (I := d.inputs) d.hl b i
  unfold deck at e
  rw [pack_unpack] at e
  exact e

theorem readback (h : f.OK w) (he : w ∉ Boxed.edge (rad d) Rest d.B) :
    deck (f.forward w) = f.changed w := by
  unfold deck
  rw [f.exactMove w h he]
  unfold changed run
  dsimp only
  apply unpack_pack_move h.1.geom f.covers
  exact f.unused

theorem view (h : f.OK w) (he : w ∉ Boxed.edge (rad d) Rest d.B) :
    f.target (f.forward w) = f.source w := by
  unfold target source
  rw [f.readback w h he]
  exact Prod.ext rfl (publicEq h.1)

theorem invert (h : f.OK w) (he : w ∉ Boxed.edge (rad d) Rest d.B) :
    f.backward (f.forward w) = w := by
  unfold backward
  rw [f.readback w h he]
  unfold changed
  rw [Branch.recover h.1]
  unfold deck
  rw [pack_unpack]
  exact Boxed.narrow_widen w

end Cut
end CRTActive.Protocol
