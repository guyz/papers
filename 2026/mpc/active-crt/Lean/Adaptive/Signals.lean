module
public import Adaptive.Checks
public import Adaptive.Layout
public import Adaptive.HybridCost

/-!
# Arithmetic transcript

The circuit has a fixed row for each operation. Its output slots are
marked by public bits. The choice of the two factors represents the
public wiring, including normalized additions and output copies.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Signals
open Circuit Gates Checks

variable {K : Type}

structure Instruction (K : Type) where
  key : K
  left : Arg
  right : Arg
  publish : Bool

abbrev Code (K : Type) := List (Instruction K)
abbrev Row (K : Type) := K → ℤ
abbrev Diff (K : Type) := K → ℤ × ℤ

inductive Phase (K : Type)
| early
| coin (α : ℕ)
| test (α : ℕ) (de : Diff K)
| release (α : ℕ) (de : Diff K) (answer : List ℤ)

def stage (k : K) : Phase K → Stage
| .early => .reduced
| .coin a => .challenged a
| .test a de | .release a de _ => .checked a (de k).1 (de k).2

def terminalAt (flag : Bool) : Phase K → Option ℤ
| .release _ _ y => if flag then some (y.headD 0) else none
| _ => none

def tail : Phase K → Phase K
| .release a de y => .release a de y.tail
| u => u

def layout (z c : Row K) (u : Phase K) : Code K → Layout K
| [] => []
| o::os =>
  (⟨o.left,o.right,z o.key,c o.key,stage o.key u,terminalAt o.publish u⟩,o.key) ::
    layout z c (tail u) os

def factors (o : Instruction K) (x : Wires) : Factors := ⟨o.left.read x,o.right.read x⟩

def clear (p : ℕ) (x : Wires) : Code K → List ℤ
| [] => []
| o::os =>
  let v := product (factors o x)
  (if o.publish then v % (p:ℤ) else 0) :: clear p (push (v % (p:ℤ)) x) os

def next (z : Row K) (v : K → Tape) (o : Instruction K) (x : Wires) :=
  push (output (z o.key) (v o.key)) x

def aux (v : K → Tape) (os : Code K) := os.map fun o => auxMessage (v o.key)

def main (z : Row K) (v : K → Tape) (x : Wires) : Code K → List ℤ
| [] => []
| o::os =>
  mainMessage (factors o x) (v o.key) :: main z v (next z v o x) os

def pending (a : ℕ) (z : Row K) (v : K → Tape) (x : Wires) :
    Code K → List (ℤ × ℤ)
| [] => []
| o::os =>
  (sx a (factors o x) (v o.key),sy (factors o x) (v o.key)) ::
    pending a z v (next z v o x) os

def residuals (de : Diff K) (a : ℕ) (z c : Row K) (v : K → Tape) :
    Code K → List ℤ :=
  List.map fun o =>
    verification a (de o.key).1 (de o.key).2 (z o.key) (c o.key) (v o.key)

def returned (p : ℕ) (D : ℤ) (y : List ℤ) (z : Row K) (v : K → Tape)
    (x : Wires) : Code K → List ℤ
| [] => []
| o::os =>
  (if o.publish then output (z o.key) (v o.key) +
    Masks.signedLift p D (y.headD 0 - product (factors o x)) else 0) ::
    returned p D y.tail z v (next z v o x) os

def actual (z : Row K) (v : K → Tape) (os : Code K) : List ℤ :=
  os.map fun o => if o.publish then output (z o.key) (v o.key) else 0

def prelim (p : ℕ) (de : Diff K) : Code K → List (ℤ × ℤ) → Prop
| [], [] => True
| o::os, e::es =>
  (de o.key).1 ≡ e.1 [ZMOD (p:ℤ)] ∧ (de o.key).2 ≡ e.2 [ZMOD (p:ℤ)] ∧
    prelim p de os es
| _, _ => False

def passed (p : ℕ) (l : List ℤ) : Prop := ∀ v ∈ l, (v : ZMod p) = 0

def fixed (z c : Row K) (v : K → Tape) (x : Wires) (os : Code K) :=
  gateList x (load (layout z c .early os) v)

end CRTActive.Signals
