import Majority
/-!
Boolean inversion over all omission patterns. An omitted coordinate gives a
constant term. A retained coordinate multiplies the corresponding input bit.
The truncation discards terms before identifying any repeated inputs.
-/
namespace Pass
open Majority

def monomials : List Bool → Fn → Bool
  | [], c => c []
  | u::us, c =>
    monomials us (fun r => c (true::r)) ^^
    (u && monomials us (fun r => c (false::r)))

def pattern (r : List Bool) : Sites := r.map (fun bit => (bit, false))
def anf (f : Fn) (r : List Bool) := coefficient (pattern r) f
def omissions (r : List Bool) := (r.filter id).length

theorem inversion (u : List Bool) (f : Fn) : monomials u (anf f) = f u := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih =>
    let f0 : Fn := fun x => f (false::x)
    let f1 : Fn := fun x => f (true::x)
    have lo : (fun r => anf f (true::r)) = anf f0 := rfl
    have hi : (fun r => anf f (false::r)) = anf (fun x => f0 x ^^ f1 x) := by
      funext r
      exact (sumCoefficient (pattern r) f0 f1).symm
    rw [monomials, lo, hi, ih, ih]
    cases a <;> simp [f0, f1]

def top (g : Bool) (u : List Bool) := g && u.all id

theorem leading (g : Bool) (r : List Bool) :
    anf (top g) r = if omissions r = 0 then g else false := by
  induction r with
  | nil => simp [anf, coefficient, pattern, top, omissions]
  | cons a r ih =>
    have l : (fun x => top g (false::x)) = (fun _ => false) := by
      funext x
      simp [top]
    have h : (fun x => top g (true::x)) = top g := by
      funext x
      simp [top]
    have z : coefficient (pattern r) (fun _ => false) = false := by
      have hh := sumCoefficient (pattern r) (fun _ => false) (fun _ => false)
      simpa using hh
    cases a
    · change (coefficient (pattern r) (fun x => top g (false::x)) ^^
              coefficient (pattern r) (fun x => top g (true::x))) = _
      rw [l, h, z, Bool.false_xor]
      simpa [omissions, anf] using ih
    · change coefficient (pattern r) (fun x => top g (false::x)) = _
      rw [l, z]
      simp [omissions]

theorem linearEval (u : List Bool) (c d : Fn) :
    monomials u (fun r => c r ^^ d r) = (monomials u c ^^ monomials u d) := by
  induction u generalizing c d with
  | nil => rfl
  | cons a u ih =>
    rw [monomials, ih (fun r => c (true::r)) (fun r => d (true::r)),
        ih (fun r => c (false::r)) (fun r => d (false::r)), monomials, monomials]
    rw [Bool.and_xor_distrib_left]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (monomials u (fun r => d (true::r)))]

theorem sameLength (u : List Bool) (c d : Fn) (eq : ∀ r, r.length = u.length → c r = d r) :
    monomials u c = monomials u d := by
  induction u generalizing c d with
  | nil => exact eq [] rfl
  | cons a u ih =>
    rw [monomials, monomials, ih (fun r => c (true::r)) (fun r => d (true::r))
          (by intro r e; exact eq _ (by simp [e])),
        ih (fun r => c (false::r)) (fun r => d (false::r))
          (by intro r e; exact eq _ (by simp [e]))]

def truncate (h : Nat) (f : Fn) (r : List Bool) :=
  if omissions r < h then false else anf f r

/-- F uses the substituted masks b+u g^T. The old output contains only
terms missing at least h positions. The incoming output is F at the actual
input. This is an identity for every input list, with no distinctness premise. -/
theorem separate (h : Nat) (g : Bool) (u : List Bool) (F : Fn)
    (pos : 0 < h)
    (acc : ∀ r : List Bool, r.length = u.length → omissions r < h →
      anf F r = if omissions r = 0 then g else false) :
    (F u ^^ monomials u (truncate h F)) = (g && u.all id) := by
  have eq : monomials u (truncate h F) =
      monomials u (fun r => anf F r ^^ anf (top g) r) := by
    apply sameLength
    intro r len
    rw [leading, truncate]
    split
    · next he => rw [acc r len he, Bool.xor_self]
    · next he =>
        have nz : omissions r ≠ 0 := by omega
        simp [nz]
  rw [eq, linearEval, inversion, inversion, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  rfl

#print axioms Pass.inversion
#print axioms Pass.separate
end Pass
