import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/- Local algebra used in the paper. A variable of type R can itself
   be a polynomial. The identities do not assume characteristic two. -/
namespace ArithmeticPIR
open Finset
variable {R : Type*} [CommRing R]

theorem shifted (x y w t : R) :
    (x + w*y*t) - y*(w*t) = x := by ring

theorem commonMask (r b u c g : R) :
    (r + c*u*g) - u*(b + c*g) = r - u*b := by ring

theorem commonStep (x y w g : R) (r : ℕ) :
    (x + w^(r+1)*g) - w*(y+w^r*g) = x - w*y := by ring

theorem slotWalk (g w : R) (X : ℕ → R) (h : X 0 = -g) (e : ℕ) :
    (∑ i ∈ range e, w^(e-1-i) * (X (i+1) - w*X i)) - X e = w^e * g := by
  induction e with
  | zero => simp [h]
  | succ e ih =>
    rw [sum_range_succ]
    have main : (∑ i ∈ range e, w^(e+1-1-i) * (X (i+1) - w*X i)) =
        w * (∑ i ∈ range e, w^(e-1-i) * (X (i+1) - w*X i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      rw [show e+1-1-i = e-1-i+1 by omega, pow_succ]
      ring
    rw [main, show e+1-1-e = 0 by omega, pow_zero, pow_succ]
    rw [show w^e*w*g = w*(w^e*g) by ring, ← ih]
    ring

theorem correction (a b c d t : R) (h : a = b + t*c) :
    a*d = b*d + t*(c*d) := by rw [h]; ring

theorem packet (x y f g : R) :
    x*y - f*g = (x-f)*y + f*(y-g) := by ring

theorem twoDigits (p x y a b : R) :
    (x + p*a)*(y + p*b) = x*y + p*(a*y+x*b+p*a*b) := by ring

theorem valuationCut (p : R) (k d : ℕ) (hk : p^k = 0) (hle : k ≤ d)
    (a : R) : p^d * a = 0 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, hk, zero_mul, zero_mul]

theorem paired (a b c d : R) :
    (a-b)*c + b*c + d = a*c+d := by ring

theorem signedTensor (x a b c d u v s t r h l : R) :
    (x+a)*(s+u)*r + (x+b)*t*(r-l) + (x+c)*(s-v)*h +
      (x+d)*(t+v)*(h+l) - x*(s+t)*(r+h) =
    (x*u*r + x*v*l + a*s*r + b*t*r + c*s*h + d*t*h) +
      (a*u*r - c*v*h + d*v*h + d*v*l - b*t*l + d*t*l) := by ring

-- Over the integers the three-owner parity identity needs a correction.
theorem threeBlocks (a b c d e f : R) :
    (a+b)*(c+d)*(e+f) =
    (a*c+b*d)*(e+f) + (a*e+b*f)*(c+d) + (c*e+d*f)*(a+b)
      - 2*(a*c*e + b*d*f) := by ring

end ArithmeticPIR
