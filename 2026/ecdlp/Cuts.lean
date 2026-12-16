import Std
namespace Cuts
open Lean.Grind

theorem independentBit (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    x+y = (x+y)%2 + 2*x*y := by
  have a : x=0 ∨ x=1 := by omega
  have b : y=0 ∨ y=1 := by omega
  rcases a with h|h <;> rcases b with g|g <;> simp [h,g]

theorem decode (h d c : Nat) (hd : d < h) :
    (d+h*c)%h=d ∧ (d+h*c)/h=c := by
  constructor
  · simp [Nat.mod_eq_of_lt hd]
  · rw [Nat.add_mul_div_left _ _ (by omega : 0<h), Nat.div_eq_of_lt hd]
    omega

theorem productCount (a b t : Nat) (eq : a=b+2*t) :
    a=b ↔ t=0 := by omega

theorem nodeBudget (K J r E N killed : Nat)
    (hr : 1 ≤ r) (hj : 2 ≤ J)
    (hn : N = 1+E+3*K*r*J) (hk : killed ≤ 2*K*r) :
    K*(3*J-2) < N-killed := by
  have he : K*(3*J-2)+2*K=3*K*J := by
    have hh : K*(3*J-2)+K*2=K*(3*J) := by
      rw [←Nat.left_distrib]
      congr 1; omega
    rw [Nat.mul_comm 2 K, hh]
    grind
  have hr' := Nat.mul_le_mul_left (K*(3*J-2)) hr
  have aux : K*(3*J-2)*r+2*K*r=3*K*r*J := by
    rw [← Nat.right_distrib, he]
    grind
  omega

end Cuts
#print axioms Cuts.independentBit
#print axioms Cuts.decode
#print axioms Cuts.productCount
#print axioms Cuts.nodeBudget
