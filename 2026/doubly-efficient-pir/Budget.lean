import Std
/-!
A discrete version of the length and slot argument in Theorem 3.2.
At height j use the scale S = 2^j. Multiply all h-budgets by a
common integer large enough to pay for a leaf and the local charges.
A join collects children at the same scale. A lift pads a shorter branch.
Local estimates on ratios and logarithms are inputs to the theorem.
-/
namespace Budget

inductive Forest : Nat → Nat → Nat → Prop
  | leaf {t x : Nat} (small : x ≤ t) : Forest 1 t x
  | join {s t u x y : Nat} : Forest s t x → Forest s u y → Forest s (t+u) (x+y)
  | node {s t m x y : Nat} :
      Forest s m y →
      8*s*m ≤ (8*s+1)*t →
      2*s*x ≤ t →
      Forest (2*s) t (y+x)

theorem positive {s t y : Nat} (f : Forest s t y) : 1 ≤ s := by
  induction f with
  | leaf => exact Nat.le_refl _
  | join _ _ ih _ => exact ih
  | node _ _ _ ih => omega

theorem lift {s t y : Nat} (f : Forest s t y) : Forest (2*s) t y :=
  Forest.node (x := 0) f (Nat.mul_le_mul_right t (Nat.le_succ _)) (by simp)

theorem step (m s t x y : Nat) (hs : 1 ≤ s)
    (hr : 2*s*y + 6*m ≤ 8*s*m)
    (hab : 8*s*m ≤ (8*s+1)*t)
    (hx : 2*s*x ≤ t) : 2*s*(y+x) + 3*t ≤ 8*s*t := by
  by_cases h : t ≤ m
  · rw [Nat.add_mul, Nat.one_mul] at hab
    rw [Nat.mul_add]
    omega
  · have ht := Nat.mul_le_mul_left (8*s-6) (Nat.le_of_not_ge h)
    have hm : 8*s-6+6 = 8*s := by omega
    have e : (8*s-6)*t + 6*t = 8*s*t := by rw [← Nat.add_mul, hm]
    have g : (8*s-6)*m + 6*m = 8*s*m := by rw [← Nat.add_mul, hm]
    rw [Nat.mul_add]
    omega

theorem potential {s t y : Nat} (f : Forest s t y) : s*y + 3*t ≤ 4*s*t := by
  induction f with
  | leaf small => simp only [Nat.one_mul, Nat.mul_one]; omega
  | join _ _ l r =>
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  | @node s t m x y child growth localCost ih =>
    have ch : 2*s*y + 6*m ≤ 8*s*m := by
      have hh := Nat.mul_le_mul_left 2 ih
      grind
    have claim := step m s t x y (positive child) ch growth localCost
    rw [← Nat.mul_assoc 4 2 s]
    exact claim

theorem total {s t y : Nat} (f : Forest s t y) : y ≤ 4*t := by
  have h := potential f
  have eq : 4*s*t = s*(4*t) := by grind
  rw [eq] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h) (positive f)

#print axioms Budget.total
end Budget
