module
public import Strong23.Count

/-! Integer estimates for the fixed alphabet. No logarithms or rounded reals. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype

theorem bernoulliNat (a b m : ℕ) :
    (a+b)^m * (a+b) ≤ a^m * (a+b) + (a+b)^m * (m*b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have x := Nat.mul_le_mul_right (a+b) ih
    have y := Nat.mul_le_mul_right (b*(a+b)) (Nat.pow_le_pow_left (Nat.le_add_right a b) m)
    rw [pow_succ, pow_succ]
    calc
      _ = (a+b)^m * (a+b) * (a+b) := rfl
      _ ≤ _ := x
      _ = a^m * a * (a+b) + (a+b)^m * (a+b) * (m*b) + a^m * (b*(a+b)) := by ring
      _ ≤ _ := Nat.add_le_add_left y _
      _ = _ := by ring

theorem twice (a b m : ℕ) (ha : 0 < a) (h : 2 * (m*b) ≤ a+b) :
    (a+b)^m ≤ 2 * a^m := by
  have h₁ := Nat.mul_le_mul_left 2 (bernoulliNat a b m)
  have h₂ := Nat.mul_le_mul_left ((a+b)^m) h
  rw [mul_add 2, ← mul_assoc 2 (a^m), mul_left_comm 2 ((a+b)^m) (m*b)] at h₁
  have h₃ := h₁.trans (Nat.add_le_add_left h₂ _)
  rw [two_mul] at h₃
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h₃) (by omega)

theorem blocks (a b m k n : ℕ) (ha : 0 < a) (h : 2 * (m*b) ≤ a+b)
    (hn : n ≤ m*k) : (a+b)^n ≤ 2^k * a^n := by
  let r := m*k - n
  have e : n+r = m*k := Nat.add_sub_of_le hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) ha)
  calc
    _ ≤ (a+b)^n * (a+b)^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right a b) _)
    _ = ((a+b)^m)^k := by rw [← pow_add, e, pow_mul]
    _ ≤ (2 * a^m)^k := Nat.pow_le_pow_left (twice a b m ha h) _
    _ = 2^k * a^n * a^r := by rw [mul_pow, ← pow_mul, ← e, pow_add a, mul_assoc]

/-- Losses from the blank digit and the sum over edge indices are paid separately. -/
theorem rate (h t q b r s ell : ℕ) (hb : b = 2^40) (hq : q+1 = b^4)
    (ht : 4 ≤ t) (hh : h ≤ 640000000 * (t+1))
    (hc : r * b^(t-3) * b^(3*h) ≤ (b^4)^(4*h) * (b+2)^(3*h))
    (hr : q^(4*h) * ell ≤ r * s) :
    2^(38*t-122) * ell ≤ s := by
  have bp : 0 < b := by rw [hb]; decide
  have qp : 0 < q := by have : q+1 = 2^160 := by rw [hq,hb,←pow_mul]
                        omega
  have qloss : (b^4)^(4*h) ≤ 2^(t+1) * q^(4*h) := by
    rw [← hq]
    apply blocks q 1 (2^159) _ _ qp
    · rw [hq,hb,←pow_mul]
      decide
    · omega
  have bloss : (b+2)^(3*h) ≤ 2^(t+1) * b^(3*h) := by
    apply blocks b 2 (2^38) _ _ bp
    · rw [hb]
      decide
    · omega
  have e : b^(t-3) = 2^(38*t-122) * (2^(t+1) * 2^(t+1)) := by
    rw [hb, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have calc₁ := Nat.mul_le_mul_right s (hc.trans (Nat.mul_le_mul qloss bloss))
  have calc₂ := Nat.mul_le_mul_right (b^(t-3) * b^(3*h)) hr
  have final : 2^(38*t-122) * ell * (q^(4*h) * (2^(t+1) * 2^(t+1)) * b^(3*h)) ≤
      s * (q^(4*h) * (2^(t+1) * 2^(t+1)) * b^(3*h)) := by
    calc
      _ = q^(4*h) * ell * (b^(t-3) * b^(3*h)) := by rw [e]; ring
      _ ≤ _ := calc₂
      _ = r * b^(t-3) * b^(3*h) * s := by ring
      _ ≤ _ := calc₁
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right final
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos qp)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) (Nat.pow_pos bp))

end Strong23
