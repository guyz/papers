import Point.Endpoints
import Mathlib.Data.Nat.Log

/- Explicit finite choices. The constants favor a uniform formula at N=2. -/
namespace Point
open Nat
variable {w s d z r : ℕ}

theorem outerChoice (hw : 2 ≤ w) :
    ∃ s, 6 ≤ s ∧ w ≤ s * 2^(s-4) ∧ s ≤ clog 2 w + 6 ∧ s * 2^s ≤ 192*w := by
  have witness : 6 ≤ clog 2 w + 6 ∧ w ≤ (clog 2 w + 6) * 2^(clog 2 w + 6-4) := by
    refine ⟨by omega, (le_pow_clog (by decide : 1<2) w).trans ?_⟩
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans
       (Nat.le_mul_of_pos_left _ (by omega))
  have ex : ∃ s, 6 ≤ s ∧ w ≤ s*2^(s-4) := ⟨_, witness⟩
  let s := Nat.find ex
  obtain ⟨hs,cap⟩ := Nat.find_spec ex
  refine ⟨s, hs, cap, Nat.find_min' ex witness, ?_⟩
  by_cases small : s = 6
  · rw [small]; omega
  have old : s-1 < s := by omega
  have prev : (s-1) * 2^(s-5) < w := by
    have bad := Nat.find_min ex old
    have h6 : 6 ≤ s-1 := by omega
    have eq : s-1-4=s-5 := by omega
    exact lt_of_not_ge (fun h => bad ⟨h6, by rw [eq]; exact h⟩)
  have aux := Nat.mul_le_mul_right (2^(s-5)) (show s ≤ 2*(s-1) by omega)
  have eq : (2:ℕ)^s = 32 * 2^(s-5) := by
    rw [show (32:ℕ) = 2^5 from rfl, ← pow_add, Nat.add_sub_of_le (show 5 ≤ s by omega)]
  rw [eq]
  rw [mul_assoc] at aux
  rw [← mul_assoc, mul_comm s 32, mul_assoc]
  omega

theorem innerChoice (hd : 6 ≤ d) (upper : d ≤ s) :
    ∃ z, 3*s ≤ d*2^z ∧ z ≤ s ∧ d * 2^z ≤ 6*s := by
  have witness : 3*s ≤ d*2^s := by
    exact Nat.mul_le_mul (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have ex : ∃ z, 3*s ≤ d * 2^z := ⟨_,witness⟩
  let z := Nat.find ex
  refine ⟨z,Nat.find_spec ex,Nat.find_min' ex witness,?_⟩
  by_cases e : z=0
  · rw [e,pow_zero,mul_one]; omega
  have prev : d * 2^(z-1) < 3*s :=
    lt_of_not_ge (Nat.find_min ex (show z-1 < z by omega))
  have eq : (2:ℕ)^z = 2^(z-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ z by omega)]
  rw [eq, ← mul_assoc]
  omega

theorem lengthBound (outer : s * 2^s ≤ 192*w)
    (inner : d * 2^z ≤ 6*s) : 2^(s+z+2) * d ≤ 4608*w := by
  calc
    2^(s+z+2)*d = 4 * 2^s * (d * 2^z) := by rw [pow_add,pow_add]; ring
    _ ≤ 4 * 2^s * (6*s) := Nat.mul_le_mul_left _ inner
    _ = 24 * (s * 2^s) := by ring
    _ ≤ 24 * (192*w) := Nat.mul_le_mul_left _ outer
    _ = _ := by ring

theorem codeAt (U : Type) [Fintype U] (size : Fintype.card U ≤ 2^w)
    (hs : 6 ≤ s) (cap : w ≤ s * 2^(s-4)) (hd : 6 ≤ d) (fit : 3*s ≤ d*2^z) :
    ∃ (A : Type) (_ : Fintype A) (c : U → A → Fin (2^d)),
      Fintype.card A = 2^(s+z+2) ∧
      ∀ i j, i ≠ j → 2 * Fintype.card A ≤ 3 * Code.hd (c i) (c j) := by
  have enough := size.trans (Nat.pow_le_pow_right (by decide : 0<2) cap)
  obtain ⟨A,fi,c,ca,sep⟩ := Code.code U enough hs hd fit
  refine ⟨A,fi,c,?_,sep⟩
  rw [ca,pow_add,pow_add]
  ring

end Point
