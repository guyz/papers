module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! On any direction of constant difference, odd terms above degree one cancel. -/
namespace IndexOdd
open Finset
abbrev Bit := ZMod 2
variable {I : Type*} [DecidableEq I] [Fintype I]

def axis (i : I) : I → Bit := fun j => if j = i then 1 else 0
def mon (s : Finset I) (v : I → Bit) : Bit := ∏ j ∈ s, v j
def test (v : I → Bit) (P : (I → Bit) → Bit) : Bit :=
  ∑ i, v i * ((P (axis i + v) + P (axis i)) + (P v + P 0))

theorem twice : ∀ x : Bit, x+x=0 := by decide

theorem high {s : Finset I} (h : 2 ≤ s.card) (v : I → Bit) :
    test v (mon s) = (s.card : Bit) * mon s v := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  have z : mon s 0 = 0 := by
    obtain ⟨j,hj⟩ := hn
    exact prod_eq_zero hj rfl
  have u (i : I) : mon s (axis i) = 0 := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by
      rw [card_erase_eq_ite]
      split <;> omega)
    exact prod_eq_zero (mem_erase.mp hj).2 (ite_eq_right (mem_erase.mp hj).1)
  unfold test
  simp only [u,z,add_zero]
  have each (i : I) :
      v i * (mon s (axis i + v) + mon s v) = if i ∈ s then mon s v else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      have rest : ∏ j ∈ s.erase i, (axis i + v) j = ∏ j ∈ s.erase i, v j := by
        apply prod_congr rfl
        intro j hj
        simp [axis, (mem_erase.mp hj).1]
      unfold mon
      rw [← mul_prod_erase s _ hi, ← mul_prod_erase s v hi, rest]
      simp only [Pi.add_apply, axis, ite_true]
      have rel : ∀ a b : Bit, a * ((1+a)*b+a*b) = a*b := by decide
      exact rel _ _
    · have fix : mon s (axis i + v) = mon s v := by
        apply prod_congr rfl
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [axis,ne]
      rw [ite_eq_right hi,fix,twice,mul_zero]
  simp_rw [each]
  rw [← sum_filter, show (univ.filter fun i => i ∈ s) = s by ext; simp]
  simp [nsmul_eq_mul]

theorem mono (s : Finset I) (v : I → Bit) :
    test v (mon s) = if 2 ≤ s.card then (s.card : Bit) * mon s v else 0 := by
  split
  · exact high ‹_› v
  next h =>
    rcases show s.card = 0 ∨ s.card = 1 by omega with zero | one
    · rw [card_eq_zero.mp zero]
      simp [test,mon,twice]
    · obtain ⟨j,rfl⟩ := card_eq_one.mp one
      have rel : ∀ a b : Bit, (a+b+a)+(b+0)=0 := by decide
      simp only [test,mon,prod_singleton,Pi.add_apply,Pi.zero_apply,rel,mul_zero,sum_const_zero]

def polynomial (S : Finset (Finset I)) (c : Finset I → Bit) (v : I → Bit) :=
  ∑ s ∈ S, c s * mon s v

theorem cancel (S : Finset (Finset I)) (c : Finset I → Bit) (v : I → Bit)
    (shift : ∀ z, polynomial S c (z+v) + polynomial S c z =
      polynomial S c v + polynomial S c 0) :
    (∑ s ∈ S, if 2 ≤ s.card then c s * ((s.card : Bit) * mon s v) else 0) = 0 := by
  have vanish : test v (polynomial S c) = 0 := by
    simp only [test,shift,twice,mul_zero,sum_const_zero]
  have dist : test v (polynomial S c) = ∑ s ∈ S, c s * test v (mon s) := by
    simp only [test,polynomial,← sum_add_distrib,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro i _
    ring
  rw [dist] at vanish
  simp only [mono,mul_ite,mul_zero] at vanish
  exact vanish

end IndexOdd
#print axioms IndexOdd.cancel
