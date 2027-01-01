import Point.Share

namespace Point
open Code Square
variable {A U : Type} [Fintype A] {d m : ℕ}

def oneHot (a : A → Fin 64) (j : A × Fin 64) : ℕ :=
  if a j.1 = j.2 then 1 else 0

theorem oneHotDist (a b : A → Fin 64) :
    dist (oneHot a) (oneHot b) = 2 * hd a b := by
  unfold dist hd
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : a j = b j
  · simp [oneHot, e, square]
  have aux (i : Fin 64) :
      square (oneHot a (j,i)) (oneHot b (j,i)) =
      (if a j = i then 1 else 0) + (if b j = i then 1 else 0) := by
    unfold oneHot square
    by_cases ha : a j = i
    · have hb : b j ≠ i := fun h => e (ha.trans h.symm)
      simp [ha,hb]
    by_cases hb : b j = i <;> simp [ha,hb]
  simp_rw [aux]
  simp [Finset.sum_add_distrib,e]

theorem trits (c : U → A → Fin 64) (card : Fintype.card A = 2^m)
    (sep : ∀ i y, i ≠ y → 2 * Fintype.card A ≤ 3 * hd (c i) (c y)) :
    HasDPF U 3 ((2^m * 64 + 1) * (m+2)) := by
  let H := (4*2^m+2)/3
  have pow : (2:ℕ)^(m+2) = 2^m * 4 := by rw [pow_add]; rfl
  have p : 0 < (2:ℕ)^m := by positivity
  have pos : 0 < H := by unfold H; omega
  have budget : 2^(m+2) ≤ 3*H := by unfold H; omega
  have eq : Fintype.card (A × Fin 64) = 2^m*64 := by simp [card]
  rw [← eq]
  refine construct (fun i => oneHot (c i)) pos budget ?_
  intro i y h
  rw [oneHotDist]
  have lo := sep i y h
  have hi := partition (c i) (c y)
  unfold H
  omega

theorem multi (c : U → A → Fin (2^d)) (card : Fintype.card A = 2^m) (pm : 1 ≤ m)
    (sep : ∀ i y, i ≠ y → 2 * Fintype.card A ≤ 3 * hd (c i) (c y)) :
    HasDPF U (2^(1+2*d)) ((2^m + 1) * (m+2*d)) := by
  have pos : 0 < (2:ℕ)^(m-1) := by positivity
  have eq : (2:ℕ)^m = 2*2^(m-1) := by
    nth_rw 2 [show (2:ℕ) = 2^1 by decide]
    rw [← pow_add, Nat.add_sub_of_le pm]
  have budget : (2:ℕ)^(m+2*d) ≤ 2^(1+2*d)*2^(m-1) := by
    rw [← pow_add, show 1 + 2*d + (m - 1) = m + 2*d by omega]
  rw [← card]
  refine construct (fun i j => (c i j).val) pos budget ?_
  intro i y h
  have s := sep i y h
  have g := gap (H := 2^(m-1)) (c i) (c y) (by omega) (by omega)
  rw [card, ← pow_mul, mul_comm d 2, ← pow_add] at g
  exact g

end Point
