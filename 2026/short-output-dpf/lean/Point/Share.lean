import Point.Code
import Mathlib.Data.ZMod.Basic

/- A scheme has keys and tapes on the full binary cube. At target i, its
   keys are (r, perm i r). The protocol is defined even on the dummy query. -/
namespace Point

def HasDPF (U : Type) (q k : ℕ) : Prop :=
  ∃ (perm : U → Equiv.Perm (Fin (2^k))) (f g : U → Fin (2^k) → Fin q),
    ∀ i y r, f y r = g y (perm i r) ↔ i = y

theorem identicalLaw {U : Type} {k : ℕ} (perm : U → Equiv.Perm (Fin (2^k)))
    (i : U) (test : Fin (2^k) → ℕ) :
    ∑ r, test (perm i r) = ∑ r, test r := Equiv.sum_comp (perm i) test

theorem HasDPF.widen {U : Type} {q k r : ℕ}
    (h : HasDPF U q k) (le : q ≤ r) : HasDPF U r k := by
  obtain ⟨p, f, g, ok⟩ := h
  refine ⟨p, fun y a => Fin.castLE le (f y a), fun y a => Fin.castLE le (g y a), ?_⟩
  intro i y x
  simp [ok]

theorem hideBit {X : Type} {k q : ℕ} (h : HasDPF (Option X) q k) :
    ∃ (perm : Option X → Equiv.Perm (Fin (2^k))) (f g : X → Fin (2^k) → Fin q),
    ∀ (i y : X) (bit : Bool) r,
     f y r = g y (perm (if bit then some i else none) r) ↔ bit = true ∧ i = y := by
  obtain ⟨p, f, g, ok⟩ := h
  refine ⟨p, fun y => f (some y), fun y => g (some y), ?_⟩
  intro i y bit r
  cases bit <;> simp [ok]

namespace Square
open Code
variable {A : Type} [Fintype A] {P H : ℕ}
abbrev Key (A : Type) (P : ℕ) := (A → ZMod P) × ZMod P
def square (a b : ℕ) : ℕ := ((a - b) + (b - a)) ^ 2
def dist (a b : A → ℕ) : ℕ := ∑ j, square (a j) (b j)

theorem gap {Q : ℕ} (a b : A → Fin Q)
    (low : H ≤ hd a b) (width : H ≤ Fintype.card A) :
    H ≤ dist (fun j => (a j).val) (fun j => (b j).val) ∧
    dist (fun j => (a j).val) (fun j => (b j).val) + H ≤ Fintype.card A * Q ^ 2 := by
  constructor
  · refine low.trans ?_
    unfold dist hd
    apply Finset.sum_le_sum
    intro j _
    by_cases e : a j = b j
    · simp [e]
    simp only [ite_eq_right e, square]
    have ne : (a j).val ≠ (b j).val := fun h => e (Fin.ext h)
    exact Nat.pow_pos (by omega)
  · apply le_trans (Nat.add_le_add_left width _)
    have hm : Fintype.card A = ∑ _j : A, 1 := by simp
    have hq : Fintype.card A * Q ^ 2 = ∑ _j : A, Q ^ 2 := by simp
    unfold dist
    conv_lhs => rhs; rw [hm]
    rw [hq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hlt : (a j).val - (b j).val + ((b j).val - (a j).val) < Q := by omega
    exact Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)

def liftWord (a : A → ℕ) : Key A P := (fun j => a j, ∑ j, (a j : ZMod P) ^ 2)
def score (b : A → ℕ) (r : Key A P) : ZMod P :=
  r.2 - ∑ j, 2 * (b j : ZMod P) * r.1 j
def offsetScore (b : A → ℕ) (r : Key A P) : ZMod P :=
  score b r + ∑ j, (b j : ZMod P) ^ 2

theorem square_cast (a b : ℕ) :
    (square a b : ZMod P) = ((a : ZMod P) - (b : ZMod P)) ^ 2 := by
  unfold square
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

theorem shift (b a : A → ℕ) (r : Key A P) :
    offsetScore b (r + liftWord a) = score b r + (dist a b : ZMod P) := by
  unfold offsetScore score dist
  simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, liftWord, Nat.cast_sum, square_cast]
  rw [add_sub_assoc, add_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [sub_eq_add_neg r.2, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply congrArg (r.2 + ·)
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [NeZero P]
def bucket (H : ℕ) (z : ZMod P) := z.val / H

theorem bucket_bound (z : ZMod P) (pos : 0 < H) (q : ℕ) (bound : P ≤ q * H) :
    bucket H z < q :=
  (Nat.div_lt_iff_lt_mul pos).mpr (z.val_lt.trans_le bound)

theorem different (a : ZMod P) (d : ℕ) (pos : 0 < H)
    (low : H ≤ d) (high : d + H ≤ P) :
    bucket H a ≠ bucket H (a+(d : ZMod P)) := by
  have hd : (d : ZMod P).val = d := ZMod.val_natCast_of_lt (by omega)
  intro e
  unfold bucket at e
  have a1 := Nat.div_mul_le_self a.val H
  have b1 := Nat.div_mul_le_self (a+(d : ZMod P)).val H
  have a2 := @Nat.lt_div_mul_add a.val H pos
  have b2 := @Nat.lt_div_mul_add (a+(d : ZMod P)).val H pos
  rw [← e] at b1 b2
  by_cases hw : a.val + (d : ZMod P).val < P
  · rw [ZMod.val_add_of_lt hw] at b1 b2
    omega
  · rw [ZMod.val_add_of_le (le_of_not_gt hw)] at b1 b2
    omega

theorem correct {U : Type} (c : U → A → ℕ) (pos : 0 < H)
    (sep : ∀ i j, i ≠ j → H ≤ dist (c i) (c j) ∧ dist (c i) (c j) + H ≤ P)
    (i y : U) (r : Key A P) :
    bucket H (score (c y) r) = bucket H (offsetScore (c y) (r + liftWord (c i))) ↔ i = y := by
  rw [shift]
  constructor
  · intro eq
    by_contra h
    exact different _ _ pos (sep i y h).1 (sep i y h).2 eq
  · rintro rfl
    simp [dist, square]

theorem construct {U : Type} {p q : ℕ} (c : U → A → ℕ) (pos : 0 < H)
    (budget : 2^p ≤ q * H)
    (sep : ∀ i j, i ≠ j → H ≤ dist (c i) (c j) ∧ dist (c i) (c j) + H ≤ 2^p) :
    HasDPF U q ((Fintype.card A + 1) * p) := by
  classical
  have cards : Fintype.card (Key A (2^p)) = 2^((Fintype.card A + 1) * p) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ, ← pow_mul, mul_comm p]
  let e := Fintype.equivFinOfCardEq cards
  let perm (i : U) : Equiv.Perm (Fin (2^((Fintype.card A + 1)*p))) :=
    (e.symm.trans (Equiv.addRight (liftWord (c i)))).trans e
  let label (z : ZMod (2^p)) : Fin q := ⟨bucket H z, bucket_bound z pos q budget⟩
  refine ⟨perm, fun y r => label (score (c y) (e.symm r)),
          fun y r => label (offsetScore (c y) (e.symm r)), ?_⟩
  intro i y r
  have eq : e.symm (perm i r) = e.symm r + liftWord (c i) := by
    simp [perm]
  dsimp only
  rw [eq, Fin.ext_iff]
  exact correct c pos sep i y (e.symm r)

end Square
end Point
