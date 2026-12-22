module
public import Adaptive.Rounds

/-!
# Revealing the full parallel blocks

Both machines disclose the same independent remainder after showing
the challenge. The outside continuation may depend arbitrarily on the
remainder. Sum the pointwise bound over its entire sample space.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Network
open Replay Finset
variable {X Ω I S T Q A A' W : Type} {lam : ℕ}

theorem withExtra [Fintype I] [Fintype Ω] {f g : I → Ω → W}
    (ok : ∀ i, System.TV lam (f i) (g i)) :
    System.TV lam (fun a : I × Ω => f a.1 a.2) (fun a => g a.1 a.2) := by
  intro test inst
  let count (h : I → Ω → W) (i : I) := (univ.filter fun w => test (h i w)).card
  have total (h : I → Ω → W) :
      (univ.filter fun a : I × Ω => test (h a.1 a.2)).card = ∑ i, count h i := by
    simp only [count,Finset.card_filter,Fintype.sum_prod_type]
  have less (h k : I → Ω → W) (e : ∀ i, System.TV lam (h i) (k i)) :
      2^lam * ((∑ i, count h i) - ∑ i, count k i) ≤ Fintype.card I * Fintype.card Ω := by
    have one (i : I) : 2^lam * (count h i - count k i) ≤ Fintype.card Ω :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (e i test)
    have le : ∑ i, count h i ≤ (∑ i, (count h i - count k i)) + ∑ i, count k i := by
      rw [← sum_add_distrib]
      exact sum_le_sum (fun i _ => Nat.sub_le_iff_le_add.mp le_rfl)
    refine (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr le)).trans ?_
    rw [Finset.mul_sum]
    simpa using (sum_le_sum (s := univ) (fun i _ => one i))
  dsimp only
  rw [total,total,Fintype.card_prod]
  rcases le_total (∑ i, count g i) (∑ i, count f i) with h | h
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact less f g ok
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact less g f (by intro i u dec; dsimp only; rw [add_comm]; exact ok i u)

def extend (showTo : I → A → A') (m : Machine X Ω Q A S) :
    Machine X (I × Ω) Q A' (I × S) where
  start x a := (a.1,m.start x a.2)
  step z q :=
    let answer := m.step z.2 q
    ((z.1,answer.1),showTo z.1 answer.2)

def fixExtra (showTo : I → A → A') (i : I) : Driver Q A' W → Driver Q A W
  | .stop v => .stop v
  | .ask q k => .ask q (fun a => fixExtra showTo i (k (showTo i a)))

theorem runExtra (showTo : I → A → A') (m : Machine X Ω Q A S)
    (a : I) (d : Driver Q A' W) (s : S) :
    d.run (extend showTo m).step (a,s) = (fixExtra showTo a d).run m.step s := by
  induction d generalizing s with
  | stop => rfl
  | ask q k ih => exact ih _ _

theorem extendSecure [Fintype I] [Fintype Ω] (showTo : I → A → A')
    {r : Machine X Ω Q A S} {u : Machine X Ω Q A T} (good : Local lam W r u) :
    Local lam W (extend showTo r) (extend showTo u) := by
  intro x d
  have same {V : Type} (m : Machine X Ω Q A V) :
      (extend showTo m).execute x d =
        fun w => m.execute x (fixExtra showTo w.1 d) w.2 :=
    funext fun w => runExtra showTo m w.1 d (m.start x w.2)
  rw [same,same]
  exact withExtra (fun i => good x (fixExtra showTo i d))

end CRTActive.Network
namespace CRTActive.Hybrid.Wire
open Network Protocol
variable {γ : Type} {d : Sizes Empty} {t s lam : ℕ} (c : Spec γ d t s)

abbrev Spare (lam s : ℕ) := Coin.Bits ((s ⌈/⌉ lam) * lam - s)
abbrev Blocks (lam s : ℕ) := Fin (s ⌈/⌉ lam) → Coin.Bits lam

theorem enoughBits (s : ℕ) (h : 0 < lam) : s ≤ (s ⌈/⌉ lam) * lam := by
  simpa using Coin.enoughBlocks s (by decide : 0 < 1) h

def divide (s : ℕ) (h : 0 < lam) : Blocks lam s ≃ Spare lam s × Coin.Bits s :=
  (Coin.flatten _ _ Bool).trans (Coin.cut (enoughBits s h))

def allCoins (lam : ℕ) (r : Spare lam s) (msg : Notice c) :
    Notice c × Option (Blocks lam s) :=
  (msg, match msg with
    | .coin a => if h : 0 < lam then some ((divide s h).symm (r,a)) else none
    | _ => none)

theorem completeBits (h : 0 < lam) (r : Spare lam s) (a : Coin.Bits s) :
    (allCoins c lam r (.coin a)).2 = some ((divide s h).symm (r,a)) := by
  simp [allCoins,h]

theorem challengePrefix (h : 0 < lam) (r : Spare lam s) (a : Coin.Bits s) (i : Fin s) :
    Coin.flatten _ _ Bool ((divide s h).symm (r,a)) (i.castLE (enoughBits s h)) = a i := by
  rw [← Coin.cut_prefix (enoughBits s h) (Coin.flatten _ _ Bool ((divide s h).symm (r,a))) i]
  exact congrArg (fun z => z.2 i) ((divide s h).apply_symm_apply (r,a))

end CRTActive.Hybrid.Wire
