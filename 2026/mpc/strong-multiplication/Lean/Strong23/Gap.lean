module
public import Strong23.Rate

/-! The numerical separation, given the support, shift and mask hypotheses. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {P S K H J Q : Type} [Field K] [Fintype H] [DecidableEq H]
    [Fintype Q] [DecidableEq Q] [Fintype J] [Zero J] [DecidableEq J]
    [Fintype P] [Fintype S] [DecidableEq S]

theorem exponentialGap {I : P → Type} [∀ p, Fintype (I p)]
    {R : P → Input H Q → Input H Q → Diagonal H Q → Prop}
    (s : Shares P S (Input H Q) (Input H Q) (Diagonal H Q) K I R)
    (m : Mask J K) (d : Labels H J → K) (h0 : d 0 = 1)
    (low : P → Labels H J → Prop)
    (sh : ∀ p, Shift d (tensor (block m)) (low p) (R p))
    (t : ℕ) (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t+1))
    (hq : card Q + 1 = 2^160) (hj : card J ≤ 3)
    (cover : ∀ p a, ¬low p a → d a ≠ 0 → t - 3 ≤ weight a) :
    2^(38*t-122) * card S ≤ ∑ p, card (I p) := by
  let b : ℕ := 2^40
  have hq' : card Q + 1 = b^4 := by unfold b; rw [← pow_mul]; exact hq
  have main := sizeBound s m d h0 low sh (fun a => Fin (budget (b^4) (t-3) a))
    (fun p a hp ha => profile m _ _ hq'.symm a (cover p a hp ha))
  simp only [Fintype.card_fin] at main
  exact rate (card H) t (card Q) b _ _ _ rfl hq' ht hh (countBound b (t-3) (by unfold b; decide) hj) main
end Strong23
