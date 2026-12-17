module
public import Strong23.Local
public import Strong23.Edge

/-! Combining the alternating sum, cancellation, local rank and global projection. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {K X Y Z A P S : Type} [Field K] [Fintype A]
theorem decomposed {T : A → Type} [∀ a, Fintype (T a)]
    {B : A → X → Y → Z → K} {d : A → K} {R : X → Y → Z → Prop}
    {low : A → Prop} (sh : Shift d B low R)
    (pr : ∀ a, ¬low a → d a ≠ 0 → Reads (T a) (B a)) :
    ∃ V : (Σ a, T a) → X → Y → Z → K, (∀ t, Slice (V t)) ∧
    (∀ x y z, R x y z → (∑ a, d a * B a x y z) = ∑ t, V t x y z) := by
  classical
  let c := fun a => if low a then 0 else d a
  have hn (a : A) (hc : c a ≠ 0) : Reads (T a) (B a) := by
    by_cases h : low a
    · exact False.elim (hc (ite_eq_left h))
    · exact pr a h (by simpa [c,h] using hc)
  choose V hs hv using fun a => expand (B a) (c a) (hn a)
  refine ⟨fun t => V t.1 t.2, fun t => hs t.1 t.2, fun x y z h => ?_⟩
  rw [sh.remove x y z h, Fintype.sum_sigma]
  exact Fintype.sum_congr _ _ fun a => hv a x y z

abbrev Labels (H J : Type) := H → J × J × J
abbrev Input (H Q : Type) := H → Pair (Symb Q)
abbrev Diagonal (H Q : Type) := H → Pair Q

variable {H Q J : Type} [Fintype H] [DecidableEq H] [Fintype Q] [DecidableEq Q]
  [Fintype J] [Zero J] [DecidableEq J] [Fintype P] [Fintype S] [DecidableEq S]

/-- The full rank inequality. The graph supplies the shifts and effective profiles. -/
theorem sizeBound {I : P → Type} [∀ p, Fintype (I p)]
    {R : P → Input H Q → Input H Q → Diagonal H Q → Prop}
    (s : Shares P S (Input H Q) (Input H Q) (Diagonal H Q) K I R)
    (m : Mask J K) (d : Labels H J → K) (h0 : d 0 = 1)
    (low : P → Labels H J → Prop)
    (sh : ∀ p, Shift d (tensor (block m)) (low p) (R p))
    (T : Labels H J → Type) [∀ a, Fintype (T a)]
    (pr : ∀ p a, ¬low p a → d a ≠ 0 →
      Reads (T a) (tensor (block m) a : Input H Q → Input H Q → Diagonal H Q → K)) :
    card Q ^ (4 * card H) * card S ≤ (∑ a, card (T a)) * ∑ p, card (I p) := by
  choose V hs hv using fun p => decomposed (sh p) (pr p)
  have w := packedBound (witness (block m) d) (copies (left m.w)) (copies (right m.w))
    (globalProjection m d h0)
    (fun p x => s.f p x - s.f₀ p x) (fun p y => s.g p y - s.g₀ p y) s.c
    s.identity V hs (fun p x y z h => hv p _ _ _ (s.support p x y z h))
  rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod] at w
  rw [pow_mul, show card Q ^ 4 = card Q * card Q * (card Q * card Q) by ring]
  exact w
end Strong23
