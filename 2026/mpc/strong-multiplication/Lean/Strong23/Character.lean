module
public import Strong23.Gap

/-! The literal equality tests and the character used in a violated equation. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {J K Q H : Type} [Field J] [Field K] [DecidableEq Q]

structure Phase (J K : Type) [Field J] [Field K] where
  χ : J → K
  identity : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  faithful : ∀ a, a ≠ 0 → χ a ≠ 1
  signs : ∀ a : J, a ≠ 0 → a = 1 ∨ a = -1

def Phase.mask (c : Phase J K) : Mask J K where
  w := c.χ 1
  nontrivial := c.faithful 1 one_ne_zero
  value a := (c.χ (1-a), c.χ (1+a))
  base := by simp
  drops a h := by
    rcases c.signs _ h with e | e
    · exact Or.inl (by simp [e, c.identity])
    · exact Or.inr (by simp [e, c.identity])

def matchVal (J : Type) [Field J] (x y : Option Q) : J :=
  if x = y ∧ x ≠ none then 1 else 0
def label (J : Type) [Field J] (x y : Symb Q) : J :=
  matchVal J x.1 y.1 - matchVal J x.2 y.2
def atIndex (a : J × J × J) (x y : Pair (Symb Q)) (z : Pair Q) : J :=
  a.1 * label J x.1 y.1 + a.2.1 * label J x.2 (col z) + a.2.2 * label J y.2 (col z)

theorem Phase.digitEq (c : Phase J K) (j : J) (x y : Option Q) :
    digit (c.χ j) x y = c.χ (j * matchVal J x y) := by
  unfold digit matchVal
  split <;> simp [c.identity]

theorem Phase.edgeChange (c : Phase J K) (j v : J) (x y : Symb Q) :
    edge (c.mask.value (j+v)) x y =
      c.χ (-(v * label J x y)) * edge (c.mask.value j) x y := by
  simp only [edge, mask, c.digitEq, ← c.add, label]
  congr 1
  ring

theorem Phase.blockChange (c : Phase J K) (j v : J × J × J)
    (x y : Pair (Symb Q)) (z : Pair Q) :
    block c.mask (j+v) x y z =
      c.χ (-atIndex v x y z) * block c.mask j x y z := by
  simp only [block, Prod.fst_add, Prod.snd_add, c.edgeChange, atIndex, neg_add, c.add]
  ring

variable [Fintype H]
def equation (v : Labels H J) (x y : Input H Q) (z : Diagonal H Q) : J :=
  ∑ k, atIndex (v k) (x k) (y k) (z k)

theorem Phase.product (c : Phase J K) (f : H → J) :
    ∏ k, c.χ (f k) = c.χ (∑ k, f k) := by
  classical
  generalize (Finset.univ : Finset H) = s
  induction s using Finset.induction_on with
  | empty => simp [c.identity]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, c.add, ih]

theorem Phase.change (c : Phase J K) (a v : Labels H J)
    (x y : Input H Q) (z : Diagonal H Q) :
    tensor (block c.mask) (a+v) x y z =
      c.χ (-equation v x y z) * tensor (block c.mask) a x y z := by
  simp only [tensor, Pi.add_apply, c.blockChange, Finset.prod_mul_distrib, c.product,
    Finset.sum_neg_distrib, equation]

variable [DecidableEq J]
def interior (t : ℕ) (v a : Labels H J) : Prop :=
  ∀ j : J, weight (a + j • v) < t

theorem moved (t : ℕ) (v a : Labels H J) :
    interior t v (a + v) ↔ interior t v a := by
  constructor
  · intro h j
    have m := h (j-1)
    rwa [sub_smul, one_smul, show a + v + (j • v - v) = a + j • v by
      rw [add_assoc, add_sub_cancel]] at m
  · intro h j
    simpa [add_smul, add_assoc] using h (1+j)

theorem inside {t : ℕ} {v a : Labels H J} (h : interior t v a) : weight a < t := by
  simpa using h 0

theorem activeShift (f g : H → J) (j : J) :
    active (fun k => f k + j * g k) ≤ active f + active g := by
  unfold active
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : g i = 0
  · simp [bit, h]
  · simp only [bit, h, ↓reduceIte]
    split <;> omega

theorem cutCover {t : ℕ} {v a : Labels H J} (hv : weight v ≤ 3)
    (h : ¬interior t v a) : t - 3 ≤ weight a := by
  by_contra hn
  apply h
  intro j
  have h₁ := activeShift (fun k => (a k).1) (fun k => (v k).1) j
  have h₂ := activeShift (fun k => (a k).2.1) (fun k => (v k).2.1) j
  have h₃ := activeShift (fun k => (a k).2.2) (fun k => (v k).2.2) j
  simp only [weight, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv hn ⊢
  omega

def Phase.violation (c : Phase J K) (t : ℕ) (v : Labels H J) (b : J)
    (d : Labels H J → K)
    (cov : ∀ a, weight a < t → weight (a+v) < t → d (a+v) = c.χ b * d a)
    (R : Input H Q → Input H Q → Diagonal H Q → Prop)
    (bad : ∀ x y z, R x y z → equation v x y z ≠ b) :
    Shift d (tensor (block c.mask)) (interior t v) R where
  perm := Equiv.addRight v
  closed a := moved t v a
  scale := c.χ b
  coeff a h := cov a (inside h) (inside ((moved _ _ _).mpr h))
  phase x y z h := by
    refine ⟨c.χ (-equation v x y z), ?_, fun a _ => c.change a v x y z⟩
    rw [← c.add, ← sub_eq_add_neg]
    exact c.faithful _ (sub_ne_zero.mpr (Ne.symm (bad x y z h)))

end Strong23
