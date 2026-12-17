module
public import Strong23.Bound

/-! Profiles for the two possible orientations of each edge product. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {J Q K H : Type} [Zero J] [DecidableEq J] [Field K] [Fintype Q] [DecidableEq Q]
def bit (a : J) : ℕ := if a = 0 then 0 else 1
def digits (a : J) : ℕ := 2 - bit a

theorem compress (m : Mask J K) (a : J) (n : ℕ) (hn : n = card Q + 1) :
    ∃ c : Symb Q → Fin (n ^ digits a), ∃ r : Fin (n ^ digits a) → Symb Q,
      ∀ x y, edge (m.value a) x y = edge (m.value a) (r (c x)) y ∧
        edge (m.value a) y x = edge (m.value a) y (r (c x)) := by
  by_cases h : a = 0
  · have hc : card (Symb Q) = n ^ digits a := by
      simp [Symb, digits, bit, h, hn, pow_two]
    let e := equivFinOfCardEq hc
    exact ⟨e, e.symm, by simp⟩
  have hc : card (Option Q) = n ^ digits a := by simp [digits, bit, h, hn]
  let e := equivFinOfCardEq hc
  have one (x y : Option Q) : digit (1 : K) x y = 1 := by simp [digit]
  rcases m.drops a h with hv | hv
  · exact ⟨fun x => e x.2, fun i => (none, e.symm i), by simp [edge, hv, one]⟩
  · exact ⟨fun x => e x.1, fun i => (e.symm i, none), by simp [edge, hv, one]⟩

variable [Fintype H]
def active (f : H → J) : ℕ := ∑ k, bit (f k)
def weight (a : Labels H J) := active (fun k => (a k).1) +
  active (fun k => (a k).2.1) + active (fun k => (a k).2.2)
def loss (a : Labels H J) := active (fun k => (a k).1) +
  max (active (fun k => (a k).2.1)) (active (fun k => (a k).2.2))
def budget (n cut : ℕ) (a : Labels H J) : ℕ :=
  if weight a < cut then 0 else n ^ (4 * card H - loss a)

theorem activeLe (f : H → J) : active f ≤ card H := by
  have h : (∑ k, bit (f k)) ≤ ∑ _ : H, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => by unfold bit; split <;> omega
  simpa [active] using h
theorem lossBounds (a : Labels H J) :
    weight a ≤ 2 * loss a ∧ loss a ≤ 4 * card H := by
  have h := activeLe (fun k => (a k).1)
  have i := activeLe (fun k => (a k).2.1)
  have j := activeLe (fun k => (a k).2.2)
  unfold weight loss
  omega

theorem digitSum (f : H → J) : (∑ k, digits (f k)) + active f = 2 * card H := by
  unfold active
  rw [← Finset.sum_add_distrib]
  have e (i : J) : digits i + bit i = 2 := by unfold digits bit; split <;> rfl
  simp [e, mul_comm]

variable [DecidableEq H]
abbrev Codes (n : ℕ) (f g : H → J) :=
  (k : H) → Fin (n ^ digits (f k)) × Fin (n ^ digits (g k))

theorem cardCodes (n : ℕ) (f g : H → J) :
    card (Codes n f g) = n ^ (4 * card H - (active f + active g)) := by
  have hf := digitSum f
  have hg := digitSum g
  simp only [Codes, Fintype.card_pi, card_prod, card_fin, Finset.sum_add_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  omega

theorem profile (m : Mask J K) (n cut : ℕ) (hn : n = card Q + 1)
    (a : Labels H J) (hc : cut ≤ weight a) :
    Reads (Fin (budget n cut a))
      (tensor (block m) a : Input H Q → Input H Q → Diagonal H Q → K) := by
  choose c r cr using fun i => compress (Q := Q) m i n hn
  let f := fun k => (a k).1
  let g := fun k => (a k).2.1
  let l := fun k => (a k).2.2
  by_cases h : active l ≤ active g
  · have hcard : card (Codes n f g) = budget n cut a := by
      rw [cardCodes, budget, ite_eq_right (Nat.not_lt.mpr hc)]
      unfold loss
      rw [max_eq_left h]
    let e := equivFinOfCardEq hcard
    let pack := fun (x : Input H Q) (k : H) => (c (f k) (x k).1, c (g k) (x k).2)
    let read := fun (v : Codes n f g) (k : H) => (r (f k) (v k).1, r (g k) (v k).2)
    refine Or.inl ⟨fun x => e (pack x), fun i => tensor (block m) a (read (e.symm i)),
      fun x y z => ?_⟩
    simp only [Equiv.symm_apply_apply, tensor]
    apply Fintype.prod_congr
    intro k
    exact congrArg (fun v => v * edge (m.value (l k)) (y k).2 (col (z k))) (congrArg₂ (· * ·)
      (cr (f k) (x k).1 (y k).1).1 (cr (g k) (x k).2 (col (z k))).1)
  · have hcard : card (Codes n f l) = budget n cut a := by
      rw [cardCodes, budget, ite_eq_right (Nat.not_lt.mpr hc)]
      unfold loss
      rw [max_eq_right (le_of_not_ge h)]
    let e := equivFinOfCardEq hcard
    let pack := fun (y : Input H Q) (k : H) => (c (f k) (y k).1, c (l k) (y k).2)
    let read := fun (v : Codes n f l) (k : H) => (r (f k) (v k).1, r (l k) (v k).2)
    refine Or.inr ⟨fun y => e (pack y), fun i x => tensor (block m) a x (read (e.symm i)),
      fun x y z => ?_⟩
    simp only [Equiv.symm_apply_apply, tensor]
    apply Fintype.prod_congr
    intro k
    exact congrArg₂ (· * ·) (congrArg (fun v => v * edge (m.value (g k)) (x k).2 (col (z k)))
      (cr (f k) (y k).1 (x k).1).2) (cr (l k) (y k).2 (col (z k))).1
end Strong23
