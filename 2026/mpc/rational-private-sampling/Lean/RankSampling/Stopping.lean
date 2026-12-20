import RankSampling.Design

/-! The first prefix determining a sign forces both a rank-one law and a large subtree. -/
noncomputable section
open Finset
namespace RankSampling

variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq I] [DecidableEq L] [Fintype L]
    {e : J ↪ L} {n : ℕ} {μ : Law K (Label I J L)}

def Balanced (μ : Law K (Label I J L)) : Prop := ∀ s, μ (mark s) = 0

def Fixed (e : J ↪ L) (μ : Law K (Label I J L)) (s : Bool) : Prop :=
  μ (right e none) = bit s

/-- At a mixed node the two tag means must vanish. -/
theorem balanced_of_mixed (h : Feasible e n μ) (hm : ∀ s, ¬ Fixed e μ s) : Balanced μ := by
  intro s
  have ht : (fun z => left (.inr s) z * right e none z) =
      (fun z : Label I J L => (bit s : K) * mark s z + 0) := by
    funext z
    by_cases hs : z.1 = s
    · simp [left, right, mark, hs, mul_comm]
    · simp [left, right, mark, hs]
  have hx := h.prod (.inr s) none
  rw [ht, h.affine, add_zero] at hx
  change bit s * μ (mark s) = μ (mark s) * μ (right e none) at hx
  have h0 : (μ (right e none) - bit s) * μ (mark s) = 0 := by
    rw [sub_mul, mul_comm (μ (right e none)), ← hx, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hm s))

/-- With a fixed sign, one may identify observables on labels of that sign alone. -/
theorem agree (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    {f g : Label I J L → K} (hfg : ∀ z, z.1 = s → f z = g z) : μ f = μ g := by
  let bad : Label I J L → K := fun z => -(bit s) * right e none z + 1
  have hn (z : Label I J L) : 0 ≤ bad z := by
    cases s <;> cases hz : z.1 <;> norm_num [bad, right, bit, hz]
  have hz : μ bad = 0 := by
    unfold bad
    rw [h.affine, show μ (right e none) = bit s from hs]
    cases s <;> norm_num [bit]
  refine h.ignore hn hz (fun z ha => hfg z ?_)
  cases s <;> cases hz : z.1 <;> norm_num [bad, right, bit, hz] at ha <;> rfl

def slot (z : Label I J L) : Option L := Sum.elim (fun _ => none) some z.2

def atSlot (l : Option L) (z : Label I J L) : K := if slot z = l then 1 else 0

def atCol (e : J ↪ L) (l : L) (z : Label I J L) : K :=
  Sum.elim (fun p : I × J => if e p.2 = l then 1 else 0) (fun _ => 0) z.2

omit [DecidableEq I] [Fintype L] in
theorem atCol_nonneg (e : J ↪ L) (l : L) (z : Label I J L) :
    (0 : K) ≤ atCol e l z := by
  rcases z with ⟨b, ⟨i,j⟩|l'⟩
  · simp [atCol]; split <;> simp
  · simp [atCol]

/-- At a sign stop exactly half the mass goes to the cells. -/
theorem cell_half (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s) (hb : Balanced μ) :
    μ (atSlot none) = 1/2 := by
  have h0 : μ (mark s) = μ (fun z => 2 * atSlot none z + (-1)) := by
    apply agree h hs
    rintro ⟨b, ⟨i,j⟩|l⟩ he <;> change b = s at he <;> subst b <;>
      norm_num [mark, atSlot, slot]
  rw [hb s, h.affine] at h0
  linarith

/-- The column mean, after removing the sign, is twice the mass of
cells with this column. In particular it is always nonnegative. -/
theorem column_mean (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    (hb : Balanced μ) (l : L) :
    bit s * μ (right e (some l)) = 2 * μ (atCol e l) := by
  have ht : μ (fun z => left (.inr s) z * right e (some l) z) =
      μ (fun z => (2 * bit s) * atCol e l z + (-1) * right e (some l) z) := by
    apply agree h hs
    rintro ⟨b, ⟨i,j⟩|a⟩ he <;> change b = s at he <;> subst b <;>
      simp [left, mark, right, col, atCol]
    split <;> ring
  rw [h.prod, h.lin, show left (.inr s) = (mark s : Label I J L → K) from rfl,
    hb s, zero_mul] at ht
  cases s <;> simp [bit] at ht ⊢ <;> linarith

theorem each_slot (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    (hb : Balanced μ) (l : Option L) : 0 < μ (atSlot l) := by
  cases l with
  | none => rw [cell_half h hs hb]; norm_num
  | some l =>
    have ht : μ (fun z => bit s * right e (some l) z + (0 : K)) =
        μ (fun z => 1 * atCol e l z +
          1 * (((Fintype.card L : K) + 1) * atSlot (some l) z +
            1 * (1 * atSlot none z + (-1)))) := by
      apply agree h hs
      rintro ⟨b, ⟨i,j⟩|a⟩ he <;> change b = s at he <;> subst b <;>
        cases s <;> simp [right, col, atSlot, slot, atCol, bit] <;> ring
    rw [h.affine, h.lin, h.lin ((Fintype.card L : K) + 1), h.affine,
      cell_half h hs hb, column_mean h hs hb] at ht
    have hn := h.nonneg (atCol_nonneg e l)
    by_contra! hc
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show (0 : K) ≤ Fintype.card L + 1 by positivity) hc
    linarith

/-- A sign stop has a cell and all L auxiliary labels below it.
At least d+1 further bits are needed for L = 2^d. -/
theorem remaining (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    (hb : Balanced μ) : Fintype.card L + 1 ≤ 2^n := by
  classical
  obtain ⟨t, ht, ht'⟩ := h.support
  have he : t.image slot = univ := by
    apply eq_univ_of_forall
    intro l
    by_contra hn
    have hz : μ (atSlot l) = μ (fun _ => 0) := by
      apply ht'
      intro z hz
      exact ite_eq_right (fun hl => hn (mem_image.mpr ⟨z,hz,hl⟩))
    rw [h.const] at hz
    exact (each_slot h hs hb l).ne hz.symm
  rw [← Fintype.card_option, ← card_univ, ← he]
  exact card_image_le.trans ht

variable [DecidableEq J]

theorem block_eq_zero (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    {b : Bool} (hbs : b ≠ s) : block μ b = 0 := by
  funext i j
  have he : μ (fun z => if z = cell b i j then 1 else 0) = μ (fun _ => 0) := by
    apply agree h hs
    intro z hz
    exact ite_eq_right (by rintro rfl; exact hbs hz)
  rw [block, he, h.const, mul_zero]
  rfl

theorem block_rank_one (h : Feasible e n μ) {s : Bool} (hs : Fixed e μ s)
    (hb : Balanced μ) : LowRank (block μ s) 1 := by
  refine ⟨fun _ i => 4 * μ (row i), fun _ j => bit s * μ (right e (some (e j))), ?_, ?_, ?_⟩
  · intro _ i
    refine mul_nonneg (by norm_num) (h.nonneg ?_)
    rintro ⟨b, ⟨i',j'⟩|l⟩ <;> simp [row]
    split <;> simp
  · intro _ j
    dsimp only
    rw [column_mean h hs hb]
    exact mul_nonneg (by norm_num) (h.nonneg (atCol_nonneg e _))
  · intro i j
    have he : μ (fun z => if z = cell s i j then 1 else 0) =
        μ (fun z => bit s * (left (.inl i) z * right e (some (e j)) z) + 0) := by
      apply agree h hs
      rintro ⟨b, ⟨i',j'⟩|l⟩ he <;> change b = s at he <;> subst b
      · cases s <;> simp [cell, left, row, right, col, bit, ite_and, EmbeddingLike.apply_eq_iff_eq] <;> split_ifs <;> norm_num
      · simp [cell, left, row]
    rw [block, he, h.affine, h.prod]
    simp [left]
    ring

end RankSampling
