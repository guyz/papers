import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Perfect matchings obtained from products of cyclic groups.
   Each group of coordinates chooses a common unused interval. -/
namespace Cyclic

variable {D Q P h g : ℕ}

theorem missing (hh : h < D) (u : Fin h → ℕ) :
    ∃ c : Fin D, ∀ i, u i ≠ c.val := by
  have small : (Finset.univ.image u).card < (Finset.range D).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    simpa using hh
  obtain ⟨c, hc, no⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  exact ⟨⟨c, Finset.mem_range.mp hc⟩,
    fun i e => no (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)⟩

section
variable [NeZero D] [NeZero Q]

def rep (c : Fin D) (x : ZMod (D * Q)) : ℕ := (x - ↑(c.val * Q)).val

omit [NeZero D] [NeZero Q] in
theorem away (c : Fin D) (x : ZMod (D * Q)) (skip : x.val / Q ≠ c.val) :
    Q ≤ rep c x := by
  by_contra! h
  have hb : (c.val + 1) * Q ≤ D * Q :=
    Nat.mul_le_mul_right Q c.isLt
  rw [Nat.add_mul, one_mul] at hb
  have hc : (↑(c.val * Q) : ZMod (D * Q)).val = c.val * Q :=
    ZMod.val_natCast_of_lt (by omega)
  unfold rep at h
  have hw : x.val = (x - ↑(c.val * Q)).val + c.val * Q := by
    have hw := ZMod.val_add_of_lt (n := D * Q) (a := x - ↑(c.val * Q))
      (b := ↑(c.val * Q)) (by omega)
    rwa [sub_add_cancel, hc] at hw
  apply skip
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, one_mul]
    omega

theorem unwrap (c : Fin D) (x y : ZMod (D * Q)) (a b : Fin Q)
    (hx : x.val / Q ≠ c.val) (hy : y.val / Q ≠ c.val)
    (eq : x + ↑a.val = y + ↑b.val) :
    rep c y + b.val = rep c x + a.val := by
  have lx := away c x hx
  have ly := away c y hy
  unfold rep at *
  have ax := a.isLt
  have bx := b.isLt
  have ha : (↑a.val : ZMod (D * Q)).val = a.val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le ax (Nat.le_mul_of_pos_left _ (NeZero.pos D)))
  have hb : (↑b.val : ZMod (D * Q)).val = b.val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le bx (Nat.le_mul_of_pos_left _ (NeZero.pos D)))
  have rel : x - ↑(c.val * Q) - ↑b.val = y - ↑(c.val * Q) - ↑a.val := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [sub_add_eq_add_sub, eq, sub_add_eq_add_sub]
  have hval := congrArg ZMod.val rel
  rw [ZMod.val_sub (b := ↑b.val) (by omega), ZMod.val_sub (b := ↑a.val) (by omega), ha, hb] at hval
  omega

end

abbrev Ix (g h : ℕ) := Fin g × Fin h
abbrev Word (g h Q : ℕ) := Ix g h → Fin Q
abbrev Box (g h D Q : ℕ) := Ix g h → ZMod (D * Q)
abbrev Key (g h D Q P : ℕ) := Box g h D Q × ZMod P
abbrev Tag (g D : ℕ) := Fin g → Fin D

def sq (a b : Fin Q) := (a.val - b.val + (b.val - a.val)) ^ 2
def dist (a b : Word g h Q) : ℕ := ∑ i, sq (a i) (b i)

theorem sq_cast (a b : Fin Q) :
    (sq a b : ZMod P) = ((a.val : ZMod P) - (b.val : ZMod P)) ^ 2 := by
  unfold sq
  rcases le_total a.val b.val with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

theorem bounded (a b : Word g h Q) (hne : a ≠ b) :
    0 < dist a b ∧ dist a b < (g * h) * Q ^ 2 := by
  have witness : ∃ i, (a i).val ≠ (b i).val := by
    by_contra! heq
    exact hne (funext fun i => Fin.ext (heq i))
  obtain ⟨i,hi⟩ := witness
  constructor
  · exact Finset.sum_pos' (fun j _ => Nat.zero_le _)
      ⟨i, Finset.mem_univ _, by unfold sq; exact Nat.pow_pos (by omega)⟩
  · have s : (g * h) * Q^2 = ∑ _i : Ix g h, Q^2 := by simp [Ix]
    rw [s]
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨i⟩) ?_
    intro j _
    unfold sq
    exact Nat.pow_lt_pow_left (by have := (a j).isLt; have := (b j).isLt; omega)
      (by decide : 2 ≠ 0)

variable [NeZero D] [NeZero Q]

def step (a : Word g h Q) : Key g h D Q P :=
  (fun i => ↑(a i).val, ∑ i, ((a i).val : ZMod P) ^ 2)

noncomputable def tag (hh : h < D) (x : Box g h D Q) : Tag g D :=
  fun j => Classical.choose (missing hh (fun i => (x (j, i)).val / Q))

omit [NeZero D] [NeZero Q] in
theorem tag_spec (hh : h < D) (x : Box g h D Q) (i : Ix g h) :
    (x i).val / Q ≠ (tag hh x i.1).val :=
  Classical.choose_spec (missing hh (fun j => (x (i.1, j)).val / Q)) i.2

def dot (b : Word g h Q) (c : Tag g D) (x : Box g h D Q) : ZMod P :=
  ∑ i, 2 * ((b i).val : ZMod P) * ↑(rep (c i.1) (x i))

noncomputable def color (hh : h < D) (b : Word g h Q) (x : Key g h D Q P) :
    Tag g D × ZMod P := (tag hh x.1, x.2 - dot b (tag hh x.1) x.1)

theorem cell_distance (hh : h < D) (a b : Word g h Q) (x y : Key g h D Q P)
    (same : color hh b x = color hh b y) (cross : x + step a = y + step b) :
    (dist a b : ZMod P) = 0 := by
  have ht : tag hh x.1 = tag hh y.1 := congrArg Prod.fst same
  have hs : x.2 - dot b (tag hh x.1) x.1 = y.2 - dot b (tag hh y.1) y.1 :=
    congrArg Prod.snd same
  rw [← ht] at hs
  have hz : x.2 + ∑ i, ((a i).val : ZMod P)^2 =
      y.2 + ∑ i, ((b i).val : ZMod P)^2 := congrArg Prod.snd cross
  have hdist : (dist a b : ZMod P) =
      ((∑ i, ((a i).val : ZMod P)^2) - ∑ i, ((b i).val : ZMod P)^2)
        - (dot b (tag hh x.1) y.1 - dot b (tag hh x.1) x.1) := by
    unfold dot dist
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have eq : x.1 i + ↑(a i).val = y.1 i + ↑(b i).val :=
      congrArg (fun z => z.1 i) cross
    have hy := tag_spec hh y.1 i
    rw [← ht] at hy
    have wr := unwrap _ _ _ _ _ (tag_spec hh x.1 i) hy eq
    have wr' := congrArg (Nat.cast : ℕ → ZMod P) wr
    simp only [Nat.cast_add] at wr'
    rw [sq_cast, eq_sub_of_add_eq wr']
    ring
  rw [hdist, sub_eq_zero]
  trans y.2 - x.2
  · rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact hz
  · rw [sub_eq_sub_iff_add_eq_add, add_comm (dot _ _ _)]
    exact (sub_eq_sub_iff_add_eq_add.mp hs).symm

theorem induced (hh : h < D) (hp : (g * h) * Q^2 ≤ P)
    (a b : Word g h Q) (x y : Key g h D Q P)
    (same : color hh b x = color hh b y) (cross : x + step a = y + step b) :
    a = b ∧ x = y := by
  have e : a = b := by
    by_contra ne
    obtain ⟨lo,hi⟩ := bounded a b ne
    have div := (ZMod.natCast_eq_zero_iff _ _).mp (cell_distance hh a b x y same cross)
    exact (hi.trans_le hp).not_ge (Nat.le_of_dvd lo div)
  subst a
  exact ⟨rfl, add_right_cancel cross⟩

theorem correct (hh : h < D) (hp : (g * h) * Q^2 ≤ P)
    (a b : Word g h Q) (x : Key g h D Q P) :
    color hh b x = color hh b (x + step a - step b) ↔ a = b := by
  constructor
  · intro same
    exact (induced hh hp a b x _ same (sub_add_cancel _ _).symm).1
  · rintro rfl
    rw [add_sub_cancel_right]

omit [NeZero D] [NeZero Q] in
theorem perfect (a : Word g h Q) :
    ∃ f : Equiv.Perm (Key g h D Q P), ∀ x, f x = x + step a :=
  ⟨Equiv.addRight _, fun _ => rfl⟩

theorem private_key [NeZero P] (a : Word g h Q) (test : Key g h D Q P → ℕ) :
    ∑ x, test (x + step a) = ∑ x, test x :=
  Equiv.sum_comp (Equiv.addRight _) test

theorem sizes [NeZero P] :
    Fintype.card (Word g h Q) = Q^(g*h) ∧
    Fintype.card (Key g h D Q P) = (D*Q)^(g*h)*P ∧
    Fintype.card (Tag g D × ZMod P) = D^g*P := by
  simp [Word,Ix,Key,Tag,Box,ZMod.card]

theorem large [NeZero P] (hh : h < D) (hp : (g*h)*Q^2 ≤ P)
    (m : ℕ) (budget : (D^g*P)*m ≤ (D*Q)^(g*h)*P) (b : Word g h Q) :
    ∃ S : Finset (Key g h D Q P), m ≤ S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ a : Word g h Q, x + step a = y + step b → a = b ∧ x = y := by
  classical
  obtain ⟨_, nk, nc⟩ := sizes (g := g) (h := h) (D := D) (Q := Q) (P := P)
  rw [← nk, ← nc] at budget
  obtain ⟨c, many⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (color hh b) budget
  refine ⟨_, many, ?_⟩
  intro x hx y hy a eq
  exact induced hh hp a b x y
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq

end Cyclic

#print axioms Cyclic.missing
#print axioms Cyclic.away
#print axioms Cyclic.unwrap
#print axioms Cyclic.sq_cast
#print axioms Cyclic.bounded
#print axioms Cyclic.tag_spec
#print axioms Cyclic.cell_distance
#print axioms Cyclic.induced
#print axioms Cyclic.correct
#print axioms Cyclic.perfect
#print axioms Cyclic.private_key
#print axioms Cyclic.sizes
#print axioms Cyclic.large
