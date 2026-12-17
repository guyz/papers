module
public import Strong23.Projection

/-! An alphabet with a blank digit and two equality tests. -/
@[expose] public section
noncomputable section
namespace Strong23
variable {K Q J : Type} [Field K] [DecidableEq Q]
abbrev Symb (Q : Type) := Option Q × Option Q
abbrev Pair (Q : Type) := Q × Q

def col (j : Pair Q) : Symb Q := (some j.1, some j.2)
def digit (w : K) (x y : Option Q) : K :=
  if x = y ∧ x ≠ none then w else 1
def difference (w : K) (i : Q) (x : Option Q) : K :=
  ((if some i = x then 1 else 0) - (if none = x then 1 else 0)) * (w - 1)⁻¹
def edge (a : Pair K) (x y : Symb Q) : K := digit a.1 x.1 y.1 * digit a.2 x.2 y.2
def row (w : K) (i : Pair Q) (x : Symb Q) : K :=
  difference w i.1 x.1 * difference w i.2 x.2

variable [Fintype Q]
theorem single (w u : K) (i j : Q) :
    (∑ x, difference w i x * digit u x (some j)) =
    if i = j then (u - 1) * (w - 1)⁻¹ else 0 := by
  simp only [difference, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq]
  by_cases h : i = j <;> simp [digit, h]
  ring

theorem double (w : K) (u : Pair K) (i j : Pair Q) :
    (∑ x, row w i x * edge u x (col j)) =
    (if i.1 = j.1 then (u.1 - 1) * (w - 1)⁻¹ else 0) *
    (if i.2 = j.2 then (u.2 - 1) * (w - 1)⁻¹ else 0) := by
  rw [← single, ← single, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_
  simp only [row, edge, col]
  ring

/-- For the two primes every nonzero edge index makes at least one digit constant. -/
structure Mask (J K : Type) [Zero J] [Field K] where
  w : K
  nontrivial : w ≠ 1
  value : J → Pair K
  base : value 0 = (w,w)
  drops : ∀ a, a ≠ 0 → (value a).1 = 1 ∨ (value a).2 = 1

variable [Zero J] [DecidableEq J]
theorem testEdge (m : Mask J K) (a : J) (i j : Pair Q) :
    (∑ x, row m.w i x * edge (m.value a) x (col j)) =
      if a = 0 then if i = j then 1 else 0 else 0 := by
  rw [double]
  by_cases h : a = 0
  · rw [h, m.base]
    by_cases h1 : i.1 = j.1 <;> simp [mul_inv_cancel₀ (sub_ne_zero.mpr m.nontrivial), Prod.ext_iff, h1]
  · rcases m.drops _ h with h' | h' <;> simp [h,h']

def block (m : Mask J K) (a : J × J × J) (x y : Pair (Symb Q)) (z : Pair Q) : K :=
  edge (m.value a.1) x.1 y.1 * edge (m.value a.2.1) x.2 (col z) *
    edge (m.value a.2.2) y.2 (col z)
def left (w : K) (i : Pair (Pair Q)) (x : Pair (Symb Q)) : K :=
  row w i.1 x.1 * row w i.2 x.2
def right (w : K) (j : Pair (Pair Q)) (y : Pair (Symb Q)) : K :=
  if col j.1 = y.1 then row w j.2 y.2 else 0

omit [DecidableEq J] in
theorem separate (m : Mask J K) (a : J × J × J) (i j : Pair (Pair Q)) :
    test (left m.w i) (right m.w j) (block m a) =
    (∑ x, row m.w i.1 x * edge (m.value a.1) x (col j.1)) *
    (∑ z : Pair Q, (∑ x, row m.w i.2 x * edge (m.value a.2.1) x (col z)) *
      ∑ y, row m.w j.2 y * edge (m.value a.2.2) y (col z)) := by
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul_sum]
  simp only [test, Fintype.sum_prod_type (α₁ := Symb Q) (α₂ := Symb Q),
    right, left, block, mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Fintype.sum_ite_eq, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  symm
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun v => by ring

theorem testBlock (m : Mask J K) (a : J × J × J) (i j : Pair (Pair Q)) :
    test (left m.w i) (right m.w j) (block m a) =
    if a = 0 then if i = j then 1 else 0 else 0 := by
  rw [separate]
  simp only [testEdge]
  by_cases h : a.1 = 0
  · by_cases h' : a.2.1 = 0
    · by_cases h'' : a.2.2 = 0
      · have ha : a = 0 := Prod.ext h (Prod.ext h' h'')
        simp only [h,h',h'', ↓reduceIte, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
        by_cases hij : i.1 = j.1 <;> simp [ha,hij, Prod.ext_iff, eq_comm]
      · simp [h,h',h'',Prod.ext_iff]
    · simp [h,h',Prod.ext_iff]
  · simp [h,Prod.ext_iff]

variable {H : Type} [Fintype H] [DecidableEq H] [Fintype J]
theorem globalProjection (m : Mask J K) (d : (H → J × J × J) → K) (h0 : d 0 = 1)
    (i j : H → Pair (Pair Q)) :
    test (copies (left m.w) i) (copies (right m.w) j) (witness (block m) d) =
      if i = j then 1 else 0 :=
  testWitness _ _ _ (testBlock m) _ h0 _ _

end Strong23
