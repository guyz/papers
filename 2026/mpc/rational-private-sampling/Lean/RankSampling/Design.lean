import RankSampling.Tree
import RankSampling.Basic

/-! The two-sign sampling instance. Zero-weight cells may be kept as names. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype L]

/-- Each cell and each auxiliary label comes in two signs. -/
abbrev Label (I J L : Type) := Bool × ((I × J) ⊕ L)

def cell (s : Bool) (i : I) (j : J) : Label I J L := (s, .inl (i,j))
def aux (s : Bool) (l : L) : Label I J L := (s, .inr l)

def bit (s : Bool) : K := if s then 1 else -1

def mark (s : Bool) (z : Label I J L) : K :=
  if z.1 = s then Sum.elim (fun _ => 1) (fun _ => -1) z.2 else 0

def row (i : I) (z : Label I J L) : K :=
  Sum.elim (fun p : I × J => if p.1 = i then 1 else 0) (fun _ => 0) z.2

def col (e : J ↪ L) (l : L) (z : Label I J L) : K :=
  bit z.1 * Sum.elim (fun p : I × J => if e p.2 = l then 1 else 0)
    (fun a => ((Fintype.card L : K) + 1) * (if a = l then 1 else 0) - 1) z.2

def left : I ⊕ Bool → Label I J L → K := Sum.elim row mark

def right (e : J ↪ L) : Option L → Label I J L → K
  | none => fun z => bit z.1
  | some l => col e l

abbrev Feasible (e : J ↪ L) (n : ℕ) (μ : Law K (Label I J L)) : Prop :=
  Tree left (right e) n μ

/-- The block matrix read from the cell labels of one sign. -/
def block (μ : Law K (Label I J L)) (s : Bool) (i : I) (j : J) : K :=
  4 * μ (fun z => if z = cell s i j then 1 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype L] in
theorem block_mix (p : K) (μ ν : Law K (Label I J L)) (s : Bool) (i : I) (j : J) :
    block (mix p μ ν) s i j = p * block μ s i j + (1-p) * block ν s i j := by
  unfold block mix
  ring

variable [Fintype I] [Fintype J]

def extend (e : J ↪ L) (q : J → K) (l : L) : K :=
  ∑ j, q j * (if e j = l then 1 else 0)

def wide (e : J ↪ L) (q : J → K) (l : L) : K :=
  (extend e q l + 1) / ((Fintype.card L : K) + 1)

def marginal (P : I → J → K) (j : J) : K := ∑ i, P i j

def cells (P : I → J → K) (s : Bool) : Law K (Label I J L) :=
  fun f => ∑ i, ∑ j, P i j * f (cell s i j)

def dummies (e : J ↪ L) (q : J → K) (s : Bool) : Law K (Label I J L) :=
  average (wide e q) fun l => point (aux s l)

def signed (e : J ↪ L) (P : I → J → K) (s : Bool) : Law K (Label I J L) :=
  mix (1/2) (cells P s) (dummies e (marginal P) s)

def target (e : J ↪ L) (P : I → J → K) : Law K (Label I J L) :=
  mix (1/2) (signed e P true) (signed e P false)

omit [DecidableEq J] in
theorem wide_probability (e : J ↪ L) {q : J → K} (hq : Probability q) :
    Probability (wide e q) := by
  constructor
  · intro l
    refine div_nonneg (add_nonneg (sum_nonneg fun j _ => mul_nonneg (hq.1 j) ?_) zero_le_one)
      (by positivity)
    split <;> simp
  · have hsum : ∑ l, extend e q l = 1 := by
      unfold extend
      rw [sum_comm]
      simpa using hq.2
    unfold wide
    rw [← sum_div, sum_add_distrib, hsum]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact (div_eq_iff (by positivity : (Fintype.card L : K)+1 ≠ 0)).mpr (by ring)

omit [DecidableEq I] [DecidableEq J] in
theorem marginal_probability {P : I → J → K} (hn : ∀ i j, 0 ≤ P i j)
    (h1 : ∑ i, ∑ j, P i j = 1) : Probability (marginal P) := by
  refine ⟨fun j => sum_nonneg fun i _ => hn i j, ?_⟩
  unfold marginal
  rwa [sum_comm]

theorem block_target (e : J ↪ L) (P : I → J → K) (s : Bool) :
    block (target e P) s = P := by
  funext i j
  cases s <;>
    simp [block, target, signed, mix, cells, dummies, average, point, aux, cell,
      ite_and] <;> ring

end RankSampling
