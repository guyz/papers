import Mathlib

/-! Deterministic identities used by the one-challenge attention protocol. -/
namespace Attention
open Finset

abbrev Cells (m : ℕ) := {ij : ℕ × ℕ // ij.2 ≤ ij.1 ∧ ij.1 < 2*m}
abbrev Layout (m : ℕ) := ((Fin m × Fin (2*m)) ⊕ Fin m)

def cell {m : ℕ} : Layout m → Cells m
  | .inr x => ⟨(x.val, 0), by simp; omega⟩
  | .inl (x,j) =>
    if h : j.val < x.val then ⟨(x.val, j.val + 1), by simp; omega⟩
    else ⟨(2*m-1-x.val, 2*m-1-j.val), by simp; omega⟩

def addr {m : ℕ} (c : Cells m) : Layout m :=
  if h : c.val.1 < m then
    if hz : c.val.2 = 0 then .inr ⟨c.val.1, by omega⟩
    else .inl (⟨c.val.1, by omega⟩, ⟨c.val.2-1, by omega⟩)
  else .inl (⟨2*m-1-c.val.1, by omega⟩, ⟨2*m-1-c.val.2, by omega⟩)

def packing (m : ℕ) : Layout m ≃ Cells m where
  toFun := cell
  invFun := addr
  left_inv := by
    rintro (⟨x,j⟩|x)
    · by_cases h : j.val < x.val
      · simp [cell, addr, h, x.isLt]
      · have ge : ¬2*m-1-x.val < m := by omega
        simp [cell, addr, h, ge, Fin.ext_iff]; omega
    · simp [addr, cell, x.isLt]
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    simp only at h
    apply Subtype.ext
    by_cases hi : i < m
    · by_cases hj : j = 0
      · simp [addr, hi, hj, cell]
      · have hlt : j - 1 < i := by omega
        simp [addr, hi, hj, cell, hlt]; omega
    · have hge : ¬(2*m-1-j < 2*m-1-i) := by omega
      simp [addr, hi, cell, hge]; omega

section algebra
variable {K I T L : Type} [Field K] [Fintype I] [Fintype T] [Fintype L] [DecidableEq T]

def hist (gap : I → T) (a : I → K) (t : T) : K :=
  ∑ i, if gap i = t then a i else 0

theorem lookup (gap : I → T) (a : I → K) (w : T → K) :
    ∑ t, hist gap a t * w t = ∑ i, a i * w (gap i) := by
  simp only [hist, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem key_fold (row : L → K) (key : I → L → K) (b : I → K)
    (mask : I → K) (center : K) :
    (∑ i, b i * mask i * (center - ∑ l, row l * key i l)) =
    (∑ i, b i * mask i) * center -
    ∑ l, row l * ∑ i, b i * mask i * key i l := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fraction_merge (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a*d+c*b)/(b*d) = a/b + c/d := by
  field_simp

def line (x y r : K) : K := x + r*(y-x)
def eqbit (z r : K) : K := line (1-z) z r
def quad (u v w r : K) : K := line u v r + w*r*(r-1)
def step (claim u w z r : K) : K :=
    eqbit z r * ((z-r)*u + r*claim + z*r*(r-1)*w)

theorem compressed (p u v w z r : K) :
    step (p * line u v z) (p*u) (p*w) z r =
    (p*z*eqbit z r) * quad u v w r := by
  unfold step quad line
  ring

-- A false prior claim cannot yield the correct continuation at both endpoints.
theorem distinct (c p u v w x y z : K) (hz : z ≠ 0)
    (h0 : step c x y z 0 = (p*z*eqbit z 0) * quad u v w 0)
    (h1 : step c x y z 1 = (p*z*eqbit z 1) * quad u v w 1) :
    c = p * line u v z := by
  have e : z*(c - p*line u v z) = 0 := by
    unfold step eqbit quad line at h0 h1
    unfold line
    linear_combination h0 + h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hz)

end algebra
section accuracy
variable {I : Type} [Fintype I]
theorem spread (v : I → ℝ) (lo hi a R : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (lower : ∀ i, lo ≤ v i) (upper : ∀ i, v i ≤ hi)
    (sl : ∑ i, (v i - lo) ≤ R) (sh : ∑ i, (hi - v i) ≤ R) :
    ∑ i, |v i - (a*lo + (1-a)*hi)| ≤ R := by
  calc
    _ ≤ ∑ i, (a*(v i - lo) + (1-a)*(hi - v i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hl := mul_nonneg ha (sub_nonneg.mpr (lower i))
      have hh := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (upper i))
      exact abs_le.mpr (by constructor <;> nlinarith)
    _ ≤ R := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left sl ha,
        mul_le_mul_of_nonneg_left sh (sub_nonneg.mpr hb)]

theorem ratio (u w v : I → ℝ) (x y R eps : ℝ)
    (truth : ∑ i, w i * v i = (∑ i, w i) * x)
    (rounded : ∑ i, u i * v i = (∑ i, u i) * y)
    (pos : 0 < ∑ i, u i) (tol : 0 ≤ eps)
    (close : ∀ i, |u i - w i| ≤ eps)
    (span : ∑ i, |v i - x| ≤ R) :
    |y-x| ≤ eps*R / (∑ i, u i) := by
  have e : (∑ i, u i) * (y-x) = ∑ i, (u i-w i)*(v i-x) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      truth, rounded]
    ring
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm, ← abs_of_pos pos, ← abs_mul, e]
  calc
    _ ≤ ∑ i, |(u i-w i)*(v i-x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, eps*|v i-x| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (close i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left span tol

end accuracy
#print axioms Attention.spread
#print axioms Attention.ratio

#print axioms Attention.packing
#print axioms Attention.lookup
#print axioms Attention.key_fold
#print axioms Attention.fraction_merge
#print axioms Attention.compressed
#print axioms Attention.distinct
section masks
variable {I J L K : Type} [Fintype I] [Fintype L] [Fintype J] [Field K]

/-- The weight of each live interval occurs once in the cumulative updates. -/
theorem events (l u : I → ℕ) (v : I → K) (ok : ∀ i, l i ≤ u i) (x : ℕ) :
    ((∑ i, if l i ≤ x then v i else 0) - ∑ i, if u i ≤ x then v i else 0) =
    ∑ i, if l i ≤ x ∧ x < u i then v i else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := ok i
  by_cases he : u i ≤ x
  · simp [he, h.trans he, not_lt.mpr he]
  · simp [he, lt_of_not_ge he]

/-- A single lookup proves the projection of all output coordinates. -/
theorem projection (a : I → K) (b : L → K) (v : J → L → K) (w : I → J → K) :
    (∑ i, a i * ∑ l, b l * ∑ j, w i j * v j l) =
    ∑ i, ∑ j, (a i * ∑ l, b l * v j l) * w i j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Evaluating the cleared rational identity at a discrepant gap isolates it. -/
theorem isolate [DecidableEq I] (g h : I → K) (inj : Function.Injective g)
    (t : I) (bad : h t ≠ 0) :
    ∑ i, h i * ∏ j ∈ Finset.univ.erase i, (g t - g j) ≠ 0 := by
  rw [Finset.sum_eq_single t]
  · apply mul_ne_zero bad
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (inj he.symm))
  · intro i _ hne
    rw [Finset.prod_eq_zero (show t ∈ (Finset.univ : Finset I).erase i from
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ t⟩)
      (show g t - g t = 0 from sub_self _), mul_zero]
  · simp

/-- An aggregate dot product against the common key authenticates the side column. -/
theorem side (a s m : I → K) (q : I → L → K) (k : L → K) :
    (∑ i, a i * (s i - m i)) + (∑ l, (∑ i, a i * q i l) * k l) =
    ∑ i, a i * (s i - (m i - ∑ l, q i l * k l)) := by
  simp only [Finset.sum_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_sub_eq_add_sub, add_comm (s i), add_sub_assoc, add_comm, mul_add, Finset.mul_sum]
  simp [mul_assoc]

end masks

#print axioms Attention.events
#print axioms Attention.projection
#print axioms Attention.isolate
#print axioms Attention.side
end Attention
