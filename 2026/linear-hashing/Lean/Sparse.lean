import Moment
import Mathlib.Analysis.MeanInequalitiesPow

/-! Moment bound for a small, weighted set hashed by an invariant
    random subspace of index N. The source is fixed before the kernel. -/
namespace Bucket
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype F] [Fintype (Submodule F V)]
    {w : Submodule F V → ℝ} {N u : ℝ} {f : V → ℝ}

/-- A new independent point costs a factor of 1/N in probability, and
    can enlarge the current subspace by a factor of at most q. -/
theorem sparse_restricted (hw : Indexed w N) (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (hu : 0 ≤ u) (a : V) (r : ℕ) (S : Submodule F V)
    (budget : ∀ j < r, (Fintype.card F : ℝ)^j * (∑ x, f x) ≤ N*u) :
    restricted w 1 f a S r ≤ contained w S * ((Nat.card S : ℝ)*(1+u))^r := by
  induction r generalizing S with
  | zero => simp [restricted,contained]
  | succ r ih =>
    let z := (Nat.card S : ℝ)*(1+u)
    let q := (Fintype.card F : ℝ)
    have hn : 0 < N := lt_of_lt_of_le zero_lt_one hw.pos
    have hz : 0 ≤ z := by unfold z; positivity
    have hq : 0 ≤ q := by unfold q; positivity
    have hS : 1 ≤ (Nat.card S : ℝ) := by exact_mod_cast Nat.card_pos (α := S)
    have hC := contained_nonneg hw S
    have step (x : V) :
        restricted w 1 f a (extend S (x-a)) r ≤
        ((if x-a ∈ S then 1 else 0) + q^r / N) * (contained w S * z^r) := by
      apply (ih _ (fun j h => budget j (by omega))).trans
      split
      next hx =>
        have he : extend S (x-a) = S :=
          sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
        rw [he]
        exact le_mul_of_one_le_left (by change 0 ≤ contained w S * z^r; positivity)
          (le_add_of_nonneg_right (by positivity))
      next hx =>
        have cc : contained w (extend S (x-a)) ≤ contained w S / N :=
          (le_div_iff₀' hn).mpr (stepBound hw S hx)
        have sc : (Nat.card (extend S (x-a)) : ℝ) ≤ (Nat.card S : ℝ) * q := by
          unfold q
          exact_mod_cast extend_card S (x-a)
        have hc := contained_nonneg hw (extend S (x-a))
        calc
          _ ≤ (contained w S / N) * (((Nat.card S : ℝ) * q)*(1+u))^r := by gcongr
          _ = _ := by simp only [z, mul_pow]; ring
    have one : load 1 f a S + q^r / N * (∑ x, f x) ≤ z := by
      have e := (div_le_iff₀ hn).mpr (show q^r * (∑ x, f x) ≤ u*N by
        rw [mul_comm u]; exact budget r (Nat.lt_succ_self _))
      rw [div_mul_eq_mul_div]
      unfold z
      rw [mul_add,mul_one]
      exact add_le_add (by simpa using load_bound (by norm_num : (0:ℝ) ≤ 1) hf' a S)
        (e.trans (le_mul_of_one_le_left hu hS))
    rw [expansion]
    simp only [one_mul]
    calc
      _ ≤ ∑ x, f x * (((if x-a ∈ S then 1 else 0) + q^r / N) *
          (contained w S * z^r)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step x) (hf x)
      _ = (load 1 f a S + q^r / N * (∑ x, f x)) * (contained w S * z^r) := by
        simp only [load, ← mul_assoc, ← sum_mul, mul_add, sum_add_distrib]
        rw [mul_comm (q^r / N)]
      _ ≤ z * (contained w S * z^r) := mul_le_mul_of_nonneg_right one (by positivity)
      _ = _ := by rw [pow_succ]; unfold z; ring

def mark (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

/-- Expected power of the number of points of A hashing to the
    bucket of a fixed anchor. The anchor may lie outside A. -/
theorem sparse_anchor (hw : Indexed w N) (A : Finset V) (hu : 0 ≤ u)
    (a : V) (r : ℕ)
    (budget : ∀ j < r, (Fintype.card F : ℝ)^j * A.card ≤ N*u) :
    (∑ C, w C * (load 1 (mark A) a C)^r) ≤ (1+u)^r := by
  have hsum : ∑ x, mark A x = (A.card : ℝ) := by
    simp [mark]
  have h := sparse_restricted (f := mark A) hw
    (fun x => by unfold mark; split <;> norm_num)
    (fun x => by unfold mark; split <;> norm_num)
    hu a r ⊥ (by rw [hsum]; exact budget)
  simpa [restricted,contained,hw.mass] using h

theorem finite_power {I : Type} (B : Finset I) (v : I → ℝ)
    (hv : ∀ x, 0 ≤ v x) (r : ℕ) :
    (∑ x ∈ B, v x)^(r+1) ≤ (B.card : ℝ)^r * (∑ x ∈ B, (v x)^(r+1)) := by
  rcases B.eq_empty_or_nonempty with h|h
  · simp [h]
  have hB : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr h
  have hA := Real.pow_arith_mean_le_arith_mean_pow B
    (fun _ => (B.card : ℝ)⁻¹) v (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hB.ne'])
    (fun x _ => hv x) (r+1)
  rw [← mul_sum, ← mul_sum, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity : 0 < (B.card : ℝ)^(r+1))] at hA
  rw [pow_succ (B.card : ℝ), mul_assoc, mul_inv_cancel_left₀ hB.ne'] at hA
  exact hA

/- Jensen's inequality inside each bucket, followed by summation over
    the output, leaves a weighted sum of the anchored moments. -/
omit [Fintype F] [Fintype (Submodule F V)] in
theorem powers_by_anchor {Y : Type} [Fintype Y] [DecidableEq Y]
    (C : Submodule F V) (h : V → Y) (rel : ∀ x a, h x = h a ↔ x-a ∈ C)
    (A : Finset V) (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) (r : ℕ) :
    (∑ y, (∑ x ∈ A with h x = y, v x)^(r+1)) ≤
    ∑ x ∈ A, (v x)^(r+1) * (load 1 (mark A) x C)^r := by
  conv_rhs => rw [← A.sum_fiberwise h]
  apply sum_le_sum
  intro y _
  apply (finite_power _ v hv r).trans
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have hya := (mem_filter.mp ha).2
  have he : load 1 (mark A) a C = ((A.filter fun x => h x = y).card : ℝ) := by
    have key (x : V) : mark A x * (if x-a ∈ C then 1 else 0) =
        if x ∈ A ∧ h x = y then (1:ℝ) else 0 := by
      rw [← rel x a, hya]
      by_cases hx : x ∈ A <;> simp [mark,hx]
    simp only [load, key, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp
  rw [he,mul_comm]

/-- For r=p−1 the size budget is met when |A|/N ≤ q^(−p)
    and u = q^(−2). Both sides are sums over bins, without a 1/N factor. -/
theorem sparse_weighted {Y : Type} [Fintype Y] [DecidableEq Y]
    (hw : Indexed w N) (h : Submodule F V → V → Y)
    (rel : ∀ C, w C ≠ 0 → ∀ x a, h C x = h C a ↔ x-a ∈ C)
    (A : Finset V) (hu : 0 ≤ u) (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) (r : ℕ)
    (budget : ∀ j < r, (Fintype.card F : ℝ)^j * A.card ≤ N*u) :
    (∑ C, w C * ∑ y, (∑ x ∈ A with h C x = y, v x)^(r+1)) ≤
    (∑ x ∈ A, (v x)^(r+1)) * (1+u)^r := by
  calc
    _ ≤ ∑ C, w C * (∑ x ∈ A, (v x)^(r+1) * (load 1 (mark A) x C)^r) := by
      apply sum_le_sum
      intro C _
      by_cases hc : w C = 0
      · simp [hc]
      exact mul_le_mul_of_nonneg_left (powers_by_anchor C (h C) (rel C hc) A v hv r)
        (hw.nonneg C)
    _ = ∑ x ∈ A, (v x)^(r+1) * ∑ C, w C * (load 1 (mark A) x C)^r := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro C _
      ring
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sparse_anchor hw A hu x r budget)
        (pow_nonneg (hv x) _)

end
end Bucket
