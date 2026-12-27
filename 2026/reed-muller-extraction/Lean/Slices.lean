import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Truncation in a commutative algebra with a submultiplicative mass.
In the application multiplication is convolution. -/
namespace Slices

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {R I : Type} [CommRing R]

structure Control (N : R → ℝ) : Prop where
  pos : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  one : N 1 = 1
  add : ∀ x y, N (x + y) ≤ N x + N y
  mul : ∀ x y, N (x * y) ≤ N x * N y

variable {N : R → ℝ}

def term (s J : Finset I) (u : I → R) :=
  (∏ i ∈ J, (1 - u i)) * ∏ i ∈ s \ J, u i

def sieve (s : Finset I) (u : I → R) (a : ℕ) :=
  ∑ J ∈ s.powerset with J.card ≤ a, term s J u

theorem expansion (s : Finset I) (u : I → R) (a : ℕ) :
    sieve s u a + ∑ J ∈ s.powerset with ¬ J.card ≤ a, term s J u = 1 := by
  unfold sieve
  rw [sum_filter_add_sum_filter_not]
  unfold term
  rw [← prod_add]
  simp

theorem factor (s J : Finset I) (hJ : J ⊆ s) (u p : I → R)
    (h : ∀ i, u i * p i = u i) :
    term s J u * (∏ i ∈ s, p i) =
      (∏ i ∈ J, (p i - u i)) * ∏ i ∈ s \ J, u i := by
  unfold term
  conv_lhs => rhs; rw [← prod_sdiff hJ, mul_comm]
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [sub_mul, one_mul, h]

theorem sumMass (H : Control N) (s : Finset I) (x : I → R) :
    N (∑ i ∈ s, x i) ≤ ∑ i ∈ s, N (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [H.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (H.add _ _).trans (add_le_add le_rfl ih)

theorem productMass (H : Control N) (s : Finset I) (x : I → R) (m : ℝ)
    (hx : ∀ i, N (x i) ≤ m) :
    N (∏ i ∈ s, x i) ≤ m^s.card := by
  have aux (i) : 0 ≤ m := (H.pos (x i)).trans (hx i)
  induction s using Finset.induction_on with
  | empty => simp [H.one]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (H.mul _ _).trans (mul_le_mul (hx i) ih (H.pos _) (aux i))

theorem massBound (H : Control N) (s : Finset I) (u : I → R) (a : ℕ)
    (hu : ∀ i, N (u i) ≤ 1) (hv : ∀ i, N (1 - u i) ≤ 2) :
    N (sieve s u a) ≤ ∑ J ∈ s.powerset with J.card ≤ a, (2 : ℝ)^J.card := by
  refine (sumMass H _ _).trans (sum_le_sum fun J _ => ?_)
  unfold term
  have h := productMass H (s \ J) u 1 hu
  rw [one_pow] at h
  exact (H.mul _ _).trans ((mul_le_of_le_one_right (H.pos _) h).trans
    (productMass H J _ 2 hv))

theorem discarded (H : Control N) (s : Finset I) (u p : I → R) (a : ℕ)
    (e : ℝ) (hu : ∀ i, N (u i) ≤ 1)
    (hp : ∀ i, u i * p i = u i) (he : ∀ i, N (p i - u i) ≤ e) :
    N ((1 - sieve s u a) * ∏ i ∈ s, p i) ≤
      ∑ J ∈ s.powerset with ¬ J.card ≤ a, e^J.card := by
  have h := expansion s u a
  rw [← eq_sub_of_add_eq' h, Finset.sum_mul]
  refine (sumMass H _ _).trans (sum_le_sum fun J hJ => ?_)
  rw [factor s J (mem_powerset.mp (mem_filter.mp hJ).1) u p hp]
  have hu' := productMass H (s \ J) u 1 hu
  rw [one_pow] at hu'
  exact (H.mul _ _).trans ((mul_le_of_le_one_right (H.pos _) hu').trans
    (productMass H J _ e he))

/-- The bound on each discarded term is needed only at the original input. -/
theorem telescope (H : Control N) (s : Finset I) (T : I → R) (P : R)
    (M d : ℝ) (hm : 1 ≤ M) (hd : 0 ≤ d)
    (ht : ∀ i, N (T i) ≤ M) (he : ∀ i, N ((1-T i)*P) ≤ d) :
    N ((1-∏ i ∈ s, T i)*P) ≤ (s.card : ℝ) * M^s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp [H.zero]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [show (1 - T i * ∏ j ∈ s, T j)*P =
      (1-T i)*P + T i*((1-∏ j ∈ s, T j)*P) by ring]
    refine (H.add _ _).trans ((add_le_add (he i) ((H.mul _ _).trans
      (mul_le_mul (ht i) ih (H.pos _) (by linarith)))).trans ?_)
    have H1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := s.card+1) hm) hd
    rw [pow_succ] at H1 ⊢
    linarith

/-- Fourier evaluation of a sieve at a character meeting exactly the slices in B. -/
theorem mask (s B : Finset I) (hB : B ⊆ s) (a : ℕ) :
    sieve s (fun i => if i ∈ B then (0 : ℝ) else 1) a =
    if B.card ≤ a then 1 else 0 := by
  have calcTerm (J : Finset I) (hj : J ⊆ s) :
      term s J (fun i => if i ∈ B then (0 : ℝ) else 1) =
        if B = J then 1 else 0 := by
    unfold term
    by_cases h : B = J
    · subst J
      rw [ite_eq_left rfl]
      have r : (∏ i ∈ B, (1-(if i ∈ B then (0 : ℝ) else 1))) = 1 :=
        prod_eq_one fun i hi => by simp [hi]
      rw [r,one_mul]
      exact prod_eq_one fun i hi => ite_eq_right (mem_sdiff.mp hi).2
    rw [ite_eq_right h]
    by_cases h1 : B ⊆ J
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ J ⊆ B from fun h2 => h (Subset.antisymm h1 h2))
      rw [prod_eq_zero hi (by simp [hn]),zero_mul]
    · obtain ⟨i,hi,hn⟩ := not_subset.mp h1
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hB hi, hn⟩) (by simp [hi]),mul_zero]
  unfold sieve
  refine (sum_congr rfl fun J h => calcTerm J (mem_powerset.mp (mem_filter.mp h).1)).trans ?_
  rw [sum_ite_eq]
  simp [hB]
