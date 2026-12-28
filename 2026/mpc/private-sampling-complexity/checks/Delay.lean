import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The delay recurrence, cost and split calculations. -/
namespace Delay
noncomputable section
set_option maxHeartbeats 1400000

def step (v : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (a,b,c,d,e) := v
  ((a-2*b+c)/4,(b-c)/4,c/4,d/8,e/4)

def current (z w t : ℝ) (j : ℕ) :=
  ((1-2*j*z+(j:ℝ)^2*w)/4^j,(z-j*w)/4^j,w/4^j,(1/2:ℝ)^j/4^j,t/4^j)

theorem advance (z w t : ℝ) (j : ℕ) :
    step (current z w t j) = current z w t (j+1) := by
  simp only [step, current, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, pow_succ]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem trajectory (z w t : ℝ) (j : ℕ) :
    step^[j] ((1:ℝ),z,w,1,t) = current z w t j := by
  induction j with
  | zero => simp [current]
  | succ j ih => rw [Function.iterate_succ_apply', ih, advance]

theorem forced (L : ℕ) (z t : ℝ) (hz : (L:ℝ)*z = 1)
    (h : ∀ j : ℕ, let v := step^[j] ((1:ℝ),z,z^2,1,t);
                   v.2.2.2.2 ≤ v.1 + v.2.2.2.1) :
    t ≤ (1/2:ℝ)^L := by
  have hL := h L
  rw [trajectory] at hL
  have h0 : 1-2*(L:ℝ)*z+(L:ℝ)^2*z^2 = 0 := by
    rw [← mul_pow, hz, mul_assoc, hz]; norm_num
  simp only [current, h0, zero_div, zero_add] at hL
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 4^L)).mp hL

theorem same_mean (a b c d : ℝ) :
    (2*a-(b+c+d)/3)/2 + b/6 + c/6 + d/6 = a := by ring

theorem cross_mass (w : ℝ) (h : -(1/3:ℝ)/2 + w + w = 0) : w = 1/12 := by linarith

theorem pair_growth (a b : ℝ) (ha : a < 1/4) :
    a*(-2) + (1-a)*(2*a/(1-a)) = 0 ∧ a*b+(1-a)*b = b := by
  have h : 1-a ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · ring

theorem growth (V : ℕ → ℝ) (t : ℝ) (h0 : V 0 = 0)
    (h : ∀ j, V (j+1) ≤ 5*V j + t/6) (j : ℕ) :
    V j ≤ (5^j-1)*t/24 := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [pow_succ]
    linarith [h j]

theorem conditional_tail (V : ℕ → ℝ) (t : ℝ) (h0 : V 0 = 0)
    (h : ∀ j, V (j+1) ≤ 5*V j + t/6) (j : ℕ)
    (ht : 0 ≤ t) (S p : ℝ) (hs : 1/45 ≤ S)
    (hp : S ≤ p + 16*V j) : 1/45 - 5^j*t ≤ p := by
  have hnonneg : 0 ≤ (5:ℝ)^j*t := by positivity
  linarith [growth V t h0 h j]

theorem deadline (L r : ℕ) (h : 4*r+8 ≤ L) :
    (5:ℝ)^r*(1/2)^L ≤ 1/256 := by
  have h1 : (1/2:ℝ)^L ≤ (1/2:ℝ)^(4*r+8) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  calc
    _ ≤ 5^r * (1/2:ℝ)^(4*r+8) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (5*(1/2:ℝ)^4)^r * (1/2:ℝ)^8 := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ 1 * (1/2:ℝ)^8 := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = _ := by norm_num


def slack (z u a : ℝ) := 2*u-3*a*z+a^2

/-- A true counter has nonnegative slack at every adjacent dyadic interval. -/
theorem counter (z a : ℝ) (ha : 0 ≤ a) (h : z ≤ a/2 ∨ a ≤ z) : 0 ≤ slack z (z^2) a := by
  have h' : 0 ≤ (z-a)*(z-a/2) := by
    cases h with
    | inl h =>
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    | inr h =>
      exact mul_nonneg (by linarith) (by linarith)
  unfold slack
  nlinarith

/-- Equality on two adjacent facets determines each interior counter. -/
theorem extreme (z u a : ℝ) (ha : 0 < a)
    (h1 : slack z u a = 0) (h2 : slack z u (2*a) = 0) :
    z = a ∧ u = a^2 := by
  unfold slack at *
  have h : 3*a*(a-z) = 0 := by linarith
  have hz : z = a := by
    have he := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith
  subst z
  exact ⟨rfl, by linarith⟩

theorem mean_zero {I : Type} [Fintype I] (p d : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (h : ∑ i, p i * d i = 0) (i : I) (hi : 0 < p i) : d i = 0 := by
  have hn (j : I) (_ : j ∈ Finset.univ) := mul_nonneg (hp j) (hd j)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp h0).resolve_left hi.ne'

#print axioms trajectory
#print axioms forced
#print axioms same_mean
#print axioms cross_mass
#print axioms pair_growth
#print axioms conditional_tail
#print axioms deadline
#print axioms counter
#print axioms extreme
#print axioms mean_zero
end
end Delay
