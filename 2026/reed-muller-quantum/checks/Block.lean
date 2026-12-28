import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite lemmas for the block recovery argument. -/
namespace Block
open Matrix Finset
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Type} [CommRing R] [StarRing R]

/-- Move the density to get the weighted dual vector without commutation. -/
theorem weighted_trace (τ σ A E : Matrix I I R) (hσ : σᴴ = σ)
    (hτ : τᴴ = τ) (h : τ * σ = 1) :
    (τ * (A * τ * Aᴴ * σ)ᴴ * E).trace = (τ * Aᴴ * E * A).trace := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hσ, hτ]
  rw [← mul_assoc τ σ, h, one_mul, mul_assoc A, Matrix.trace_mul_comm A]

omit [DecidableEq I] in
/-- The order inside the fourth moment depends on both density factors. -/
theorem ordered_fourth (τ σ A : Matrix I I R) (hσ : σᴴ = σ) (hτ : τᴴ = τ) :
    τ * (A * τ * Aᴴ * σ)ᴴ * (A * τ * Aᴴ * σ) =
      τ * (σ * A * τ) * Aᴴ * A * (τ * Aᴴ * σ) := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hσ, hτ, mul_assoc]

omit [StarRing R] in
theorem centered (τ σ A : Matrix I I R) (h : τ * σ = 1) (hc : (τ * A).trace = 0) :
    (τ * (σ * A * τ)).trace = 0 := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, Matrix.trace_mul_comm, hc]

/-- Fourth moment for the asymmetric, standardized two-point law. -/
theorem fourth_step (u v : ℝ) :
    (u + 2*v)^4/5 + 4*(u-v/2)^4/5 ≤ (u^2+5*v^2)^2 := by
  nlinarith [sq_nonneg (2*u*v - 3*v^2/2), sq_nonneg (v^2)]

/-- Scalar passage from the two weighted Cauchy bounds to low-degree mass. -/
theorem mass (low a b J s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) (h : s^2 = a)
    (hb : b^2 ≤ a*J^2) (hJ : 0 ≤ J) (hl : low ≤ a*b) :
    low ≤ a*s*J := by
  have h1 : b ≤ s*J := by
    have : b^2 ≤ (s*J)^2 := by rw [mul_pow, h]; exact hb
    nlinarith [mul_nonneg hs hJ]
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left h1 ha)

theorem contract (a b c q : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (ha : ∀ j, 0 ≤ a j) (hstep : ∀ j, a (j+1) ≤ a j * (b j * c j + q j))
    (hbound : ∀ j, b j * c j + q j ≤ u) (t : ℕ) :
    a t ≤ a 0 * u ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    exact (hstep t).trans ((mul_le_mul_of_nonneg_left (hbound t) (ha t)).trans
      (mul_le_mul_of_nonneg_right ih hu))


/- The induction step for an arbitrary finite product law on the other sites.
u and v are the parts with and without the distinguished variable. -/
omit [DecidableEq I] in
theorem fourth_tensor (w u v : I → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ i, 0 ≤ w i)
    (hu : ∑ i, w i * (u i)^4 ≤ a^2)
    (hv : ∑ i, w i * (v i)^4 ≤ b^2) :
    ∑ i, w i * ((u i + 2*v i)^4/5 + 4*(u i-v i/2)^4/5)
       ≤ (a+5*b)^2 := by
  have cm := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i)*(u i)^2) (fun i => Real.sqrt (w i)*(v i)^2)
  have h1 (i : I) :
      Real.sqrt (w i) * (u i)^2 * (Real.sqrt (w i) * (v i)^2) =
         w i*((u i)^2 * (v i)^2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
  have h2 (x : I → ℝ) (i : I) : (Real.sqrt (w i) * (x i)^2)^2 = w i * (x i)^4 := by
    rw [mul_pow, Real.sq_sqrt (hw i), ← pow_mul]
  simp only [h1, h2] at cm
  have mixed : (∑ i, w i*((u i)^2*(v i)^2)) ≤ a*b := by
    have p : 0 ≤ ∑ i, w i * (v i)^4 :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
    have hh := cm.trans (mul_le_mul hu hv p (sq_nonneg a))
    rw [← mul_pow] at hh
    nlinarith [mul_nonneg ha hb]
  calc
    _ ≤ ∑ i, (w i * (u i)^4 + 10 * (w i*((u i)^2*(v i)^2)) +
         25 * (w i * (v i)^4)) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (fourth_step (u i) (v i)) (hw i)).trans (le_of_eq (by ring))
    _ ≤ (a+5*b)^2 := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith

/- Single coordinate grouping of the codeword measurement. -/
omit [StarRing R] [DecidableEq I] in
theorem grouping {J : Type} (B : Matrix I I R)
    (A : J → Matrix I I R) (S : Finset J) :
    ∑ i ∈ S, B * A i * B = B * (∑ i ∈ S, A i) * B := by
  rw [Finset.mul_sum, Finset.sum_mul]

#print axioms weighted_trace
#print axioms ordered_fourth
#print axioms centered
#print axioms fourth_step
#print axioms fourth_tensor
#print axioms mass
#print axioms contract
#print axioms grouping
end Block
