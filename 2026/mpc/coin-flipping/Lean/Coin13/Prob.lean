module
public import Mathlib

@[expose] public section

/-!
# Finite uniform probability

Expectations of real random variables on a finite type with the uniform
distribution, independence of functions of disjoint coordinate blocks of a
product, and a weighted power-mean inequality.
-/

namespace Coin13

open Finset

section Expectation

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real random variable under the uniform distribution on a finite type. -/
noncomputable def E (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / (Fintype.card Ω : ℝ)

theorem E_add (f g : Ω → ℝ) : E (fun ω => f ω + g ω) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_sub (f g : Ω → ℝ) : E (fun ω => f ω - g ω) = E f - E g := by
  simp only [E, Finset.sum_sub_distrib, sub_div]

theorem E_const_mul (c : ℝ) (f : Ω → ℝ) : E (fun ω => c * f ω) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

theorem E_sum {α : Type*} (s : Finset α) (f : α → Ω → ℝ) :
    E (fun ω => ∑ a ∈ s, f a ω) = ∑ a ∈ s, E (f a) := by
  simp only [E]
  rw [Finset.sum_comm, Finset.sum_div]

theorem E_const [Nonempty Ω] (c : ℝ) : E (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : E f ≤ E g := by
  unfold E
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E f :=
  div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem abs_E_le (f : Ω → ℝ) : |E f| ≤ E (fun ω => |f ω|) := by
  unfold E
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem E_le_of_le [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) : E f ≤ c :=
  (E_mono h).trans_eq (E_const c)

theorem abs_E_le_of_abs_le [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, |f ω| ≤ c) :
    |E f| ≤ c :=
  (abs_E_le f).trans (E_le_of_le h)

theorem E_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : E f = E g := by
  have : f = g := funext h
  rw [this]

/-- A weighted power-mean inequality for sub-probability weights:
if `E ∑ w |U|^p ≤ M` then `E ∑ w |U| ≤ M^(1/p)`. -/
theorem weighted_rpow_mean [Nonempty Ω] {p : ℝ} (hp : 1 < p) (r : ℕ) (w U : ℕ → Ω → ℝ)
    (hw0 : ∀ s ω, 0 ≤ w s ω) (hw1 : ∀ ω, ∑ s ∈ range r, w s ω ≤ 1) {M : ℝ} (hM : 0 < M)
    (h : E (fun ω => ∑ s ∈ range r, w s ω * |U s ω| ^ p) ≤ M) :
    E (fun ω => ∑ s ∈ range r, w s ω * |U s ω|) ≤ M ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans one_pos hp
  set c := M ^ (1 / p) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hM _
  have hcp : c ^ p = M := by
    rw [hc, ← Real.rpow_mul hM.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ c / (p * M) * x ^ p + c * (p - 1) / p := by
    intro x hx
    have hb := one_add_mul_self_le_rpow_one_add (s := x / c - 1)
      (by linarith [div_nonneg hx hc0.le]) hp.le
    have e1 : (1 + (x / c - 1)) ^ p = x ^ p / M := by
      rw [show 1 + (x / c - 1) = x / c by ring, Real.div_rpow hx hc0.le, hcp]
    rw [e1] at hb
    have e2 : x = c / p * (1 + p * (x / c - 1)) + c * (p - 1) / p := by
      field_simp
      ring
    have e3 : c / p * (x ^ p / M) = c / (p * M) * x ^ p := by
      field_simp
    have hcp0 : 0 ≤ c / p := (div_pos hc0 hp0).le
    have := mul_le_mul_of_nonneg_left hb hcp0
    linarith
  have hcoef : 0 ≤ c * (p - 1) / p :=
    div_nonneg (mul_nonneg hc0.le (by linarith)) hp0.le
  have hpt : ∀ ω, ∑ s ∈ range r, w s ω * |U s ω| ≤
      c / (p * M) * ∑ s ∈ range r, w s ω * |U s ω| ^ p + c * (p - 1) / p := by
    intro ω
    calc ∑ s ∈ range r, w s ω * |U s ω|
        ≤ ∑ s ∈ range r, (c / (p * M) * (w s ω * |U s ω| ^ p) + c * (p - 1) / p * w s ω) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := mul_le_mul_of_nonneg_left (key |U s ω| (abs_nonneg _)) (hw0 s ω)
          linarith
      _ = c / (p * M) * ∑ s ∈ range r, w s ω * |U s ω| ^ p
            + c * (p - 1) / p * ∑ s ∈ range r, w s ω := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (hw1 ω) hcoef
          linarith
  have hcoef2 : 0 ≤ c / (p * M) := (div_pos hc0 (mul_pos hp0 hM)).le
  calc E (fun ω => ∑ s ∈ range r, w s ω * |U s ω|)
      ≤ E (fun ω => c / (p * M) * ∑ s ∈ range r, w s ω * |U s ω| ^ p + c * (p - 1) / p) :=
        E_mono hpt
    _ = c / (p * M) * E (fun ω => ∑ s ∈ range r, w s ω * |U s ω| ^ p) + c * (p - 1) / p := by
        rw [E_add, E_const_mul, E_const]
    _ ≤ c / (p * M) * M + c * (p - 1) / p := by
        have := mul_le_mul_of_nonneg_left h hcoef2
        linarith
    _ = c := by
        field_simp
        ring

end Expectation

section Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-- `mix A ω ω'` takes the coordinates in `A` from `ω` and all other coordinates from `ω'`. -/
def mix (A : Finset ι) (ω ω' : ∀ i, T i) : ∀ i, T i := fun j => if j ∈ A then ω j else ω' j

/-- Independence of disjoint coordinate blocks under the uniform distribution on a
finite product: if `f` only reads the coordinates in `A` and `g` only reads the
coordinates outside `A`, the expectation of the product factors. -/
theorem E_mul_of_indep (A : Finset ι) (f g : (∀ i, T i) → ℝ)
    (hf : ∀ ω ω', (∀ j ∈ A, ω j = ω' j) → f ω = f ω')
    (hg : ∀ ω ω', (∀ j, j ∉ A → ω j = ω' j) → g ω = g ω') :
    E (fun ω => f ω * g ω) = E f * E g := by
  let Φ : (∀ i, T i) × (∀ i, T i) → (∀ i, T i) × (∀ i, T i) :=
    fun q => (mix A q.1 q.2, mix A q.2 q.1)
  have hΦ : Function.Involutive Φ := by
    intro q
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases hj : j ∈ A <;> simp [Φ, mix, hj]
  have key : (∑ ω, f ω) * (∑ ω, g ω) =
      (Fintype.card (∀ i, T i) : ℝ) * ∑ ω, f ω * g ω := by
    have h1 : (∑ ω, f ω) * (∑ ω, g ω) =
        ∑ q : (∀ i, T i) × (∀ i, T i), f q.1 * g q.2 := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    have h2 : ∑ q : (∀ i, T i) × (∀ i, T i), f q.1 * g q.2 =
        ∑ q : (∀ i, T i) × (∀ i, T i), f (Φ q).1 * g (Φ q).1 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      · exact hf _ _ (fun j hj => by simp [Φ, mix, hj])
      · exact hg _ _ (fun j hj => by simp [Φ, mix, hj])
    have h3 : ∑ q : (∀ i, T i) × (∀ i, T i), f (Φ q).1 * g (Φ q).1 =
        ∑ q : (∀ i, T i) × (∀ i, T i), f q.1 * g q.1 :=
      Equiv.sum_comp hΦ.toPerm (fun q => f q.1 * g q.1)
    rw [h1, h2, h3, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  unfold E
  rcases eq_or_ne (Fintype.card (∀ i, T i) : ℝ) 0 with h0 | h0
  · rw [h0, div_zero, div_zero, div_zero, mul_zero]
  · rw [div_mul_div_comm, key]
    field_simp

end Product

end Coin13
