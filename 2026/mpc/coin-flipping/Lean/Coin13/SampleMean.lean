module
public import Coin13.Prob

@[expose] public section

/-!
# Sampler laws and empirical means

The sampled argument draws finitely many independent bits and subsets.  A law is
represented by its expectation operator, a positive normalized linear functional
(`IsMean`).  The two concrete laws are explicit finite recursions:

* `Bexp ρ n` averages over `n` independent bits, each `true` with probability `ρ`;
* `Iexp A N` averages over `N` independent draws from the law `A`.

The main result of this file is the empirical mean estimate `Iexp_abs_emp_sub_le`:
the mean of `N` independent draws of a variable with values in `[-1,1]` is within
`1/√N` of its expectation in expected absolute value.  The proof computes the
second moment of the sum of the centered draws exactly (`Iexp_sq_dev`).
-/

namespace Coin13

open Finset

/-- The expectation operator of a law on `α`: a positive, normalized, linear functional. -/
structure IsMean {α : Type*} (A : (α → ℝ) → ℝ) : Prop where
  add : ∀ f g : α → ℝ, A (fun x => f x + g x) = A f + A g
  smul : ∀ (c : ℝ) (f : α → ℝ), A (fun x => c * f x) = c * A f
  mono : ∀ f g : α → ℝ, (∀ x, f x ≤ g x) → A f ≤ A g
  one : A (fun _ => 1) = 1

namespace IsMean

variable {α : Type*} {A : (α → ℝ) → ℝ}

theorem const (h : IsMean A) (c : ℝ) : A (fun _ => c) = c := by
  have h1 := h.smul c (fun _ => 1)
  simp only [mul_one, h.one] at h1
  exact h1

theorem neg (h : IsMean A) (f : α → ℝ) : A (fun x => -f x) = -A f := by
  have h1 := h.smul (-1) f
  simp only [neg_one_mul] at h1
  exact h1

theorem sub (h : IsMean A) (f g : α → ℝ) : A (fun x => f x - g x) = A f - A g := by
  have e : (fun x => f x - g x) = fun x => f x + -g x := funext fun x => sub_eq_add_neg _ _
  rw [e, h.add, h.neg, sub_eq_add_neg]

theorem mul_const (h : IsMean A) (f : α → ℝ) (c : ℝ) : A (fun x => f x * c) = A f * c := by
  have e : (fun x => f x * c) = fun x => c * f x := funext fun x => mul_comm _ _
  rw [e, h.smul, mul_comm]

theorem div_const (h : IsMean A) (f : α → ℝ) (c : ℝ) : A (fun x => f x / c) = A f / c := by
  have e : (fun x => f x / c) = fun x => c⁻¹ * f x := funext fun x => div_eq_inv_mul _ _
  rw [e, h.smul, div_eq_inv_mul]

theorem sum (h : IsMean A) {β : Type*} (s : Finset β) (f : β → α → ℝ) :
    A (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, A (f a) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h.const 0
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [h.add, ih]

theorem nonneg (h : IsMean A) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ A f := by
  have h1 := h.mono (fun _ => 0) f hf
  rwa [h.const] at h1

theorem le_const (h : IsMean A) {f : α → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) : A f ≤ c :=
  (h.mono f _ hf).trans_eq (h.const c)

theorem abs_le (h : IsMean A) (f : α → ℝ) : |A f| ≤ A (fun x => |f x|) := by
  rw [_root_.abs_le]
  constructor
  · have h1 := h.mono (fun x => -|f x|) f (fun x => neg_abs_le _)
    rwa [h.neg] at h1
  · exact h.mono _ _ fun x => le_abs_self _

theorem abs_le_const (h : IsMean A) {f : α → ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) : |A f| ≤ c :=
  (h.abs_le f).trans (h.le_const hf)

/-- Cauchy–Schwarz for a law: `(E|f|)^2 ≤ E f^2`. -/
theorem sq_abs_le (h : IsMean A) (f : α → ℝ) :
    (A (fun x => |f x|)) ^ 2 ≤ A (fun x => f x ^ 2) := by
  have h1 : 0 ≤ A (fun x => f x ^ 2
      + ((-(2 * A (fun x => |f x|))) * |f x| + A (fun x => |f x|) ^ 2)) :=
    h.nonneg fun x => by
      nlinarith [sq_nonneg (|f x| - A (fun x => |f x|)), sq_abs (f x)]
  rw [h.add, h.add, h.smul, h.const] at h1
  nlinarith

theorem abs_le_sqrt (h : IsMean A) (f : α → ℝ) :
    A (fun x => |f x|) ≤ Real.sqrt (A (fun x => f x ^ 2)) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (h.sq_abs_le f))

/-- The uniform expectation over a finite type exchanges with every law. -/
theorem E_comm (h : IsMean A) {Ω : Type*} [Fintype Ω] (f : α → Ω → ℝ) :
    A (fun x => E (fun ω => f x ω)) = E (fun ω => A (fun x => f x ω)) := by
  unfold E
  rw [h.div_const, h.sum]

/-- A law on a pair: draw `x` from `A`, then `y` from `B x`. -/
theorem comp (h : IsMean A) {β : Type*} {B : α → (β → ℝ) → ℝ} (hB : ∀ x, IsMean (B x)) :
    IsMean (fun f : α × β → ℝ => A (fun x => B x (fun y => f (x, y)))) where
  add := fun f g => by
    have e : (fun x => B x (fun y => f (x, y) + g (x, y)))
        = fun x => B x (fun y => f (x, y)) + B x (fun y => g (x, y)) :=
      funext fun x => (hB x).add _ _
    show A (fun x => B x (fun y => f (x, y) + g (x, y))) = _
    rw [e, h.add]
  smul := fun c f => by
    have e : (fun x => B x (fun y => c * f (x, y)))
        = fun x => c * B x (fun y => f (x, y)) :=
      funext fun x => (hB x).smul _ _
    show A (fun x => B x (fun y => c * f (x, y))) = _
    rw [e, h.smul]
  mono := fun f g hfg => h.mono _ _ fun x => (hB x).mono _ _ fun y => hfg (x, y)
  one := by
    have e : (fun x => B x (fun _ => (1 : ℝ))) = fun _ => 1 := funext fun x => (hB x).one
    show A (fun x => B x (fun _ => (1 : ℝ))) = 1
    rw [e, h.one]

end IsMean

/-- The uniform expectation over a nonempty finite type is a law. -/
theorem isMean_E {Ω : Type*} [Fintype Ω] [Nonempty Ω] : IsMean (E : (Ω → ℝ) → ℝ) where
  add := E_add
  smul := E_const_mul
  mono := fun _ _ hfg => E_mono hfg
  one := E_const 1

/-- Evaluation at a point is a law. -/
theorem isMean_eval {α : Type*} (a : α) : IsMean (fun f : α → ℝ => f a) where
  add := fun _ _ => rfl
  smul := fun _ _ => rfl
  mono := fun _ _ hfg => hfg a
  one := rfl

/-! ### Independent bits -/

/-- Expectation over a list of `n` independent bits, each `true` with probability `ρ`. -/
noncomputable def Bexp (ρ : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f =>
    (1 - ρ) * Bexp ρ n (fun c => f (false :: c)) + ρ * Bexp ρ n (fun c => f (true :: c))

theorem Bexp_zero (ρ : ℝ) (f : List Bool → ℝ) : Bexp ρ 0 f = f [] := rfl

theorem Bexp_succ (ρ : ℝ) (n : ℕ) (f : List Bool → ℝ) :
    Bexp ρ (n + 1) f
      = (1 - ρ) * Bexp ρ n (fun c => f (false :: c)) + ρ * Bexp ρ n (fun c => f (true :: c)) :=
  rfl

theorem isMean_Bexp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : ∀ n, IsMean (Bexp ρ n)
  | 0 =>
    { add := fun _ _ => rfl
      smul := fun _ _ => rfl
      mono := fun _ _ h => h []
      one := rfl }
  | n + 1 => by
    have ih := isMean_Bexp hρ0 hρ1 n
    have hρ' : 0 ≤ 1 - ρ := by linarith
    refine ⟨fun f g => ?_, fun c f => ?_, fun f g hfg => ?_, ?_⟩
    · rw [Bexp_succ, Bexp_succ, Bexp_succ, ih.add, ih.add]
      ring
    · rw [Bexp_succ, Bexp_succ, ih.smul, ih.smul]
      ring
    · rw [Bexp_succ, Bexp_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih.mono _ _ fun c => hfg _) hρ')
        (mul_le_mul_of_nonneg_left (ih.mono _ _ fun c => hfg _) hρ0)
    · rw [Bexp_succ, ih.one]
      ring

/-- A finite average of bits exchanges with every law. -/
theorem Bexp_exch (ρ : ℝ) {β : Type*} {B : (β → ℝ) → ℝ} (hB : IsMean B) :
    ∀ (n : ℕ) (f : β → List Bool → ℝ),
      B (fun y => Bexp ρ n (fun c => f y c)) = Bexp ρ n (fun c => B (fun y => f y c))
  | 0, _ => rfl
  | n + 1, f => by
    have e : (fun y => Bexp ρ (n + 1) (fun c => f y c))
        = fun y => (1 - ρ) * Bexp ρ n (fun c => f y (false :: c))
            + ρ * Bexp ρ n (fun c => f y (true :: c)) := rfl
    rw [e, hB.add, hB.smul, hB.smul, Bexp_exch ρ hB n, Bexp_exch ρ hB n, Bexp_succ]

/-! ### Independent draws -/

/-- Prepend a draw to a finite sample. -/
def vcons {α : Type*} {N : ℕ} (x : α) (xs : Fin N → α) : Fin (N + 1) → α :=
  fun j => Fin.cases (motive := fun _ => α) x xs j

@[simp] theorem vcons_zero {α : Type*} {N : ℕ} (x : α) (xs : Fin N → α) : vcons x xs 0 = x :=
  rfl

@[simp] theorem vcons_succ {α : Type*} {N : ℕ} (x : α) (xs : Fin N → α) (j : Fin N) :
    vcons x xs j.succ = xs j := by
  simp [vcons]

/-- Expectation over `N` independent draws from the law `A`. -/
noncomputable def Iexp {α : Type*} (A : (α → ℝ) → ℝ) : (N : ℕ) → ((Fin N → α) → ℝ) → ℝ
  | 0, f => f (fun j => j.elim0)
  | N + 1, f => A (fun x => Iexp A N (fun xs => f (vcons x xs)))

theorem Iexp_succ {α : Type*} (A : (α → ℝ) → ℝ) (N : ℕ) (f : (Fin (N + 1) → α) → ℝ) :
    Iexp A (N + 1) f = A (fun x => Iexp A N (fun xs => f (vcons x xs))) := rfl

theorem isMean_Iexp {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) : ∀ N, IsMean (Iexp A N)
  | 0 =>
    { add := fun _ _ => rfl
      smul := fun _ _ => rfl
      mono := fun _ _ h => h _
      one := rfl }
  | N + 1 => by
    have ih := isMean_Iexp hA N
    refine ⟨fun f g => ?_, fun c f => ?_, fun f g hfg => ?_, ?_⟩
    · have e : (fun x => Iexp A N (fun xs => f (vcons x xs) + g (vcons x xs)))
          = fun x => Iexp A N (fun xs => f (vcons x xs)) + Iexp A N (fun xs => g (vcons x xs)) :=
        funext fun x => ih.add _ _
      show A (fun x => Iexp A N (fun xs => f (vcons x xs) + g (vcons x xs))) = _
      rw [e, hA.add]
      rfl
    · have e : (fun x => Iexp A N (fun xs => c * f (vcons x xs)))
          = fun x => c * Iexp A N (fun xs => f (vcons x xs)) :=
        funext fun x => ih.smul _ _
      show A (fun x => Iexp A N (fun xs => c * f (vcons x xs))) = _
      rw [e, hA.smul]
      rfl
    · exact hA.mono _ _ fun x => ih.mono _ _ fun xs => hfg _
    · have e : (fun _ : α => Iexp A N (fun _ => (1 : ℝ))) = fun _ => 1 :=
        funext fun _ => ih.one
      show A (fun _ : α => Iexp A N (fun _ => (1 : ℝ))) = 1
      rw [e, hA.one]

/-- Independent draws exchange with every law that the single draw exchanges with. -/
theorem Iexp_exch {α β : Type*} {A : (α → ℝ) → ℝ} {B : (β → ℝ) → ℝ}
    (hAB : ∀ f : β → α → ℝ, B (fun y => A (fun x => f y x)) = A (fun x => B (fun y => f y x))) :
    ∀ (N : ℕ) (f : β → (Fin N → α) → ℝ),
      B (fun y => Iexp A N (fun xs => f y xs)) = Iexp A N (fun xs => B (fun y => f y xs))
  | 0, _ => rfl
  | N + 1, f => by
    have e : (fun y => Iexp A (N + 1) (fun xs => f y xs))
        = fun y => A (fun x => Iexp A N (fun xs => f y (vcons x xs))) := rfl
    rw [e, hAB, Iexp_succ]
    congr 1
    funext x
    exact Iexp_exch hAB N (fun y xs => f y (vcons x xs))

/-- The expected sum of `N` draws. -/
theorem Iexp_sum {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) (h : α → ℝ) :
    ∀ N : ℕ, Iexp A N (fun ξ => ∑ j, h (ξ j)) = N * A h
  | 0 => by simp [Iexp]
  | N + 1 => by
    have ih := Iexp_sum hA h N
    have hN := isMean_Iexp hA N
    have key : ∀ x, Iexp A N (fun xs => ∑ j, h (vcons x xs j)) = h x + N * A h := by
      intro x
      have e1 : (fun xs : Fin N → α => ∑ j, h (vcons x xs j))
          = fun xs => h x + ∑ j, h (xs j) := by
        funext xs
        rw [Fin.sum_univ_succ]
        simp only [vcons_zero, vcons_succ]
      rw [e1, hN.add, hN.const, ih]
    show A (fun x => Iexp A N (fun xs => ∑ j, h (vcons x xs j))) = _
    rw [funext key, hA.add, hA.const]
    push_cast
    ring

/-- **Second moment of the centered sum.**  For `N` independent draws the cross terms
vanish, so the second moment of `∑ h(ξ_j) - N μ` is `N` times the variance of one draw. -/
theorem Iexp_sq_dev {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) (h : α → ℝ) :
    ∀ N : ℕ, Iexp A N (fun ξ => (∑ j, h (ξ j) - N * A h) ^ 2)
      = N * A (fun x => (h x - A h) ^ 2)
  | 0 => by simp [Iexp]
  | N + 1 => by
    have ih := Iexp_sq_dev hA h N
    have hN := isMean_Iexp hA N
    have hs := Iexp_sum hA h N
    have key : ∀ x,
        Iexp A N (fun xs => (∑ j, h (vcons x xs j) - ((N + 1 : ℕ) : ℝ) * A h) ^ 2)
          = (h x - A h) ^ 2 + N * A (fun x => (h x - A h) ^ 2) := by
      intro x
      have e1 : (fun xs : Fin N → α =>
            (∑ j, h (vcons x xs j) - ((N + 1 : ℕ) : ℝ) * A h) ^ 2)
          = fun xs => (h x - A h) ^ 2 + (2 * (h x - A h)) * (∑ j, h (xs j) - N * A h)
              + (∑ j, h (xs j) - N * A h) ^ 2 := by
        funext xs
        rw [Fin.sum_univ_succ]
        simp only [vcons_zero, vcons_succ]
        push_cast
        ring
      rw [e1, hN.add, hN.add, hN.const, hN.smul, hN.sub, hN.const, hs, ih]
      ring
    show A (fun x =>
      Iexp A N (fun xs => (∑ j, h (vcons x xs j) - ((N + 1 : ℕ) : ℝ) * A h) ^ 2)) = _
    rw [funext key, hA.add, hA.const]
    push_cast
    ring

/-! ### Empirical means -/

/-- The mean of `h` over the sample `ξ`. -/
noncomputable def emp {α : Type*} {N : ℕ} (h : α → ℝ) (ξ : Fin N → α) : ℝ :=
  (∑ j, h (ξ j)) / N

theorem emp_sub {α : Type*} {N : ℕ} (f g : α → ℝ) (ξ : Fin N → α) :
    emp (fun x => f x - g x) ξ = emp f ξ - emp g ξ := by
  unfold emp
  rw [Finset.sum_sub_distrib, sub_div]

theorem emp_nonneg {α : Type*} {N : ℕ} {h : α → ℝ} (hh : ∀ x, 0 ≤ h x) (ξ : Fin N → α) :
    0 ≤ emp h ξ :=
  div_nonneg (Finset.sum_nonneg fun j _ => hh (ξ j)) (Nat.cast_nonneg N)

theorem emp_le_one {α : Type*} {N : ℕ} {h : α → ℝ} (hh : ∀ x, h x ≤ 1) (ξ : Fin N → α) :
    emp h ξ ≤ 1 := by
  unfold emp
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    simp
  · rw [div_le_one (Nat.cast_pos.mpr h0)]
    calc ∑ j, h (ξ j) ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => hh (ξ j)
      _ = N := by simp

theorem abs_emp_le {α : Type*} {N : ℕ} {h : α → ℝ} (hh : ∀ x, |h x| ≤ 1) (ξ : Fin N → α) :
    |emp h ξ| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h1 := emp_le_one (h := fun x => -h x) (fun x => (neg_le_abs _).trans (hh x)) ξ
    have e : emp (fun x => -h x) ξ = -emp h ξ := by
      unfold emp
      rw [Finset.sum_neg_distrib, neg_div]
    rw [e] at h1
    linarith
  · exact emp_le_one (fun x => (le_abs_self _).trans (hh x)) ξ

/-- The empirical mean is unbiased. -/
theorem Iexp_emp {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) (h : α → ℝ) {N : ℕ}
    (hN : 0 < N) : Iexp A N (fun ξ => emp h ξ) = A h := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  show Iexp A N (fun ξ => (∑ j, h (ξ j)) / (N : ℝ)) = A h
  rw [(isMean_Iexp hA N).div_const, Iexp_sum hA h N]
  field_simp

/-- The variance of a variable with values in `[-1,1]` is at most one. -/
theorem IsMean.var_le_one {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) {h : α → ℝ}
    (hh : ∀ x, |h x| ≤ 1) : A (fun x => (h x - A h) ^ 2) ≤ 1 := by
  have e : (fun x => (h x - A h) ^ 2)
      = fun x => h x ^ 2 + ((-(2 * A h)) * h x + A h ^ 2) := by
    funext x
    ring
  rw [e, hA.add, hA.add, hA.smul, hA.const]
  have h2 : A (fun x => h x ^ 2) ≤ 1 := hA.le_const fun x => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hh x)
  nlinarith [sq_nonneg (A h)]

/-- **Empirical mean estimate.**  For `N ≥ 1` independent draws of a variable with values in
`[-1,1]`, the expected absolute error of the empirical mean is at most `1/√N`. -/
theorem Iexp_abs_emp_sub_le {α : Type*} {A : (α → ℝ) → ℝ} (hA : IsMean A) {h : α → ℝ}
    (hh : ∀ x, |h x| ≤ 1) {N : ℕ} (hN : 0 < N) :
    Iexp A N (fun ξ => |emp h ξ - A h|) ≤ 1 / Real.sqrt N := by
  have hM := isMean_Iexp hA N
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e : (fun ξ : Fin N → α => |emp h ξ - A h|)
      = fun ξ => |∑ j, h (ξ j) - N * A h| / N := by
    funext ξ
    have e1 : emp h ξ - A h = (∑ j, h (ξ j) - N * A h) / N := by
      unfold emp
      field_simp
    rw [e1, abs_div, abs_of_pos hNr]
  rw [e, hM.div_const]
  have h1 := hM.abs_le_sqrt (fun ξ => ∑ j, h (ξ j) - N * A h)
  rw [Iexp_sq_dev hA h N] at h1
  have h2 : (N : ℝ) * A (fun x => (h x - A h) ^ 2) ≤ N := by
    have := mul_le_mul_of_nonneg_left (hA.var_le_one hh) hNr.le
    linarith
  calc Iexp A N (fun ξ => |∑ j, h (ξ j) - N * A h|) / N
      ≤ Real.sqrt N / N :=
        div_le_div_of_nonneg_right (h1.trans (Real.sqrt_le_sqrt h2)) hNr.le
    _ = 1 / Real.sqrt N := Real.sqrt_div_self'

end Coin13
