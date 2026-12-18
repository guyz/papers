import Mathlib

/-! Algebraic and quantitative lemmas for the nine-output example. -/
namespace SamplingGap

/-- The coefficient of the old basis vector cancels. -/
theorem split (q : ℝ) (h : 0 < q) (hb : q ≤ 1/4) :
    -2 * (q/(1-q)) + (1-q/(1-q)) * (2*q/(1-2*q)) = 0 := by
  have h₁ : 1-q ≠ 0 := by linarith
  have h₂ : 1-2*q ≠ 0 := by linarith
  field_simp
  ring

theorem masses (q : ℝ) (hb : q ≤ 1/4) :
    let p := q/(1-q)
    let r := 2*q/(1-2*q)
    let w := (1-q)^2
    w*p*(1-p) = q*(1-2*q) ∧ w*p*p = q^2 ∧
    w*(1-p)*p*(1-r) = q*(1-4*q) ∧ w*(1-p)*p*r = 2*q^2 ∧
    w*(1-p)^2 = (1-2*q)^2 := by
  have h₁ : 1-q ≠ 0 := by linarith
  have h₂ : 1-2*q ≠ 0 := by linarith
  have h₃ : 1-q*2 ≠ 0 := by linarith
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A single term of the one-coordinate potential inequality. -/
theorem charge (a b l : ℝ) (ha : 0 ≤ a) :
    a*b ≤ a*l + a*max (b-l) 0 := by
  have ht := mul_le_mul_of_nonneg_left (le_max_left (b-l) (0 : ℝ)) ha
  linarith

/-- Iterate a one-step bound for the expected product potential. -/
theorem iterate_bound (V : ℕ → ℝ) (δ : ℝ) (_hd : 0 ≤ δ)
    (h0 : V 0 = 0) (hstep : ∀ t, V (t+1) ≤ 5*V t+δ) (t : ℕ) :
    V t ≤ ((5:ℝ)^t-1)*δ/4 := by
  induction t with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ]
    linarith [hstep n]

/-- The off-axis probability minus the discrepancy that can occur at finished leaves. -/
theorem tail_bound (V : ℕ → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (h0 : V 0 = 0) (step : ∀ t, V (t+1) ≤ 5*V t+δ)
    (p : ℕ → ℝ) (off : ∀ t, 1/2 - δ ≤ p t + V t + δ) (t : ℕ) :
    1/2 - 2*δ - ((5:ℝ)^t-1)*δ/4 ≤ p t := by
  linarith [iterate_bound V δ hd h0 step t, off t]

theorem no_exact (V p : ℕ → ℝ) (h0 : V 0 = 0)
    (step : ∀ t, V (t+1) ≤ 5*V t)
    (off : ∀ t, 1/2 ≤ p t + V t)
    (stop : Filter.Tendsto p Filter.atTop (nhds 0)) : False := by
  have h := stop.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n, hn⟩ := h.exists
  have hh := iterate_bound V 0 le_rfl h0 (by simpa using step) n
  change p n < 1/2 at hn
  linarith [off n]

end SamplingGap

#print axioms SamplingGap.split
#print axioms SamplingGap.masses
#print axioms SamplingGap.charge
#print axioms SamplingGap.iterate_bound
#print axioms SamplingGap.tail_bound
#print axioms SamplingGap.no_exact
