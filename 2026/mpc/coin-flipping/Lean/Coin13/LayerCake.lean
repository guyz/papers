module
public import Coin13.Prob

@[expose] public section

/-!
# Randomized stops as mixtures of deterministic stops

A family of nonnegative weights `w s` with total mass at most one is the conditional law of
a randomized stop.  Drawing a uniform threshold `u ∈ (0,1]` and stopping when the cumulative
weight first reaches `u` realizes it as a mixture of deterministic stops.  Hence a bound
that holds for every threshold event holds for the weights.
-/

namespace Coin13

open Finset MeasureTheory

theorem integral_Ioc_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ u in Set.Ioc (0 : ℝ) 1, (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) u = b - a := by
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb), Real.volume_real_Ioc_of_le hab]

/-- **Threshold averaging.**  If the bound `κ` holds for the crossing events of every
threshold `u ∈ (0,1]`, it holds for the weights themselves. -/
theorem layer_cake {Ω : Type*} [Fintype Ω] (r : ℕ) (c w : ℕ → Ω → ℝ) (κ : ℝ)
    (hw0 : ∀ s ω, 0 ≤ w s ω) (hw1 : ∀ ω, ∑ s ∈ range r, w s ω ≤ 1)
    (hκ : ∀ u : ℝ, 0 < u → u ≤ 1 →
      |E (fun ω => ∑ s ∈ range r, c s ω *
        (if ∑ j ∈ range s, w j ω < u ∧ u ≤ ∑ j ∈ range (s + 1), w j ω then 1 else 0))| ≤ κ) :
    |E (fun ω => ∑ s ∈ range r, c s ω * w s ω)| ≤ κ := by
  let ind : ℕ → Ω → ℝ → ℝ := fun s ω =>
    (Set.Ioc (∑ j ∈ range s, w j ω) (∑ j ∈ range (s + 1), w j ω)).indicator (fun _ => (1 : ℝ))
  have hind_int : ∀ s ω, Integrable (ind s ω) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun s ω => (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hind_val : ∀ s ω, s < r → ∫ u in Set.Ioc (0 : ℝ) 1, ind s ω u = w s ω := by
    intro s ω hs
    have h0 : 0 ≤ ∑ j ∈ range s, w j ω := Finset.sum_nonneg fun j _ => hw0 j ω
    have h1 : ∑ j ∈ range (s + 1), w j ω ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
        (fun j _ _ => hw0 j ω)).trans (hw1 ω)
    have h2 : ∑ j ∈ range s, w j ω ≤ ∑ j ∈ range (s + 1), w j ω := by
      rw [Finset.sum_range_succ]
      linarith [hw0 s ω]
    show ∫ u in Set.Ioc (0 : ℝ) 1, (Set.Ioc (∑ j ∈ range s, w j ω)
      (∑ j ∈ range (s + 1), w j ω)).indicator (fun _ => (1 : ℝ)) u = w s ω
    rw [integral_Ioc_indicator h0 h2 h1, Finset.sum_range_succ]
    ring
  let F : ℝ → ℝ := fun u => E (fun ω => ∑ s ∈ range r, c s ω * ind s ω u)
  have hF : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖F u‖ ≤ κ := by
    intro u hu
    have h := hκ u hu.1 hu.2
    have e : F u = E (fun ω => ∑ s ∈ range r, c s ω *
        (if ∑ j ∈ range s, w j ω < u ∧ u ≤ ∑ j ∈ range (s + 1), w j ω then 1 else 0)) := by
      refine E_congr fun ω => Finset.sum_congr rfl fun s _ => ?_
      show c s ω * (Set.Ioc (∑ j ∈ range s, w j ω)
        (∑ j ∈ range (s + 1), w j ω)).indicator (fun _ => (1 : ℝ)) u = _
      rw [Set.indicator_apply]
      simp only [Set.mem_Ioc]
    rw [Real.norm_eq_abs, e]
    exact h
  have hint : ∫ u in Set.Ioc (0 : ℝ) 1, F u = E (fun ω => ∑ s ∈ range r, c s ω * w s ω) := by
    show ∫ u in Set.Ioc (0 : ℝ) 1,
        (∑ ω, ∑ s ∈ range r, c s ω * ind s ω u) / (Fintype.card Ω : ℝ)
      = (∑ ω, ∑ s ∈ range r, c s ω * w s ω) / (Fintype.card Ω : ℝ)
    rw [integral_div, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [integral_const_mul, hind_val s ω (Finset.mem_range.mp hs)]
      · intro s _
        exact (hind_int s ω).const_mul (c s ω)
    · intro ω _
      exact integrable_finsetSum _ fun s _ => (hind_int s ω).const_mul (c s ω)
  have hμ : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  have key := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    (ae_restrict_of_forall_mem measurableSet_Ioc hF)
  rw [hμ, mul_one, hint, Real.norm_eq_abs] at key
  exact key

end Coin13
