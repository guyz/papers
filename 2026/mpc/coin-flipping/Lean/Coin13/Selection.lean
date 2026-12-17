module
public import Coin13.SampleMean

@[expose] public section

/-! Removing advice about the best deviation by simulating a finite table. -/
namespace Coin13.Selection
open Finset
noncomputable section

variable {I Ω : Type*} [Fintype I] 

def totalError (μ : I → ℝ) (est : I → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, |est i ω - μ i|

theorem pointwise (μ : I → ℝ) (est : I → Ω → ℝ) (i : I) (ω : Ω) :
    |est i ω - μ i| ≤ totalError μ est ω :=
  single_le_sum (f := fun j => |est j ω - μ j|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem cost {A : (Ω → ℝ) → ℝ} (hA : IsMean A) (μ : I → ℝ) (est : I → Ω → ℝ) {t : ℝ}
    (h : ∀ i, A (fun ω => |est i ω - μ i|) ≤ t) :
    A (totalError μ est) ≤ Fintype.card I * t := by
  unfold totalError
  rw [hA.sum univ (fun i ω => |est i ω - μ i|)]
  simpa using (sum_le_sum (s := (univ : Finset I)) (g := fun _ => t) (fun i _ => h i))

/-- Simulation tape ω chooses the attack, which then uses fresh coins.
The two expectations here are precisely those of the selected algorithms. -/
theorem uniform {A : (Ω → ℝ) → ℝ} (hA : IsMean A) (μ : I → ℝ) (est : I → Ω → ℝ) (hi lo : Ω → I) {t e : ℝ}
    (h : ∀ i, A (fun ω => |est i ω - μ i|) ≤ t)
    (hhi : ∀ ω i, est i ω ≤ est (hi ω) ω)
    (hlo : ∀ ω i, est (lo ω) ω ≤ est i ω)
    (hup : A (fun ω => μ (hi ω)) ≤ 1/2 + e)
    (hdown : 1/2 - e ≤ A (fun ω => μ (lo ω))) (i : I) :
    |μ i - 1/2| ≤ e + 2 * Fintype.card I * t := by
  have hc := cost hA μ est h
  have h1 : A (fun _ : Ω => μ i) ≤
      A (fun ω => μ (hi ω) + 2 * totalError μ est ω) := by
    apply hA.mono
    intro ω
    have h2 := (abs_le.mp (pointwise μ est i ω)).1
    have h3 := (abs_le.mp (pointwise μ est (hi ω) ω)).2
    linarith only [h2,h3,hhi ω i]
  have h2 : A (fun ω => μ (lo ω) - 2 * totalError μ est ω) ≤
      A (fun _ : Ω => μ i) := by
    apply hA.mono
    intro ω
    have h3 := (abs_le.mp (pointwise μ est i ω)).2
    have h4 := (abs_le.mp (pointwise μ est (lo ω) ω)).1
    linarith only [h3,h4,hlo ω i]
  rw [hA.const, hA.add, hA.smul] at h1
  rw [hA.const, hA.sub, hA.smul] at h2
  exact abs_le.mpr ⟨by linarith only [hc,h2,hdown], by linarith only [hc,h1,hup]⟩

/-- A common simulation tape can contain one run of each of the M candidates.
N independent copies and two selected algorithms suffice, losing 2M/√N. -/
theorem pilot {A : (Ω → ℝ) → ℝ} (hA : IsMean A) {N : ℕ} (hN : 0 < N)
    (X : I → Ω → ℝ) (hX : ∀ i ω, |X i ω| ≤ 1) (hi lo : (Fin N → Ω) → I)
    (hhi : ∀ ξ i, emp (X i) ξ ≤ emp (X (hi ξ)) ξ)
    (hlo : ∀ ξ i, emp (X (lo ξ)) ξ ≤ emp (X i) ξ)
    {e : ℝ} (hup : Iexp A N (fun ξ => A (X (hi ξ))) ≤ 1/2 + e)
    (hdown : 1/2 - e ≤ Iexp A N (fun ξ => A (X (lo ξ)))) (i : I) :
    |A (X i) - 1/2| ≤ e + 2 * Fintype.card I * (1 / Real.sqrt N) :=
  uniform (isMean_Iexp hA N) (fun j => A (X j)) (fun j ξ => emp (X j) ξ) hi lo
    (fun j => Iexp_abs_emp_sub_le hA (hX j) hN) hhi hlo hup hdown i

/-- A uniformly random fixed-cutoff disagreement test suffices. -/
theorem agreement (δ : I → ℝ) (hδ : ∀ i, 0 ≤ δ i) (i : I) :
    δ i ≤ Fintype.card I * E δ := by
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hu := single_le_sum (s := univ) (f := δ) (fun j _ => hδ j) (mem_univ i)
  exact hu.trans_eq (by unfold E; field_simp)

end
end Coin13.Selection
