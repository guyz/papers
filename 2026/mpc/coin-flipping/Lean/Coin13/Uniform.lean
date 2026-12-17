module
public import Coin13.Selection

@[expose] public section

/-! Converting uniform random bits into a bounded-time index sampler.
The exceptional branch after the last trial has a fixed payoff in [0,1]. -/
namespace Coin13.Uniform
open Finset
noncomputable section

def average (M : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range M, f j) / M

def draw (M B : ℕ) (f : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | k+1 => average B (fun j => if j < M then f j else draw M B f z k)

theorem recurrence {M B : ℕ} (hM : 0 < M) (hB : M ≤ B)
    (f : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    draw M B f z (k+1) - average M f =
      (((B:ℝ)-M)/B) * (draw M B f z k - average M f) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le hM hB
  have hm : 0 < (M:ℝ) := by positivity
  let g := fun j => if j < M then f j else draw M B f z k
  have e : (∑ j ∈ range B, g j) =
      (∑ j ∈ range M, f j) + ((B:ℝ)-M)*draw M B f z k := by
    rw [← Nat.add_sub_of_le hB, sum_range_add]
    have e1 : ∑ j ∈ range M, g j = ∑ j ∈ range M, f j :=
      sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
    have e2 : ∑ j ∈ range (B-M), g (M+j) = ∑ _j ∈ range (B-M), draw M B f z k :=
      sum_congr rfl fun j _ => ite_eq_right (by omega : ¬M+j < M)
    rw [e1, e2, sum_const, card_range, nsmul_eq_mul, Nat.add_sub_of_le hB, Nat.cast_sub hB]
  change average B g - _ = _
  unfold average
  rw [e]
  field_simp
  ring

theorem capped {M B : ℕ} (hM : 0 < M) (hB : M ≤ B) (hB' : B ≤ 2*M)
    {f : ℕ → ℝ} (hf : ∀ j < M, 0 ≤ f j ∧ f j ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    |draw M B f z k - average M f| ≤ (1/2:ℝ)^k := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le hM hB
  have h1 : (M:ℝ) ≤ B := by exact_mod_cast hB
  have h2 : (B:ℝ) ≤ 2*M := by exact_mod_cast hB'
  induction k with
  | zero =>
    have h3 : 0 ≤ average M f :=
      div_nonneg (sum_nonneg fun i hi => (hf i (mem_range.mp hi)).1) (by positivity)
    have h4 : average M f ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (M:ℝ))).2
      have h := sum_le_sum (s:=range M) (g:=fun _ => (1:ℝ))
        (fun i hi => (hf i (mem_range.mp hi)).2)
      simpa using h
    rw [draw,pow_zero,abs_le]
    constructor <;> linarith
  | succ k ih =>
    rw [recurrence hM hB, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) hb.le),
      pow_succ']
    exact mul_le_mul ((div_le_iff₀ hb).2 (by linarith)) ih (abs_nonneg _) (by norm_num)

theorem bits {M : ℕ} (hM : 0 < M) :
    M ≤ 2^(Nat.log 2 M + 1) ∧ 2^(Nat.log 2 M + 1) ≤ 2*M :=
  ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le, by
    rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.pow_log_le_self _ hM.ne'⟩

/-- Bias against two implementations controls every ideal entry if the payoff
error of each implementation is bounded. -/
theorem transfer {I Ω : Type*} [Fintype I] {A : (Ω → ℝ) → ℝ}
    (hA : IsMean A) {N : ℕ} (hN : 0 < N)
    (X : I → Ω → ℝ) (hX : ∀ i ω, |X i ω| ≤ 1) (hi lo : (Fin N → Ω) → I)
    (hhi : ∀ ξ i, emp (X i) ξ ≤ emp (X (hi ξ)) ξ)
    (hlo : ∀ ξ i, emp (X (lo ξ)) ξ ≤ emp (X i) ξ)
    {e η : ℝ} (hup : Iexp A N (fun ξ => A (X (hi ξ))) ≤ 1/2 + e)
    (hdown : 1/2 - e ≤ Iexp A N (fun ξ => A (X (lo ξ))))
    (μ : I → ℝ) (hμ : ∀ i, |μ i - A (X i)| ≤ η) (i : I) :
    |μ i - 1/2| ≤ e + 2 * Fintype.card I * (1 / Real.sqrt N) + η := by
  rw [add_comm]
  exact le_trans (abs_sub_le _ (A (X i)) _) (add_le_add (hμ i)
    (Selection.pilot hA hN X hX hi lo hhi hlo hup hdown i))

end
end Coin13.Uniform
