module
public import Strong23.Dimensions
public import Strong23.Shifts
public import Strong23.Span
public import Strong23.Family
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A quantitative counterexample to any proposed polynomial-size conversion. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype Filter

theorem powerThreshold (C k : ℕ) : ∃ M : ℕ, ∀ m ≥ M, C * m^k < 2^m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)).const_mul
    (C : ℝ)
  rw [mul_zero] at h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  refine ⟨M, fun m hm => ?_⟩
  have h' : (C : ℝ) * ((m : ℝ)^k / 2^m) < 1 := hM m hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h'
  exact_mod_cast h'

theorem growth (C k B D : ℕ) (hD : 0 < D) : ∃ N, ∀ n ≥ N, ∀ s ≤ B*n,
    C * (s + 1)^k < 2^(n / D) := by
  obtain ⟨M,hM⟩ := powerThreshold (C * (B * (D * 2) + 1)^k) k
  refine ⟨(M+1)*D, fun n hn s hs => ?_⟩
  have h₀ := (Nat.le_div_iff_mul_le hD).mpr hn
  have en : n ≤ D * 2 * (n / D) := by
    rw [mul_assoc]
    exact le_trans (Nat.lt_mul_div_succ n hD).le (Nat.mul_le_mul_left D (by omega))
  have bound : s + 1 ≤ (B * (D * 2) + 1) * (n / D) := by
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add (hs.trans (Nat.mul_le_mul_left B en)) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.pow_le_pow_left bound k))
  rw [mul_pow, ← mul_assoc]
  exact hM _ (by omega)

/-- For any proposed polynomial and player threshold, one policy works for all
input and output fields. The cost per secret exceeds the polynomial evaluated
at the actual number of rows of the input span program. -/
theorem noPolynomialConversion (C k m : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (A : Set P → Prop), m ≤ card P ∧ Separates P A ∧
      ∀ (K : Type) [Field K] [Fintype K],
      ∃ d : Ordinary P K (fun E => ¬A E),
        Private A d.dist ∧ Recovers A d.dist ∧
        d.msp.size = d.size ∧ d.msp.size ≤ leafFactor * card P ∧
        ∀ (F S : Type) [Field F] [Fintype S] [Nonempty S] (I : P → Type)
          [∀ p, Fintype (I p)] (out : Distribution S F I),
          Private A out → Products A out →
          C * (d.msp.size + 1)^k * card S < ∑ p, card (I p) := by
  obtain ⟨N,hN⟩ := growth C k leafFactor rateDen rateDen_pos
  obtain ⟨P, fP, A, hn, proof⟩ := exponentialSeparation (max m N)
  obtain ⟨hm,h⟩ := max_le_iff.mp hn
  refine ⟨P, fP, A, hm, proof, ?_⟩
  intro K _ _
  obtain ⟨d,hd,hp,hr⟩ := proof.ordinaryPMF K
  refine ⟨d,hp,hr,d.msp_size,d.msp_size.trans_le hd,?_⟩
  intro F S _ _ _ I _ out priv mul
  have bound := hN _ h _ (d.msp_size.trans_le hd)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bound Fintype.card_pos)
    (proof.lower F S I out priv mul)

end Strong23
