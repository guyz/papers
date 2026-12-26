import Binary

/-! The finite upper bound for the sequential binary distribution. -/
namespace Threshold
noncomputable section
open Finset Real Binary
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 600

variable {G : Type} [Fintype G]

theorem second_moment (a : G → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hh : ∑ i, a i ^ 128 ≤ ∑ i, a i) : ∑ i, a i ^ 2 ≤ ∑ i, a i := by
  have pt (i : G) : 127 * a i ^ 2 ≤ 126 * a i + a i ^ 128 := by
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ a i - 1 by linarith [ha i]) 127
    rw [show 1+(a i-1) = a i by ring] at b
    norm_num only [Nat.cast_ofNat] at b
    have c := mul_le_mul_of_nonneg_left b (ha i)
    rw [← pow_succ',show (127:ℕ)+1=128 by rfl] at c
    linarith
  have s := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at s
  linarith

theorem cap (a : G → ℝ) (hh : ∑ i, a i ^ 128 ≤ (2:ℝ)^256) (i : G) :
    a i ≤ 4 := by
  have h : a i ^ 128 ≤ ∑ i, a i ^ 128 :=
    single_le_sum (f := fun j => a j ^ 128) (fun j _ => by positivity) (mem_univ i)
  by_cases u : 0 ≤ a i
  · apply le_of_pow_le_pow_left₀ (by decide : (128:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans (hh.trans (by norm_num))
  · linarith

theorem exp_small (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/16) :
    exp x ≤ 1 + x + 8/15*x^2 := by
  have h := exp_bound' hx (by linarith) (show 0 < (3:ℕ) by decide)
  norm_num [sum_range_succ, Nat.factorial] at h
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg x)]

variable [AddCommGroup G]

-- Here a(x) = 2^256 P(x), so 128 times the initial load is a(x)/64.
theorem scaled (card : Fintype.card G = 2^512) (hd : ∀ x : G, x+x = 0)
    (a : G → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hs : ∑ x, a x = (2:ℝ)^256) (hh : ∑ x, a x ^ 128 ≤ (2:ℝ)^256) :
    draw 128 269 {0} (fun x => 1/8192 * a x) - 1 ≤ 1/120 := by
  let f (x : G) := (1:ℝ)/8192 * a x
  have h2 := (second_moment a ha (hh.trans hs.ge)).trans hs.le
  have pt (x : G) : exp ((128:ℕ)*f x) ≤
      1 + (1:ℝ)/64 * a x + (8/15/4096) * (a x)^2 := by
    have he : (↑(128:ℕ):ℝ)*f x = (1:ℝ)/64 * a x := by unfold f; norm_num; ring
    rw [he]
    have hl := exp_small ((1:ℝ)/64*a x) (by linarith [ha x]) (by linarith [cap a hh x])
    linarith
  have sump := sum_le_sum (s := univ) fun x _ => pt x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,card,hs] at sump
  have hpot : (2:ℝ)^269 * log (pot 128 f) ≤ 128*(1+1/120 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (pos_pot 128 f))
      (by positivity : (0:ℝ) ≤ 2^269)).trans
    unfold pot mean
    rw [card]
    norm_num only [Nat.cast_pow,Nat.cast_ofNat] at sump ⊢
    linarith only [sump,h2]
  have hb : ({0} : Finset G).card * 2^269 ≤ Fintype.card G := by rw [card]; norm_num
  have hm : (2:ℝ)^269 * mean f = 1 := by
    unfold mean f
    rw [← mul_sum,hs,card]
    norm_num
  have h := (run_bound 128 (by decide) hd 269 {0} f hb
    (fun x => mul_nonneg (by norm_num) (ha x)) (by simp) hm).trans hpot
  norm_num only [Nat.cast_ofNat] at h
  change draw 128 269 {0} f - 1 ≤ 1/120
  linarith

/-- Order-128 entropy at least 256 bits expressed without logarithms.
    The draw starts with span {0} and weights 2^243 P. -/
theorem at243 (card : Fintype.card G = 2^512) (hd : ∀ x : G, x+x = 0)
    (P : G → ℝ) (hp : ∀ x, 0 ≤ P x)
    (hs : ∑ x, P x = 1) (hh : ∑ x, P x ^ 128 ≤ 1/(2:ℝ)^(127*256 : ℕ)) :
    draw 128 269 {0} (fun x => (2:ℝ)^243 * P x) - 1 ≤ 1/120 := by
  let a : G → ℝ := fun x => (2:ℝ)^256 * P x
  have hsum : ∑ x, a x = (2:ℝ)^256 := by unfold a; rw [← mul_sum,hs,mul_one]
  have hm : ∑ x, a x ^ 128 ≤ (2:ℝ)^256 := by
    unfold a
    simp only [mul_pow,← mul_sum]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((2:ℝ)^256)^128)).trans
    rw [← pow_mul,show 256*128 = 256+127*256 by rfl,pow_add,mul_assoc,
      mul_one_div_cancel (by positivity),mul_one]
  have he : (fun x => (2:ℝ)^243 * P x) = fun x => (1:ℝ)/8192 * a x := by
    funext x
    unfold a
    rw [← mul_assoc]
    norm_num
  rw [he]
  exact scaled card hd a (fun x => mul_nonneg (by positivity) (hp x)) hsum hm

end
end Threshold
