import Potential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Expected p-norm for the successive binary span sampler. We keep
    every array on the ambient group, with one entry per point. -/
namespace Binary
noncomputable section
open Finset Real
open scoped Classical
set_option maxHeartbeats 1200000

variable {G : Type} [Fintype G] [AddCommGroup G]

def mean (f : G → ℝ) := (Fintype.card G : ℝ)⁻¹ * ∑ x, f x
def pair (v : G) (f : G → ℝ) (x : G) := f x + f (x+v)
def grow (S : Finset G) (v : G) := S ∪ S.image (· + v)
def pot (p : ℕ) (f : G → ℝ) := mean fun x => exp (p * f x)
def size (p : ℕ) (f : G → ℝ) := (mean fun x => f x ^ p) ^ ((p:ℝ)⁻¹)

-- Each step draws one vector uniformly outside the current span.
def draw (p : ℕ) : ℕ → Finset G → (G → ℝ) → ℝ
  | 0, _, f => size p f
  | r+1, S, f =>
    ((univ \ S).card : ℝ)⁻¹ *
      ∑ v ∈ univ \ S, draw p r (grow S v) (pair v f)

theorem pos_pot (p : ℕ) (f : G → ℝ) : 0 < pot p f := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  exact mul_pos (inv_pos.mpr hc) (sum_pos (fun i _ => exp_pos _) univ_nonempty)

theorem pair_mean (v : G) (f : G → ℝ) : mean (pair v f) = 2 * mean f := by
  have h : ∑ x, f (x+v) = ∑ x, f x :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ (fun x => rfl)
  simp only [mean,pair,sum_add_distrib,h]
  ring

omit [Fintype G] in
theorem invariant_step (hd : ∀ a : G, a+a = 0) (S : Finset G) (v : G) (f : G → ℝ)
    (hf : ∀ u ∈ S, ∀ x, f (x+u) = f x) :
    ∀ u ∈ grow S v, ∀ x, pair v f (x+u) = pair v f x := by
  intro u hu x
  rcases mem_union.mp hu with h|h
  · unfold pair
    rw [hf u h x,add_right_comm x u v,hf u h (x+v)]
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    unfold pair
    rw [← add_assoc,add_assoc (x+a) v v,hd,add_zero,hf a ha x,
        add_right_comm x a v,hf a ha (x+v),add_comm]

theorem norm_le_log (p : ℕ) (hp : 1 ≤ p) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (mass : mean f = 1) :
    (p:ℝ) * size p f ≤ log (pot p f) := by
  have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  let w : G → ℝ := fun _ => (Fintype.card G : ℝ)⁻¹
  have hw : ∀ i, 0 ≤ w i := fun _ => (inv_pos.mpr c).le
  have hs : ∑ i, w i = 1 := by
    unfold w
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ c.ne']
  have h := Real.pow_arith_mean_le_arith_mean_pow univ w f
    (fun i _ => hw i) hs (fun i _ => hf i) p
  simp only [w,← mul_sum] at h
  unfold mean at mass
  rw [mass,one_pow] at h
  have hm : 1 ≤ mean (fun i => f i ^ p) := h
  have hn : 1 ≤ size p f := by
    unfold size
    exact Real.one_le_rpow hm (by positivity)
  have he : ∑ i, w i * (f i)^p = (size p f)^p := by
    unfold size
    rw [Real.rpow_inv_natCast_pow (by linarith : 0 ≤ mean (fun i => f i ^ p)) (by omega)]
    simp only [w,← mul_sum,mean]
  have t := Potential.norm_to_log w f hw hs hf _ hn p he
  simpa only [w,← mul_sum,mean,pot] using t

theorem sum_pairs (p : ℕ) (f : G → ℝ) :
    ∑ v, pot p (pair v f) = (Fintype.card G : ℝ) * (pot p f)^2 := by
  have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  let g : G → ℝ := fun x => exp ((p:ℝ) * f x)
  have hall : (∑ v, ∑ x, g x * g (x+v)) = (∑ x, g x)^2 := by
    rw [sum_comm,sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    exact congrArg (g x * ·) (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun v => rfl))
  unfold pot mean pair
  simp only [mul_add,exp_add,← mul_sum]
  unfold g at hall
  rw [hall]
  field_simp

theorem diagonal (p : ℕ) (f : G → ℝ) (v : G) (h : ∀ x, f (x+v) = f x) :
    (pot p f)^2 ≤ pot p (pair v f) := by
  have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have b := Real.pow_arith_mean_le_arith_mean_pow univ
    (fun _ => (Fintype.card G : ℝ)⁻¹) (fun x => exp ((p:ℝ)*f x))
    (fun _ _ => by positivity)
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ c.ne'])
    (fun _ _ => (exp_pos _).le) 2
  simpa only [← mul_sum,pot,mean,pair,h,mul_add,exp_add,sq] using b

theorem log_step (p : ℕ) (S : Finset G) (f : G → ℝ)
    (hi : ∀ v ∈ S, ∀ x, f (x+v) = f x) :
    (∑ v ∈ univ \ S, log (pot p (pair v f))) ≤
      ((univ \ S).card : ℝ) * (2 * log (pot p f)) := by
  let g : G → ℝ := fun v => pot p (pair v f)
  let a := (pot p f)^2
  have ha : 0 < a := pow_pos (pos_pot p f) _
  have sub : S ⊆ univ := subset_univ _
  have hin : (S.card : ℝ)*a ≤ ∑ v ∈ S, g v := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := S) fun v hv => diagonal p f v (hi v hv))
  have hout : (∑ v ∈ univ \ S, g v) ≤ ((univ \ S).card : ℝ)*a := by
    have h := sum_sdiff (f := g) sub
    have htot : ∑ v, g v = (Fintype.card G : ℝ)*a := sum_pairs p f
    rw [htot] at h
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),card_univ]
    linarith
  have pt (v : G) : log (g v) ≤ 2 * log (pot p f) + (g v * a⁻¹ - 1) := by
    have hg : 0 < g v := pos_pot _ _
    have e := log_le_sub_one_of_pos (div_pos hg ha)
    rw [log_div hg.ne' ha.ne', div_eq_mul_inv] at e
    have la : log a = 2 * log (pot p f) := by unfold a; rw [log_pow]; norm_num
    linarith
  apply (sum_le_sum (s := univ \ S) fun v _ => pt v).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one]
  have h := mul_le_mul_of_nonneg_right hout (inv_pos.mpr ha).le
  rw [mul_assoc, mul_inv_cancel₀ ha.ne',mul_one] at h
  linarith
/-- The weighted potential inequality, including the terminal p-norm.
    The state consists of a finite span S and the coset sums f. -/
theorem run_bound (p : ℕ) (hp : 1 ≤ p) (hd : ∀ a : G, a+a = 0) (r : ℕ)
    (S : Finset G) (f : G → ℝ)
    (cap : S.card * 2^r ≤ Fintype.card G)
    (hf : ∀ x, 0 ≤ f x) (hi : ∀ u ∈ S, ∀ x, f (x+u) = f x)
    (hm : (2:ℝ)^r * mean f = 1) :
    (p:ℝ) * draw p r S f ≤ (2:ℝ)^r * log (pot p f) := by
  induction r generalizing S f with
  | zero =>
    simp only [pow_zero,one_mul] at hm
    simpa only [draw,pow_zero,one_mul] using norm_le_log p hp f hf hm
  | succ r ih =>
    let A := univ \ S
    have ca : 0 < (A.card : ℝ) := by
      have h2 : 2 ≤ (2:ℕ)^(r+1) := by
        simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℕ) by decide) (show 1 ≤ r+1 by omega)
      have ht := (Nat.mul_le_mul_left S.card h2).trans cap
      have c := Fintype.card_pos (α := G)
      unfold A
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      exact_mod_cast (show 0 < Fintype.card G - S.card by omega)
    have step (v : G) : (p:ℝ) * draw p r (grow S v) (pair v f) ≤
        2^r * log (pot p (pair v f)) := by
      apply ih
      · have e : (grow S v).card ≤ S.card * 2 := by
          refine (card_union_le _ _).trans ?_
          rw [Nat.mul_two]
          exact Nat.add_le_add_left card_image_le _
        apply (Nat.mul_le_mul_right _ e).trans
        rw [mul_assoc,← pow_succ']
        exact cap
      · intro x
        exact add_nonneg (hf x) (hf _)
      · exact invariant_step hd S v f hi
      · rw [pair_mean,← mul_assoc,← pow_succ]
        exact hm
    rw [draw, mul_left_comm, mul_sum]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => step v) (inv_pos.mpr ca).le).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (log_step p S f hi) (by positivity : (0:ℝ) ≤ 2^r))
      (inv_pos.mpr ca).le).trans
    change (A.card : ℝ)⁻¹ * (2^r * ((A.card : ℝ) * _)) ≤ _
    rw [mul_left_comm, inv_mul_cancel_left₀ ca.ne',pow_succ]
    exact le_of_eq (mul_assoc _ _ _).symm

end
end Binary
