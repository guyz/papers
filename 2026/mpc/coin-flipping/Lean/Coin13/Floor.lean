module
public import Coin13.EfficientGrid
public import Coin13.Grid

@[expose] public section

/-! Rational implementation of the signed floor used by the threshold attacks. -/
namespace Coin13.Grid

def below (a b : ℕ) (x y : ℚ) : Bool :=
  if x < 0 then decide (y ≤ 0 ∧ |x|^a ≤ |y|^b)
  else decide (y ≤ 0 ∨ |y|^b ≤ |x|^a)

def signedIndex (a b L : ℕ) (x : ℚ) : ℕ :=
  Nat.findGreatest (fun j => below a b x (((j:ℚ) - L)/L) = true) (2 * L)

def downward (a b L : ℕ) (x : ℚ) : ℚ :=
  ((signedIndex a b L x:ℚ) - L)/L

theorem comparison {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℚ) :
    below a b x y = true ↔ (y:ℝ) ≤ phi (1+(a:ℝ)/b) x := by
  let u := |(x:ℝ)|^((a:ℝ)/b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : u^b = |(x:ℝ)|^a := by
    unfold u
    rw [← Real.rpow_mul_natCast (abs_nonneg _),
      div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0), Real.rpow_natCast]
  unfold below phi
  rw [add_sub_cancel_left]
  by_cases h : x < 0
  · rw [ite_eq_left h, decide_eq_true_eq, Real.sign_of_neg (by exact_mod_cast h : (x:ℝ)<0),
        neg_one_mul, ← Rat.cast_le (K:=ℝ) (p:=y), Rat.cast_zero, ← Rat.cast_le (K:=ℝ),
        Rat.cast_pow, Rat.cast_abs, Rat.cast_pow, Rat.cast_abs, ← hh,
        pow_le_pow_iff_left₀ hu (abs_nonneg _) hb.ne']
    change (y:ℝ) ≤ 0 ∧ u ≤ |(y:ℝ)| ↔ (y:ℝ) ≤ -u
    constructor
    · rintro ⟨hy,h'⟩
      rw [abs_of_nonpos hy] at h'
      linarith
    · intro h'
      have hy : (y:ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hy]
      exact ⟨hy, by linarith⟩
  rw [ite_eq_right h, decide_eq_true_eq, ← Rat.cast_le (K:=ℝ) (p:=y), Rat.cast_zero,
      ← Rat.cast_le (K:=ℝ), Rat.cast_pow, Rat.cast_abs, Rat.cast_pow, Rat.cast_abs, ← hh,
      pow_le_pow_iff_left₀ (abs_nonneg _) hu hb.ne']
  have he : Real.sign (x:ℝ) * u = u := by
    rcases (not_lt.mp h).eq_or_lt with h0|h0
    · have hu' : u^b = 0 := by rw [hh, ← h0]; simp [ha.ne']
      rw [eq_zero_of_pow_eq_zero hu', mul_zero]
    · rw [Real.sign_of_pos (by exact_mod_cast h0 : 0 < (x:ℝ)), one_mul]
  change _ ↔ (y:ℝ) ≤ Real.sign (x:ℝ) * u
  rw [he, abs_le]
  constructor
  · rintro (h'|h')
    · exact h'.trans hu
    · exact h'.2
  · intro hy
    by_cases ht : (y:ℝ) ≤ 0
    · exact Or.inl ht
    exact Or.inr ⟨by linarith, hy⟩

theorem implements {a b L : ℕ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (x : ℚ) (hx : |(x:ℝ)| ≤ 1) :
    (downward a b L x : ℝ) = qfloor (1+(a:ℝ)/b) L x := by
  let p := 1+(a:ℝ)/b
  let t := phi p x
  let k := ⌊(L:ℝ)*t⌋
  have hl : (0:ℝ) < L := by positivity
  have hu : |t| ≤ 1 := abs_phi_le_one (show 1 ≤ p by unfold p; exact le_add_of_nonneg_right (by positivity)) hx
  have hlow : -(L:ℤ) ≤ k := by
    apply Int.le_floor.mpr
    push_cast
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hl.le
  have hhi : k ≤ (L:ℤ) := by
    apply Int.floor_le_iff.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hl.le]
  have ht (j : ℕ) : below a b x (((j:ℚ)-L)/L) = true ↔ (j:ℤ) - L ≤ k := by
    rw [comparison ha hb, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
        div_le_iff₀ hl, mul_comm, Int.le_floor]
    push_cast
    rfl
  have hi : signedIndex a b L x = (k+L).toNat := by
    apply Nat.findGreatest_eq_iff.mpr
    exact ⟨by omega,fun _ => (ht _).mpr (by omega),fun j hj _ h => by
      have := (ht j).mp h
      omega⟩
  have hi' : (signedIndex a b L x:ℤ) - L = k := by omega
  have hi'' : (signedIndex a b L x:ℝ) - L = (k:ℝ) := by exact_mod_cast hi'
  rw [downward, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, hi'']
  rfl

end Coin13.Grid
