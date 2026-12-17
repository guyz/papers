module
public import Coin13.Scalar

@[expose] public section

/-! An executable rational grid for the signed fractional power.
The search inspects at most L+1 rational comparisons. -/
namespace Coin13.Grid

/-- An implementation using rational arithmetic alone. -/
def index (a b L : ℕ) (x : ℚ) : ℕ :=
  Nat.findGreatest (fun j => ((j:ℚ) / L)^b ≤ |x|^a) L

def evaluate (a b L : ℕ) (x : ℚ) : ℚ :=
  (if x < 0 then -1 else if x = 0 then 0 else 1) * (index a b L x / (L:ℚ))

noncomputable section

def level (p : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  (⌊|x|^(p-1) * L⌋₊:ℝ) / L

def rounded (p : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  Real.sign x * level p L x

theorem level_bounds (p : ℝ) {L : ℕ} (hL : 0 < L) (x : ℝ) :
    0 ≤ level p L x ∧ level p L x ≤ |x|^(p-1) ∧
    |x|^(p-1) ≤ level p L x + 1 / L := by
  have h : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold level
  refine ⟨by positivity, (div_le_iff₀ h).mpr (Nat.floor_le (by positivity)), ?_⟩
  rw [← add_div, le_div_iff₀ h]
  exact (Nat.lt_floor_add_one _).le

theorem bounds {p : ℝ} (hp : 1 ≤ p) {L : ℕ} (hL : 0 < L) (x : ℝ) (hx : |x| ≤ 1) :
    |rounded p L x| ≤ 1 ∧ |rounded p L x - phi p x| ≤ 1 / L := by
  obtain ⟨h0, h1, h2⟩ := level_bounds p hL x
  have hs := abs_sign_le_one x
  unfold rounded phi
  constructor
  · rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 hs).trans
      (h1.trans (Real.rpow_le_one (abs_nonneg _) hx (by linarith)))
  · rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr h1)]
    exact (mul_le_of_le_one_left (by linarith) hs).trans (by linarith)

theorem search {a b L : ℕ} (hb : 0 < b) (hL : 0 < L) (x : ℚ) (hx : |(x:ℝ)| ≤ 1) :
    index a b L x = ⌊|(x:ℝ)|^((a:ℝ)/b) * L⌋₊ := by
  have h : 0 < (L:ℝ) := by positivity
  let u := |(x:ℝ)|^((a:ℝ)/b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx (by positivity)
  have hpow : u^b = |(x:ℝ)|^a := by
    unfold u
    rw [← Real.rpow_mul_natCast (abs_nonneg _),
      div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0), Real.rpow_natCast]
  have ht (j : ℕ) : ((j:ℚ) / L)^b ≤ |x|^a ↔ j ≤ ⌊u * L⌋₊ := by
    rw [← Rat.cast_le (K:=ℝ), Rat.cast_pow, Rat.cast_pow, Rat.cast_abs, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, ← hpow, pow_le_pow_iff_left₀ (by positivity)
      hu hb.ne', div_le_iff₀ h, Nat.le_floor_iff (by positivity)]
  unfold index
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.floor_le_of_le (mul_le_of_le_one_left h.le hu'), ?_, ?_⟩
  · exact fun _ => (ht _).2 le_rfl
  · exact fun _ hj _ hprev => (not_le_of_gt hj) ((ht _).1 hprev)

/-- Rational inputs need no oracle for real powers. -/
theorem correct {a b L : ℕ} (hb : 0 < b) (hL : 0 < L) (x : ℚ) (hx : |(x:ℝ)| ≤ 1) :
    (evaluate a b L x : ℝ) = rounded (1 + (a:ℝ)/b) L x := by
  unfold evaluate rounded level
  rw [search hb hL x hx, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    add_sub_cancel_left]
  congr 1
  rcases lt_trichotomy x 0 with h | h | h
  · rw [ite_eq_left h, Real.sign_of_neg (by exact_mod_cast h : (x:ℝ) < 0)]
    norm_num
  · subst x; norm_num
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', Real.sign_of_pos (by exact_mod_cast h : 0 < (x:ℝ))]
    norm_num

end
end Coin13.Grid
