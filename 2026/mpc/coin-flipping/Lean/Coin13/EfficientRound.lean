module
public import Coin13.EfficientGrid

@[expose] public section

/-!
# Exact evaluation of the rounded power for a rational exponent

The tests of the efficient adversary round `phi p u = sgn(u) |u|^(p-1)` down to the grid
`1 / Nq`.  Let `p - 1 = s / t` with natural numbers `s` and `t ≠ 0`.  For a rational argument
`u = c / M` the numerator `k` of the rounded value is determined by the integer comparisons
`k^t M^s ≤ Nq^t c^s < (k+1)^t M^s` (`qfloor_rat`), and for `u = -c / M` by
`k^t M^s < Nq^t c^s ≤ (k+1)^t M^s` (`qfloor_rat_neg`).  An evaluator therefore needs integer
arithmetic only.

* `qfloor_explicit`, `qfloor_explicit_neg`: the exponent `8/5`, with `t = 5` and `s = 3`.
* `qfloor_ratExp`, `qfloor_ratExp_neg`: a rational exponent `p > 1`, with `t` the
  denominator of `p` and `s` its numerator minus its denominator (`ratio_of_rat`).
-/

namespace Coin13

/-- For `u ≥ 0` and `(p - 1) t = s`, `(u^(p-1))^t = u^s`. -/
theorem phi_pow {p : ℝ} {s t : ℕ} (hp : p ≠ 1) (hst : (p - 1) * (t : ℝ) = (s : ℝ)) {u : ℝ}
    (hu : 0 ≤ u) : phi p u ^ t = u ^ s := by
  rw [phi_of_nonneg hp hu, ← Real.rpow_natCast (u ^ (p - 1)) t, ← Real.rpow_mul hu, hst,
    Real.rpow_natCast]

theorem phi_nonneg_of_nonneg {p : ℝ} (hp : p ≠ 1) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi p u := by
  rw [phi_of_nonneg hp hu]
  exact Real.rpow_nonneg hu _

theorem floor_eq_of_pow {y : ℝ} (hy : 0 ≤ y) {t : ℕ} (ht : t ≠ 0) {k : ℕ}
    (h1 : (k : ℝ) ^ t ≤ y ^ t) (h2 : y ^ t < ((k : ℝ) + 1) ^ t) : ⌊y⌋ = (k : ℤ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · by_contra hlt
    exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) hy ht))
  · by_contra hge
    exact absurd h2 (not_lt.mpr (pow_le_pow_left₀ (by positivity) (not_lt.mp hge) t))

theorem ceil_eq_of_pow {y : ℝ} (hy : 0 ≤ y) {t : ℕ} (ht : t ≠ 0) {k : ℕ}
    (h1 : (k : ℝ) ^ t < y ^ t) (h2 : y ^ t ≤ ((k : ℝ) + 1) ^ t) :
    ⌈y⌉ = ((k + 1 : ℕ) : ℤ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Int.ceil_eq_iff, Int.cast_natCast, Nat.cast_succ, add_sub_cancel_right]
  constructor
  · by_contra hle
    exact absurd h1 (not_lt.mpr (pow_le_pow_left₀ hy (not_lt.mp hle) t))
  · by_contra hgt
    exact absurd h2 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hgt) (by positivity) ht))

/-- The rounded power at a nonnegative argument. -/
theorem qfloor_of_nonneg {p : ℝ} {s t : ℕ} (hp : p ≠ 1) (ht : t ≠ 0)
    (hst : (p - 1) * (t : ℝ) = (s : ℝ)) {Nq : ℕ} {u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (h1 : (k : ℝ) ^ t ≤ (Nq : ℝ) ^ t * u ^ s)
    (h2 : (Nq : ℝ) ^ t * u ^ s < ((k : ℝ) + 1) ^ t) :
    qfloor p Nq u = (k : ℝ) / Nq := by
  have hy : ((Nq : ℝ) * phi p u) ^ t = (Nq : ℝ) ^ t * u ^ s := by
    rw [mul_pow, phi_pow hp hst hu]
  have hfl : ⌊(Nq : ℝ) * phi p u⌋ = (k : ℤ) :=
    floor_eq_of_pow (mul_nonneg (Nat.cast_nonneg Nq) (phi_nonneg_of_nonneg hp hu)) ht
      (by rw [hy]; exact h1) (by rw [hy]; exact h2)
  unfold qfloor
  rw [hfl, Int.cast_natCast]

/-- The rounded power at a nonpositive argument `-u`. -/
theorem qfloor_of_neg {p : ℝ} {s t : ℕ} (hp : p ≠ 1) (ht : t ≠ 0)
    (hst : (p - 1) * (t : ℝ) = (s : ℝ)) {Nq : ℕ} {u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (h1 : (k : ℝ) ^ t < (Nq : ℝ) ^ t * u ^ s)
    (h2 : (Nq : ℝ) ^ t * u ^ s ≤ ((k : ℝ) + 1) ^ t) :
    qfloor p Nq (-u) = -((k : ℝ) + 1) / Nq := by
  have hy : ((Nq : ℝ) * phi p u) ^ t = (Nq : ℝ) ^ t * u ^ s := by
    rw [mul_pow, phi_pow hp hst hu]
  have hce : ⌈(Nq : ℝ) * phi p u⌉ = ((k + 1 : ℕ) : ℤ) :=
    ceil_eq_of_pow (mul_nonneg (Nat.cast_nonneg Nq) (phi_nonneg_of_nonneg hp hu)) ht
      (by rw [hy]; exact h1) (by rw [hy]; exact h2)
  unfold qfloor
  rw [phi_neg, mul_neg, Int.floor_neg, hce, Int.cast_neg, Int.cast_natCast, Nat.cast_succ]

/-- **Integer criterion at `c / M`.**  With `p - 1 = s / t`, the numerator of the rounded
power is the natural number `k` with `k^t M^s ≤ Nq^t c^s < (k+1)^t M^s`. -/
theorem qfloor_rat {p : ℝ} {s t : ℕ} (hp : p ≠ 1) (ht : t ≠ 0)
    (hst : (p - 1) * (t : ℝ) = (s : ℝ)) {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ t * M ^ s ≤ Nq ^ t * c ^ s) (h2 : Nq ^ t * c ^ s < (k + 1) ^ t * M ^ s) :
    qfloor p Nq ((c : ℝ) / M) = (k : ℝ) / Nq := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMs : (0 : ℝ) < (M : ℝ) ^ s := pow_pos hM' s
  have e : (Nq : ℝ) ^ t * ((c : ℝ) / M) ^ s = (Nq : ℝ) ^ t * (c : ℝ) ^ s / (M : ℝ) ^ s := by
    rw [div_pow, mul_div_assoc]
  refine qfloor_of_nonneg hp ht hst (div_nonneg (Nat.cast_nonneg c) hM'.le) ?_ ?_
  · rw [e, le_div_iff₀ hMs]
    exact_mod_cast h1
  · rw [e, div_lt_iff₀ hMs]
    exact_mod_cast h2

/-- **Integer criterion at `-c / M`.**  With `p - 1 = s / t`, the rounded power is
`-(k+1) / Nq` for the natural number `k` with `k^t M^s < Nq^t c^s ≤ (k+1)^t M^s`. -/
theorem qfloor_rat_neg {p : ℝ} {s t : ℕ} (hp : p ≠ 1) (ht : t ≠ 0)
    (hst : (p - 1) * (t : ℝ) = (s : ℝ)) {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ t * M ^ s < Nq ^ t * c ^ s) (h2 : Nq ^ t * c ^ s ≤ (k + 1) ^ t * M ^ s) :
    qfloor p Nq (-((c : ℝ) / M)) = -((k : ℝ) + 1) / Nq := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMs : (0 : ℝ) < (M : ℝ) ^ s := pow_pos hM' s
  have e : (Nq : ℝ) ^ t * ((c : ℝ) / M) ^ s = (Nq : ℝ) ^ t * (c : ℝ) ^ s / (M : ℝ) ^ s := by
    rw [div_pow, mul_div_assoc]
  refine qfloor_of_neg hp ht hst (div_nonneg (Nat.cast_nonneg c) hM'.le) ?_ ?_
  · rw [e, lt_div_iff₀ hMs]
    exact_mod_cast h1
  · rw [e, div_le_iff₀ hMs]
    exact_mod_cast h2

/-! ### The exponent `8/5` of the explicit rate -/

theorem ratio_explicit : ((8 : ℝ) / 5 - 1) * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num

/-- The rounded power of the explicit rate at `c / M`:
`k^5 M^3 ≤ Nq^5 c^3 < (k+1)^5 M^3`. -/
theorem qfloor_explicit {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ 5 * M ^ 3 ≤ Nq ^ 5 * c ^ 3) (h2 : Nq ^ 5 * c ^ 3 < (k + 1) ^ 5 * M ^ 3) :
    qfloor (8 / 5) Nq ((c : ℝ) / M) = (k : ℝ) / Nq :=
  qfloor_rat (by norm_num) (by norm_num) ratio_explicit hM h1 h2

/-- The rounded power of the explicit rate at `-c / M`:
`k^5 M^3 < Nq^5 c^3 ≤ (k+1)^5 M^3`. -/
theorem qfloor_explicit_neg {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ 5 * M ^ 3 < Nq ^ 5 * c ^ 3) (h2 : Nq ^ 5 * c ^ 3 ≤ (k + 1) ^ 5 * M ^ 3) :
    qfloor (8 / 5) Nq (-((c : ℝ) / M)) = -((k : ℝ) + 1) / Nq :=
  qfloor_rat_neg (by norm_num) (by norm_num) ratio_explicit hM h1 h2

/-! ### A rational exponent above one -/

/-- For a rational `p > 1`, `p - 1 = (num p - den p) / den p`. -/
theorem ratio_of_rat {p : ℚ} (hp : 1 < p) :
    ((p : ℝ) - 1) * ((p.den : ℕ) : ℝ) = (((p.num - p.den).toNat : ℕ) : ℝ) := by
  have hden : (0 : ℚ) < p.den := by exact_mod_cast p.den_pos
  have h1 : (p.den : ℚ) < p.num := by
    have h := Rat.num_div_den p
    rw [← h] at hp
    exact (one_lt_div hden).mp hp
  have h2 : (p.den : ℤ) < p.num := by exact_mod_cast h1
  have h3 : ((p.num - p.den).toNat : ℤ) = p.num - p.den := Int.toNat_of_nonneg (by omega)
  have h4 : (((p.num - p.den).toNat : ℕ) : ℝ) = (p.num : ℝ) - (p.den : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h3
    simpa using this
  have hd : ((p.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_ne_zero
  rw [h4, Rat.cast_def]
  field_simp

/-- The rounded power for a rational exponent `p > 1` at `c / M`, with `t = den p` and
`s = num p - den p`. -/
theorem qfloor_ratExp {p : ℚ} (hp : 1 < p) {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ p.den * M ^ (p.num - p.den).toNat ≤ Nq ^ p.den * c ^ (p.num - p.den).toNat)
    (h2 : Nq ^ p.den * c ^ (p.num - p.den).toNat
      < (k + 1) ^ p.den * M ^ (p.num - p.den).toNat) :
    qfloor (p : ℝ) Nq ((c : ℝ) / M) = (k : ℝ) / Nq :=
  qfloor_rat (show (1 : ℝ) < p by exact_mod_cast hp).ne' p.den_ne_zero (ratio_of_rat hp) hM
    h1 h2

/-- The rounded power for a rational exponent `p > 1` at `-c / M`. -/
theorem qfloor_ratExp_neg {p : ℚ} (hp : 1 < p) {Nq c M : ℕ} (hM : 0 < M) {k : ℕ}
    (h1 : k ^ p.den * M ^ (p.num - p.den).toNat < Nq ^ p.den * c ^ (p.num - p.den).toNat)
    (h2 : Nq ^ p.den * c ^ (p.num - p.den).toNat
      ≤ (k + 1) ^ p.den * M ^ (p.num - p.den).toNat) :
    qfloor (p : ℝ) Nq (-((c : ℝ) / M)) = -((k : ℝ) + 1) / Nq :=
  qfloor_rat_neg (show (1 : ℝ) < p by exact_mod_cast hp).ne' p.den_ne_zero (ratio_of_rat hp)
    hM h1 h2

end Coin13
