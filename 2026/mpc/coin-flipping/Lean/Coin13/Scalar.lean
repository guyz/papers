module
public import Mathlib

@[expose] public section

/-!
# The scalar inequality behind the fractional moment bound

`phi p u = sgn(u) |u|^(p-1)` and the inequality
`|u + v|^p ≤ |u|^p + p φ(u) v + C |v|^p` of the paper (equation `scalar`).
-/

namespace Coin13

/-- `φ(u) = sgn(u) |u|^(p-1)`, with `φ(0) = 0`. -/
noncomputable def phi (p u : ℝ) : ℝ := Real.sign u * |u| ^ (p - 1)

/-- The scalar inequality `|u + v|^p ≤ |u|^p + p φ(u) v + C |v|^p` for all real `u`, `v`. -/
def ScalarIneq (p C : ℝ) : Prop :=
  ∀ u v : ℝ, |u + v| ^ p ≤ |u| ^ p + p * phi p u * v + C * |v| ^ p

theorem abs_sign_le_one (u : ℝ) : |Real.sign u| ≤ 1 := by
  rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num

theorem abs_phi_le_one {p u : ℝ} (hp : 1 ≤ p) (hu : |u| ≤ 1) : |phi p u| ≤ 1 := by
  unfold phi
  rw [abs_mul]
  have h1 : |(|u| ^ (p - 1))| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    exact Real.rpow_le_one (abs_nonneg u) hu (by linarith)
  calc |Real.sign u| * |(|u| ^ (p - 1))| ≤ 1 * 1 :=
        mul_le_mul (abs_sign_le_one u) h1 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `φ(u) = |u|^(p-2) u`, the form in which the derivative of `|u|^p` appears. -/
theorem phi_eq (p u : ℝ) : phi p u = |u| ^ (p - 2) * u := by
  unfold phi
  rcases lt_trichotomy u 0 with h | h | h
  · have hu : 0 < |u| := abs_pos.mpr h.ne
    rw [Real.sign_of_neg h, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hu, Real.rpow_one,
      abs_of_neg h]
    ring
  · subst h
    simp
  · have hu : 0 < |u| := abs_pos.mpr h.ne'
    rw [Real.sign_of_pos h, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hu, Real.rpow_one,
      abs_of_pos h]
    ring

/-! ### Hölder continuity of `φ` -/

theorem phi_of_nonneg {p x : ℝ} (hp : p ≠ 1) (hx : 0 ≤ x) : phi p x = x ^ (p - 1) := by
  unfold phi
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.sign_zero, zero_mul, Real.zero_rpow (sub_ne_zero.mpr hp)]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

theorem phi_neg (p x : ℝ) : phi p (-x) = -phi p x := by
  rw [phi_eq, phi_eq, abs_neg]
  ring

theorem phi_of_nonpos {p x : ℝ} (hp : p ≠ 1) (hx : x ≤ 0) : phi p x = -(-x) ^ (p - 1) := by
  have h := phi_neg p (-x)
  rw [neg_neg] at h
  rw [h, phi_of_nonneg hp (neg_nonneg.mpr hx)]

/-- Subadditivity of `x ↦ x^α`, `0 ≤ α ≤ 1`, as a Hölder bound on the half-line. -/
theorem abs_rpow_sub_rpow_le {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b a] at h
  have h1 : b ^ α ≤ a ^ α := Real.rpow_le_rpow hb hab hα0
  have h2 := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hab) hα0 hα1
  rw [add_sub_cancel] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

/-- Concavity of `x ↦ x^α`: `a^α + b^α ≤ 2^(1-α) (a+b)^α`. -/
theorem rpow_add_rpow_le {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ α + b ^ α ≤ 2 ^ (1 - α) * (a + b) ^ α := by
  have hc := (Real.concaveOn_rpow hα0 hα1).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul] at hc
  have e1 : (1 / 2 * a + 1 / 2 * b) = (a + b) / 2 := by ring
  rw [e1, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hc
  have h2pos : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have h2 : (2 : ℝ) ^ (1 - α) = 2 / 2 ^ α := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have e2 : 2 / 2 ^ α * (a + b) ^ α = 2 * ((a + b) ^ α / 2 ^ α) := by ring
  rw [h2, e2]
  linarith

/-- On a half-line `φ` is Hölder of order `p - 1` with constant one. -/
theorem holder_phi_same_sign {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {x y : ℝ}
    (hxy : 0 ≤ x * y) : |phi p x - phi p y| ≤ |x - y| ^ (p - 1) := by
  have hp : p ≠ 1 := hp1.ne'
  have hα0 : 0 ≤ p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  rcases mul_nonneg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [phi_of_nonneg hp hx, phi_of_nonneg hp hy]
    exact abs_rpow_sub_rpow_le hα0 hα1 hx hy
  · rw [phi_of_nonpos hp hx, phi_of_nonpos hp hy]
    have h := abs_rpow_sub_rpow_le hα0 hα1 (neg_nonneg.mpr hy) (neg_nonneg.mpr hx)
    have e1 : -(-x) ^ (p - 1) - -(-y) ^ (p - 1) = (-y) ^ (p - 1) - (-x) ^ (p - 1) := by ring
    have e2 : -y - -x = x - y := by ring
    rw [e1]
    rwa [e2] at h

/-- On the whole line `φ` is Hölder of order `p - 1` with constant `2^(2-p)`. -/
theorem holder_phi {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (x y : ℝ) :
    |phi p x - phi p y| ≤ 2 ^ (2 - p) * |x - y| ^ (p - 1) := by
  have hp : p ≠ 1 := hp1.ne'
  have hα0 : 0 ≤ p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ (2 - p) := Real.one_le_rpow (by norm_num) (by linarith)
  have hexp : (2 : ℝ) - p = 1 - (p - 1) := by ring
  have h0 : 0 ≤ |x - y| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have h := holder_phi_same_sign hp1 hp2 (mul_nonneg hx hy)
    nlinarith
  · rw [phi_of_nonneg hp hx, phi_of_nonpos hp hy]
    have h := rpow_add_rpow_le hα0 hα1 hx (neg_nonneg.mpr hy)
    have e1 : x ^ (p - 1) - -(-y) ^ (p - 1) = x ^ (p - 1) + (-y) ^ (p - 1) := by ring
    have e2 : |x - y| = x + -y := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [e1, e2, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx _)
      (Real.rpow_nonneg (neg_nonneg.mpr hy) _)), hexp]
    exact h
  · rw [phi_of_nonpos hp hx, phi_of_nonneg hp hy]
    have h := rpow_add_rpow_le hα0 hα1 (neg_nonneg.mpr hx) hy
    have e1 : -(-x) ^ (p - 1) - y ^ (p - 1) = -((-x) ^ (p - 1) + y ^ (p - 1)) := by ring
    have e2 : |x - y| = -x + y := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [e1, abs_neg, e2, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx) _)
      (Real.rpow_nonneg hy _)), hexp]
    exact h
  · have h := holder_phi_same_sign hp1 hp2 (mul_nonneg_of_nonpos_of_nonpos hx hy)
    nlinarith

/-! ### The scalar inequality -/

/-- If `φ` is Hölder with constant `C` along the segment from `u` to `u + v`, then
`|u + v|^p ≤ |u|^p + p φ(u) v + C |v|^p`.  This integrates
`p (φ(u + t v) - φ(u)) v` over `t ∈ [0,1]`, in the form of a monotonicity argument. -/
theorem scalar_of_segment {p C u v : ℝ} (hp1 : 1 < p)
    (hH : ∀ t : ℝ, 0 < t → t < 1 →
      |phi p (u + t * v) - phi p u| ≤ C * |t * v| ^ (p - 1)) :
    |u + v| ^ p ≤ |u| ^ p + p * phi p u * v + C * |v| ^ p := by
  have hp0 : 0 < p := by linarith
  let F : ℝ → ℝ := fun t =>
    |u + t * v| ^ p - |u| ^ p - p * phi p u * v * t - C * |v| ^ p * t ^ p
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt F
      (p * phi p (u + t * v) * v - p * phi p u * v - C * |v| ^ p * (p * t ^ (p - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => u + t * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add u
    have h2 := hasDerivAt_abs_rpow (u + t * v) hp1
    have h3 : HasDerivAt (fun t : ℝ => |u + t * v| ^ p)
        (p * |u + t * v| ^ (p - 2) * (u + t * v) * v) t := by simpa only [Function.comp_def] using h2.comp t h1
    have h4 : HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h5 : HasDerivAt (fun t : ℝ => p * phi p u * v * t) (p * phi p u * v) t := by
      simpa using (hasDerivAt_id t).const_mul (p * phi p u * v)
    have h6 := ((h3.sub_const (|u| ^ p)).sub h5).sub (h4.const_mul (C * |v| ^ p))
    have e : p * phi p (u + t * v) * v = p * |u + t * v| ^ (p - 2) * (u + t * v) * v := by
      rw [phi_eq]
      ring
    rw [e]
    exact h6
  have hcont : Continuous F := by
    have c1 : Continuous fun t : ℝ => |u + t * v| ^ p :=
      (Real.continuous_rpow_const hp0.le).comp
        (continuous_abs.comp (continuous_const.add (continuous_id.mul continuous_const)))
    have c2 : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const hp0.le
    exact ((c1.sub continuous_const).sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul c2)
  have hanti : AntitoneOn F (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht.1).deriv]
      have hh := hH t ht.1 ht.2
      have e1 : |t * v| ^ (p - 1) = t ^ (p - 1) * |v| ^ (p - 1) := by
        rw [abs_mul, abs_of_pos ht.1, Real.mul_rpow ht.1.le (abs_nonneg v)]
      have e2 : |v| ^ p = |v| ^ (p - 1) * |v| := by
        have h := Real.rpow_add' (abs_nonneg v) (show (p - 1) + 1 ≠ 0 by linarith)
        rw [Real.rpow_one, sub_add_cancel] at h
        exact h
      have h1 : (phi p (u + t * v) - phi p u) * v ≤ |phi p (u + t * v) - phi p u| * |v| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |phi p (u + t * v) - phi p u| * |v| ≤ C * |t * v| ^ (p - 1) * |v| :=
        mul_le_mul_of_nonneg_right hh (abs_nonneg v)
      rw [e1] at h2
      have h3 : p * ((phi p (u + t * v) - phi p u) * v)
          ≤ p * (C * (t ^ (p - 1) * |v| ^ (p - 1)) * |v|) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hp0.le
      rw [e2]
      linarith
  have h01 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hp0.ne']
  have hF1 : F 1 = |u + v| ^ p - |u| ^ p - p * phi p u * v - C * |v| ^ p := by simp [F]
  rw [hF0, hF1] at h01
  linarith

/-- **The scalar inequality with `C_p = 2^(2-p)`**, for every real `1 < p ≤ 2`
(equation `scalar` of the paper). -/
theorem scalarIneq_two_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ScalarIneq p (2 ^ (2 - p)) := by
  intro u v
  refine scalar_of_segment hp1 fun t _ _ => ?_
  have h := holder_phi hp1 hp2 (u + t * v) u
  rwa [add_sub_cancel_left] at h

/-- When `u` and `v` have the same sign the remainder is at most `|v|^p`. -/
theorem scalar_same_sign {p u v : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (huv : 0 ≤ u * v) :
    |u + v| ^ p ≤ |u| ^ p + p * phi p u * v + |v| ^ p := by
  have key := scalar_of_segment (C := 1) (u := u) (v := v) hp1 (by
    intro t ht0 _
    have h : 0 ≤ (u + t * v) * u := by
      nlinarith [mul_self_nonneg u, mul_nonneg ht0.le huv]
    have h' := holder_phi_same_sign hp1 hp2 h
    rwa [add_sub_cancel_left, ← one_mul (|t * v| ^ (p - 1))] at h')
  rwa [one_mul] at key

end Coin13
