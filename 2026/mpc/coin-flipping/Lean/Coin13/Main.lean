module
public import Coin13.Protocol

@[expose] public section

/-!
# The lower bound for protocols (Lemma `paths` of the paper)

The capped-product inequality for a secure protocol with at least `2m + 3` parties, and
the resulting bound `(48 √r)^(-p) ≤ a^m + K (4e + (r+1)δ)` with explicit constants.
-/

namespace Coin13

open Finset

/-- From `2m + 3` distinct parties choose `x`, `y`, `z` and two disjoint lists of `m` further
parties. -/
theorem exists_blocks_of_list {α : Type*} (m : ℕ) :
    ∀ (l : List α), l.Nodup → 2 * m + 3 ≤ l.length →
    ∃ (x y z : α) (BX BY : List α), BX.length = m ∧ BY.length = m ∧ BX.Nodup ∧ BY.Nodup ∧
      x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ x ∉ BX ∧ y ∉ BY ∧ z ∉ BX ∧ z ∉ BY ∧ y ∉ BX ∧ x ∉ BY ∧
      ∀ j ∈ BX, j ∉ BY
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | x :: y :: z :: l, hl, h => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨⟨hxy, hxz, hxl⟩, ⟨hyz, hyl⟩, hzl, hnd⟩ := hl
    simp only [List.length_cons] at h
    have hX : ∀ j, j ∈ l.take m → j ∈ l := fun j hj => List.mem_of_mem_take hj
    have hY : ∀ j, j ∈ (l.drop m).take m → j ∈ l := fun j hj =>
      List.mem_of_mem_drop (List.mem_of_mem_take hj)
    refine ⟨x, y, z, l.take m, (l.drop m).take m, ?_, ?_, ?_, ?_, hxz, hyz, hxy, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [List.length_take, List.length_drop]
      omega
    · exact hnd.sublist (List.take_sublist m l)
    · exact hnd.sublist ((List.take_sublist m _).trans (List.drop_sublist m l))
    · exact fun hx => hxl (hX x hx)
    · exact fun hy => hyl (hY y hy)
    · exact fun hz => hzl (hX z hz)
    · exact fun hz => hzl (hY z hz)
    · exact fun hy => hyl (hX y hy)
    · exact fun hx => hxl (hY x hx)
    · intro j hjX hjY
      exact List.disjoint_take_drop hnd le_rfl hjX (List.mem_of_mem_take hjY)

theorem exists_blocks {ι : Type*} [Fintype ι] (m : ℕ) (h : 2 * m + 3 ≤ Fintype.card ι) :
    ∃ (x y z : ι) (BX BY : List ι), BX.length = m ∧ BY.length = m ∧ BX.Nodup ∧ BY.Nodup ∧
      x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ x ∉ BX ∧ y ∉ BY ∧ z ∉ BX ∧ z ∉ BY ∧ y ∉ BX ∧ x ∉ BY ∧
      ∀ j ∈ BX, j ∉ BY := by
  refine exists_blocks_of_list m (Finset.univ : Finset ι).toList (Finset.nodup_toList _) ?_
  rw [Finset.length_toList, Finset.card_univ]
  exact h

namespace Protocol

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
  [∀ i, Nonempty (T i)] {Msg : Type*} {P : Protocol ι T Msg} {e δ : ℝ}

/-- The error `ε = 4e + (r+1)δ` of the observable-deviation lemma. -/
noncomputable def epsOf (P : Protocol ι T Msg) (e δ : ℝ) : ℝ := 4 * e + (P.r + 1) * δ

/-- **Capped-product inequality for a secure protocol.**  With at least `2m + 3` parties,
any cap `H > 0`, and `W = a^m + 2pρε(1 + a + ... + a^(m-1))`,
`1/4 ≤ 5ε + δ + 2H(ε + W^(1/p)) + 2 r W^(1/p) / H`. -/
theorem Secure.capped (h : P.Secure e δ) (hr : 1 ≤ P.r) {p ρ C : ℝ} (hp : 1 < p)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hsc : ScalarIneq p C) (m : ℕ)
    (hn : 2 * m + 3 ≤ Fintype.card ι) {H : ℝ} (hH : 0 < H) :
    1 / 4 ≤ 5 * P.epsOf e δ + δ
      + 2 * H * (P.epsOf e δ + Wbound p ρ C (P.epsOf e δ) m ^ (1 / p))
      + 2 * P.r * Wbound p ρ C (P.epsOf e δ) m ^ (1 / p) / H := by
  obtain ⟨x, y, z, BX, BY, hlX, hlY, hBX, hBY, hxz, hyz, hxy, hxX, hyY, hzX, hzY, hyX, hxY,
    hXY⟩ := exists_blocks m hn
  exact (h.toSystem x).capped_product hp hρ0 hρ1 hC hsc hr hH x y z BX BY m hlX hlY hBX hBY
    hxz hyz hxy hxX hyY hzX hzY hyX hxY hXY

omit [∀ i, Nonempty (T i)] in
theorem Secure.epsOf_nonneg (h : P.Secure e δ) (i : ι) : 0 ≤ P.epsOf e δ := by
  have h2 := h.e_nonneg i
  have h3 := h.delta_nonneg i
  have h4 : (0 : ℝ) ≤ (P.r + 1) * δ := by positivity
  unfold epsOf
  linarith

omit [∀ i, Nonempty (T i)] in
theorem Secure.delta_le_epsOf (h : P.Secure e δ) (i : ι) : δ ≤ P.epsOf e δ := by
  have h2 := h.e_nonneg i
  have h3 := h.delta_nonneg i
  have h4 : (0 : ℝ) ≤ P.r * δ := by positivity
  unfold epsOf
  linarith

/-- The moment bound is at most `a^m + K ε` with `K = max 1 (2pρ/(1-a))`. -/
theorem Wbound_le {p ρ C ε : ℝ} (hp : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hε : 0 ≤ ε)
    (ha0 : 0 ≤ contr p ρ C) (ha1 : contr p ρ C < 1) (m : ℕ) :
    Wbound p ρ C ε m ≤ contr p ρ C ^ m + max 1 (2 * p * ρ / (1 - contr p ρ C)) * ε := by
  have h1a : 0 < 1 - contr p ρ C := by linarith
  have hgeom : ∑ j ∈ range m, contr p ρ C ^ j ≤ 1 / (1 - contr p ρ C) := by
    rw [geom_sum_eq ha1.ne, le_div_iff₀ h1a]
    have hpow : 0 ≤ contr p ρ C ^ m := pow_nonneg ha0 m
    have e1 : (contr p ρ C ^ m - 1) / (contr p ρ C - 1) * (1 - contr p ρ C)
        = 1 - contr p ρ C ^ m := by
      have hne : contr p ρ C - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e1]
    linarith
  have hcoef : 0 ≤ 2 * p * ρ * ε := by positivity
  unfold Wbound
  have h2 : 2 * p * ρ * ε * ∑ j ∈ range m, contr p ρ C ^ j
      ≤ 2 * p * ρ * ε * (1 / (1 - contr p ρ C)) := mul_le_mul_of_nonneg_left hgeom hcoef
  have h3 : 2 * p * ρ * ε * (1 / (1 - contr p ρ C))
      = 2 * p * ρ / (1 - contr p ρ C) * ε := by
    field_simp
  have h4 : 2 * p * ρ / (1 - contr p ρ C) * ε
      ≤ max 1 (2 * p * ρ / (1 - contr p ρ C)) * ε :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hε
  linarith

/-- **Lemma `paths` with explicit constants.**  If the contraction factor `a` is below one
and the protocol has at least `2m + 3` parties, then
`(48 √r)^(-p) ≤ a^m + K (4e + (r+1)δ)` with `K = max 1 (2pρ/(1-a))`. -/
theorem Secure.paths_bound (h : P.Secure e δ) (hr : 1 ≤ P.r) {p ρ C : ℝ} (hp : 1 < p)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hsc : ScalarIneq p C)
    (ha1 : contr p ρ C < 1) (m : ℕ) (hn : 2 * m + 3 ≤ Fintype.card ι) :
    (48 * Real.sqrt P.r) ^ (-p) ≤
      contr p ρ C ^ m + max 1 (2 * p * ρ / (1 - contr p ρ C)) * P.epsOf e δ := by
  have hp0 : 0 < p := lt_trans one_pos hp
  obtain ⟨i⟩ : Nonempty ι := by
    rw [← Fintype.card_pos_iff]
    omega
  have hε := h.epsOf_nonneg i
  have hδε := h.delta_le_epsOf i
  have ha0 : 0 < contr p ρ C := by
    unfold contr
    have h1 : 0 < (1 - ρ) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have h2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    linarith
  set ε := P.epsOf e δ with hεdef
  set K := max 1 (2 * p * ρ / (1 - contr p ρ C)) with hK
  set W := Wbound p ρ C ε m with hW
  set What := contr p ρ C ^ m + K * ε with hWhat
  have hK1 : 1 ≤ K := le_max_left _ _
  have hWpos : 0 < W := Wbound_pos hp0.le hρ0 hρ1 hC hε m
  have hWle : W ≤ What := Wbound_le hp0.le hρ0 hε ha0.le ha1 m
  have hWhat0 : 0 < What := lt_of_lt_of_le hWpos hWle
  have hεW : ε ≤ What := by
    have h1 : 0 < contr p ρ C ^ m := pow_pos ha0 m
    have h2 : ε ≤ K * ε := le_mul_of_one_le_left hε hK1
    linarith
  -- the square root of the round count
  have hr1 : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  set s := Real.sqrt P.r with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]
    exact hr1
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hss : (P.r : ℝ) = s * s := (Real.mul_self_sqrt (by linarith)).symm
  have h48 : 0 < 48 * s := by positivity
  rcases le_or_gt What 1 with hle | hgt
  · -- the main case
    have key := h.capped hr hp hρ0 hρ1 hC hsc m hn hs0
    rw [← hεdef, ← hW] at key
    have e1 : 2 * (P.r : ℝ) * W ^ (1 / p) / s = 2 * s * W ^ (1 / p) := by
      rw [hss]
      field_simp
    rw [e1] at key
    set V := What ^ (1 / p) with hV
    have hWV : W ^ (1 / p) ≤ V :=
      Real.rpow_le_rpow hWpos.le hWle (by positivity)
    have hWhatV : What ≤ V := by
      have := Real.rpow_le_rpow_of_exponent_ge hWhat0 hle
        (show (1 : ℝ) / p ≤ 1 by rw [div_le_one hp0]; exact hp.le)
      rwa [Real.rpow_one] at this
    have hV0 : 0 ≤ V := Real.rpow_nonneg hWhat0.le _
    have hεV : ε ≤ V := hεW.trans hWhatV
    have hδV : δ ≤ V := hδε.trans hεV
    -- `1/4 ≤ 12 s V`
    have h12 : 1 / 4 ≤ 12 * s * V := by
      have hsV : 0 ≤ s * V := mul_nonneg hs0.le hV0
      have a1 : 2 * s * (ε + W ^ (1 / p)) ≤ 2 * s * (V + V) :=
        mul_le_mul_of_nonneg_left (add_le_add hεV hWV) (by positivity)
      have a2 : 2 * s * W ^ (1 / p) ≤ 2 * s * V :=
        mul_le_mul_of_nonneg_left hWV (by positivity)
      have a3 : V ≤ s * V := le_mul_of_one_le_left hV0 hs1
      nlinarith
    have hlow : (48 * s)⁻¹ ≤ V := by
      rw [inv_le_iff_one_le_mul₀ h48]
      nlinarith
    have hVp : V ^ p = What := by
      rw [hV, ← Real.rpow_mul hWhat0.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    calc (48 * s) ^ (-p) = ((48 * s)⁻¹) ^ p := by
          rw [Real.rpow_neg h48.le, Real.inv_rpow h48.le]
      _ ≤ V ^ p := Real.rpow_le_rpow (inv_nonneg.mpr h48.le) hlow hp0.le
      _ = What := hVp
  · -- the trivial case
    have h1 : (48 * s) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
    linarith

end Protocol

end Coin13
