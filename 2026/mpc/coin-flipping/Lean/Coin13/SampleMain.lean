module
public import Coin13.Main
public import Coin13.Rate
public import Coin13.SampleLegit

@[expose] public section

/-!
# The sampled lower bound (analogue of `Main.lean`)

* `Fallback.sampled_paths_bound`: from Lemma `observable` for the finite family of sampled
  experiments, `(64 √r)^(-p) ≤ a^m + K₁ ε + K₂/√N + δ` with explicit constants.
* `Protocol.SecureAt`: security of a concrete broadcast protocol against one sampled
  fail-stop deviation, stated as a bias bound for a randomized stop and an agreement bound
  for the sampled surviving set.
* `Protocol.sampled_paths_bound`: the bound for a concrete protocol from `SecureAt` on the
  family, honest bias and honest agreement, with `ε = 2e + (r+1)δ`.
* `Protocol.Secure.secureAt`: the unrestricted fail-stop security of `Protocol.lean`
  implies `SecureAt` on every legitimate experiment, with `3e` in place of `e`.
-/

namespace Coin13.Sampling

open Finset

/-! ### Arithmetic -/

/-- From the capped product inequality at `H = s` to the rate. -/
theorem sampled_rate_arith {p a c₁ c₂ ε ν δ s W : ℝ} {m : ℕ} (hp : 1 < p) (ha0 : 0 < a)
    (ha1 : a < 1) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hs : 1 ≤ s) (hW0 : 0 < W)
    (hW : W ≤ a ^ m + (c₁ * ε + c₂ * ν) / (1 - a))
    (key : 1 / 4 ≤ 5 * ε + δ + 2 * s * (ε + W ^ (1 / p) + ν) + 2 * s * (W ^ (1 / p) + ν)) :
    (64 * s) ^ (-p) ≤
      a ^ m + max 1 (c₁ / (1 - a)) * ε + max 1 (c₂ / (1 - a)) * ν + δ := by
  have hp0 : 0 < p := by linarith
  have hK₁1 : 1 ≤ max 1 (c₁ / (1 - a)) := le_max_left _ _
  have hK₂1 : 1 ≤ max 1 (c₂ / (1 - a)) := le_max_left _ _
  have hK₁c : c₁ / (1 - a) ≤ max 1 (c₁ / (1 - a)) := le_max_right _ _
  have hK₂c : c₂ / (1 - a) ≤ max 1 (c₂ / (1 - a)) := le_max_right _ _
  have hapow : 0 < a ^ m := pow_pos ha0 m
  have hK₁ε : ε ≤ max 1 (c₁ / (1 - a)) * ε := le_mul_of_one_le_left hε hK₁1
  have hK₂ν : ν ≤ max 1 (c₂ / (1 - a)) * ν := le_mul_of_one_le_left hν hK₂1
  set What := a ^ m + max 1 (c₁ / (1 - a)) * ε + max 1 (c₂ / (1 - a)) * ν + δ with hWhat
  have hWle : W ≤ What := by
    have e : (c₁ * ε + c₂ * ν) / (1 - a) = c₁ / (1 - a) * ε + c₂ / (1 - a) * ν := by ring
    rw [e] at hW
    have h2 := mul_le_mul_of_nonneg_right hK₁c hε
    have h3 := mul_le_mul_of_nonneg_right hK₂c hν
    linarith
  have hWhat0 : 0 < What := lt_of_lt_of_le hW0 hWle
  have hεW : ε ≤ What := by linarith
  have hνW : ν ≤ What := by linarith
  have hδW : δ ≤ What := by linarith
  have hs0 : 0 < s := by linarith
  have h64 : 0 < 64 * s := by positivity
  rcases le_or_gt What 1 with hle | hgt
  · have hWV : W ^ (1 / p) ≤ What ^ (1 / p) :=
      Real.rpow_le_rpow hW0.le hWle (by positivity)
    have hWhatV : What ≤ What ^ (1 / p) := by
      have := Real.rpow_le_rpow_of_exponent_ge hWhat0 hle
        (show (1 : ℝ) / p ≤ 1 by rw [div_le_one hp0]; exact hp.le)
      rwa [Real.rpow_one] at this
    have hV0 : 0 ≤ What ^ (1 / p) := Real.rpow_nonneg hWhat0.le _
    have h16 : 1 / 4 ≤ 16 * s * What ^ (1 / p) := by
      have a1 : 2 * s * (ε + W ^ (1 / p) + ν)
          ≤ 2 * s * (What ^ (1 / p) + What ^ (1 / p) + What ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a2 : 2 * s * (W ^ (1 / p) + ν) ≤ 2 * s * (What ^ (1 / p) + What ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a3 : What ^ (1 / p) ≤ s * What ^ (1 / p) := le_mul_of_one_le_left hV0 hs
      linarith
    have hlow : (64 * s)⁻¹ ≤ What ^ (1 / p) := by
      rw [inv_le_iff_one_le_mul₀ h64]
      linarith
    have hVp : (What ^ (1 / p)) ^ p = What := by
      rw [← Real.rpow_mul hWhat0.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    calc (64 * s) ^ (-p) = ((64 * s)⁻¹) ^ p := by
          rw [Real.rpow_neg h64.le, Real.inv_rpow h64.le]
      _ ≤ (What ^ (1 / p)) ^ p := Real.rpow_le_rpow (inv_nonneg.mpr h64.le) hlow hp0.le
      _ = What := hVp
  · have h1 : (64 * s) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    linarith

/-- The choice of the paper: with `a = (1-ρ)^p + C ρ^p` the prefix probability
`θ = C ρ^p / a` satisfies both conditions of the sampled recursion with equality. -/
theorem contr_split {p ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C)
    (ha : 0 < contr p ρ C) :
    0 ≤ C * ρ ^ p / contr p ρ C ∧ C * ρ ^ p / contr p ρ C ≤ 1 ∧
    (1 - ρ) ^ p ≤ contr p ρ C * (1 - C * ρ ^ p / contr p ρ C) ∧
    C * ρ ^ p ≤ contr p ρ C * (C * ρ ^ p / contr p ρ C) := by
  have hA : 0 ≤ (1 - ρ) ^ p := Real.rpow_nonneg (by linarith) p
  have hB : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
  have hle : C * ρ ^ p ≤ contr p ρ C := by
    unfold contr
    linarith
  have e : contr p ρ C * (C * ρ ^ p / contr p ρ C) = C * ρ ^ p := by
    field_simp
  refine ⟨div_nonneg hB ha.le, (div_le_one ha).mpr hle, ?_, e.ge⟩
  rw [mul_sub, mul_one, e]
  unfold contr
  linarith

/-- The conditions of the sampled recursion for the contraction factor `a = 1 - ρ/2`, the
prefix probability `θ = ρ/2` and the constant `C = 2`. -/
theorem half_split {p ρ : ℝ} (hp1 : 1 < p) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : 4 * ρ ^ (p - 1) ≤ 1 - ρ / 2) :
    (1 - ρ) ^ p ≤ (1 - ρ / 2) * (1 - ρ / 2) ∧ 2 * ρ ^ p ≤ (1 - ρ / 2) * (ρ / 2) := by
  constructor
  · have h1 : (1 - ρ) ^ p ≤ (1 - ρ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one hp1.le
    rw [Real.rpow_one] at h1
    nlinarith [sq_nonneg ρ]
  · have e : ρ ^ p = ρ ^ (p - 1) * ρ := by
      rw [← Real.rpow_add_one hρ0.ne']
      congr 1
      ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ ρ / 2 by linarith)
    linarith

/-- The constants of the sampled bound for `a = 1 - ρ/2` and `C = 2`. -/
theorem half_consts {p ρ : ℝ} (hp2 : p ≤ 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    max 1 (2 * p * ρ / (1 - (1 - ρ / 2))) ≤ 8 ∧
    max 1 (2 * 2 / (1 - (1 - ρ / 2))) ≤ 8 / ρ := by
  have e : (1 : ℝ) - (1 - ρ / 2) = ρ / 2 := by ring
  have h2 : (0 : ℝ) < ρ / 2 := by linarith
  rw [e]
  constructor
  · refine max_le (by norm_num) ?_
    rw [div_le_iff₀ h2]
    have := mul_le_mul_of_nonneg_right hp2 hρ0.le
    linarith
  · refine max_le ((le_div_iff₀ hρ0).mpr (by linarith)) ?_
    rw [div_le_div_iff₀ h2 hρ0]
    linarith

/-- The parameters `ρ = 8^(-k)` and `p = 1 + 1/k` satisfy the condition of `half_split`,
because `ρ^(p-1) = 1/8`. -/
theorem eighth_split {k : ℕ} (hk : 0 < k) :
    4 * ((1 / 8 : ℝ) ^ k) ^ ((1 + 1 / (k : ℝ)) - 1) ≤ 1 - (1 / 8 : ℝ) ^ k / 2 := by
  have e : ((1 / 8 : ℝ) ^ k) ^ ((1 + 1 / (k : ℝ)) - 1) = 1 / 8 := by
    rw [add_sub_cancel_left, one_div (k : ℝ)]
    exact Real.pow_rpow_inv_natCast (by norm_num) hk.ne'
  rw [e]
  have h1 : (1 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- With at least `2m + 3` parties there are two disjoint blocks and a further party. -/
theorem Blocks.nonempty_of_card {ι : Type*} [Fintype ι] (m : ℕ)
    (h : 2 * m + 3 ≤ Fintype.card ι) : Nonempty (Blocks ι m) := by
  obtain ⟨x, y, z, BX, BY, hlX, hlY, hBX, hBY, hxz, hyz, hxy, hxX, hyY, hzX, hzY, hyX, hxY,
    hXY⟩ := exists_blocks m h
  exact ⟨⟨x, y, z, BX, BY, hlX, hlY, hBX, hBY, hxz, hyz, hxy, hxX, hyY, hzX, hzY, hyX, hxY,
    hXY⟩⟩

section Abstract

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
  [∀ i, Nonempty (T i)]

namespace Fallback

variable (F : Fallback ι T)

/-- **The sampled lower bound with explicit constants.**  Let Lemma `observable` hold with
error `ε` for the experiments of `Family` at the cap `H = √r`.  If `0 < a < 1`,
`(1-ρ)^p ≤ a(1-θ)` and `C ρ^p ≤ aθ`, then
`(64 √r)^(-p) ≤ a^m + K₁ ε + K₂/√N + δ` with `K₁ = max 1 (2pρ/(1-a))` and
`K₂ = max 1 (2C/(1-a))`. -/
theorem sampled_paths_bound {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha0 : 0 < a) (ha1 : a < 1) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ)
    (hr : 1 ≤ F.r) {N : ℕ} (hN : 0 < N) (x y z : ι) (BX BY : List ι) (m : ℕ)
    (hlX : BX.length = m) (hlY : BY.length = m) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y)
    (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    {ε δ : ℝ} (hbias : |E F.b - 1 / 2| ≤ ε)
    (hterm : Bexp ρ BX.length (fun c =>
      E (fun ω => |F.b ω - F.D (sel {x} BX c) F.r ω|)) ≤ δ)
    (hobs : ∀ X, F.Family p ρ θ (Real.sqrt F.r) N x y z BX BY X → F.ObsBound ε X) :
    (64 * Real.sqrt F.r) ^ (-p) ≤
      a ^ m + max 1 (2 * p * ρ / (1 - a)) * ε + max 1 (2 * C / (1 - a)) / Real.sqrt N
        + δ := by
  have hp0 : 0 < p := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  have hδ : 0 ≤ δ :=
    ((isMean_Bexp hρ0 hρ1 BX.length).nonneg fun _ => E_nonneg fun _ => abs_nonneg _).trans
      hterm
  have hr1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hr
  have hs1 : 1 ≤ Real.sqrt F.r := by
    rw [Real.one_le_sqrt]
    exact hr1
  have hs0 : 0 < Real.sqrt F.r := lt_of_lt_of_le one_pos hs1
  have hss : (F.r : ℝ) = Real.sqrt F.r * Real.sqrt F.r :=
    (Real.mul_self_sqrt (by linarith)).symm
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hν : 0 ≤ 1 / Real.sqrt N := (one_div_pos.mpr hsqN).le
  have hc : 0 ≤ 2 * p * ρ * ε + 2 * C / Real.sqrt N :=
    add_nonneg (by positivity) (by positivity)
  have key := F.sampled_capped_product hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha0 h0 h1 hr hs0 hN
    x y z BX BY m hlX hlY hxz hyz hxy hzX hzY hyX hxY hXY hbias hterm hobs
  have e1 : ∀ V : ℝ, 2 * (F.r : ℝ) * V / Real.sqrt F.r = 2 * Real.sqrt F.r * V := by
    intro V
    rw [div_eq_iff hs0.ne']
    linear_combination (2 * V) * hss
  rw [e1] at key
  have hW := Sbound_le ha0.le ha1 hc m
  have hW0 := Sbound_pos ha0 hc m
  have e2 : (2 * p * ρ * ε + 2 * C / Real.sqrt N) / (1 - a)
      = (2 * p * ρ * ε + 2 * C * (1 / Real.sqrt N)) / (1 - a) := by ring
  rw [e2] at hW
  have hfin := sampled_rate_arith hp1 ha0 ha1 hε hν hδ hs1 hW0 hW key
  rw [div_eq_mul_one_div (max 1 (2 * C / (1 - a))) (Real.sqrt N)]
  exact hfin

/-- The sampled lower bound with the contraction factor `a = (1-ρ)^p + C ρ^p` of the paper
and the prefix probability `θ = C ρ^p / a`. -/
theorem sampled_paths_bound_contr {p ρ C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C) (ha1 : contr p ρ C < 1)
    (hr : 1 ≤ F.r) {N : ℕ} (hN : 0 < N) (x y z : ι) (BX BY : List ι) (m : ℕ)
    (hlX : BX.length = m) (hlY : BY.length = m) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y)
    (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    {ε δ : ℝ} (hbias : |E F.b - 1 / 2| ≤ ε)
    (hterm : Bexp ρ BX.length (fun c =>
      E (fun ω => |F.b ω - F.D (sel {x} BX c) F.r ω|)) ≤ δ)
    (hobs : ∀ X, F.Family p ρ (C * ρ ^ p / contr p ρ C) (Real.sqrt F.r) N x y z BX BY X →
      F.ObsBound ε X) :
    (64 * Real.sqrt F.r) ^ (-p) ≤
      contr p ρ C ^ m + max 1 (2 * p * ρ / (1 - contr p ρ C)) * ε
        + max 1 (2 * C / (1 - contr p ρ C)) / Real.sqrt N + δ := by
  have ha0 : 0 < contr p ρ C := by
    unfold contr
    have h1 : 0 < (1 - ρ) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have h2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    linarith
  obtain ⟨hθ0, hθ1, h0, h1⟩ := contr_split hρ0 hρ1.le hC ha0
  exact F.sampled_paths_bound hp1 hp2 hρ0 hρ1.le hθ0 hθ1 hC hsd ha0 ha1 h0 h1 hr hN x y z
    BX BY m hlX hlY hxz hyz hxy hzX hzY hyX hxY hXY hbias hterm hobs

/-- The sampled lower bound with the contraction factor `1 - ρ/2`, the prefix probability
`ρ/2` and the displaced scalar inequality of constant `2`:
`(64 √r)^(-p) ≤ (1 - ρ/2)^m + 8 ε + (8/ρ)/√N + δ`. -/
theorem sampled_paths_bound_half {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hρ : 4 * ρ ^ (p - 1) ≤ 1 - ρ / 2) (hr : 1 ≤ F.r) {N : ℕ} (hN : 0 < N)
    (x y z : ι) (BX BY : List ι) (m : ℕ) (hlX : BX.length = m) (hlY : BY.length = m)
    (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX)
    (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY) {ε δ : ℝ} (hbias : |E F.b - 1 / 2| ≤ ε)
    (hterm : Bexp ρ BX.length (fun c =>
      E (fun ω => |F.b ω - F.D (sel {x} BX c) F.r ω|)) ≤ δ)
    (hobs : ∀ X, F.Family p ρ (ρ / 2) (Real.sqrt F.r) N x y z BX BY X → F.ObsBound ε X) :
    (64 * Real.sqrt F.r) ^ (-p) ≤
      (1 - ρ / 2) ^ m + 8 * ε + 8 / ρ / Real.sqrt N + δ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  obtain ⟨h0, h1⟩ := half_split hp1 hρ0 hρ1 hρ
  obtain ⟨hK₁, hK₂⟩ := half_consts hp2 hρ0 hρ1
  have hfin := F.sampled_paths_bound (θ := ρ / 2) (a := 1 - ρ / 2) (C := 2) hp1 hp2 hρ0.le
    hρ1 (by linarith) (by linarith) (by norm_num) (displacedIneq_two hp1 hp2) (by linarith)
    (by linarith) h0 h1 hr hN x y z BX BY m hlX hlY hxz hyz hxy hzX hzY hyX hxY hXY hbias
    hterm hobs
  have h3 := mul_le_mul_of_nonneg_right hK₁ hε
  have h4 := div_le_div_of_nonneg_right hK₂ (Real.sqrt_nonneg N)
  linarith

end Fallback

end Abstract

/-! ### Concrete protocols -/

end Coin13.Sampling

namespace Coin13.Protocol
open Finset Sampling

variable {ι : Type*} [LinearOrder ι] {T : ι → Type*} {Msg : Type*} (P : Protocol ι T Msg)

/-- The expected output of the honest party `i` under a randomized fail-stop deviation,
given the tapes.  The coalition of all other parties stops in round `s + 1` with
conditional probability `w s ω` and then silences the parties outside `S` (cutoff
`s + 1 - d`).  With the remaining probability the execution is honest.  The coin of the stop
is averaged out, so this is a finite weighted sum. -/
noncomputable def mixOut (i : ι) (S : Finset ι) (d : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (ω : ∀ i, T i) : ℝ :=
  P.outH i ω + ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * w s ω

/-- The two randomized stops built from the positive and the negative part of a signed test
differ by the signed test. -/
theorem mixOut_sub (i : ι) (S : Finset ι) (d : ℕ) (g : ℕ → (∀ i, T i) → ℝ)
    (ω : ∀ i, T i) :
    P.mixOut i S d (fun s ω => max (g s ω) 0) ω - P.mixOut i S d (fun s ω => max (-g s ω) 0) ω
      = ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * g s ω := by
  show (P.outH i ω + ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * max (g s ω) 0)
      - (P.outH i ω
        + ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * max (-g s ω) 0)
    = _
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hg : max (g s ω) 0 - max (-g s ω) 0 = g s ω := by
    rcases le_total 0 (g s ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]
      ring
  rw [← mul_sub, hg]

variable [Fintype ι] [∀ i, Fintype (T i)]

/-- The fallback outputs of a protocol with designated party `i₀`.  No security property is
used. -/
noncomputable def samplingFallback (i₀ : ι) : Sampling.Fallback ι T where
  r := P.r
  same := P.same
  same_mono := fun hst hsame => P.same_mono hst hsame
  same_zero := fun _ _ => rfl
  D := P.D
  D_nonneg := by
    intro S t ω
    unfold D
    split_ifs with hS
    · rcases P.outS_bit (S.min' hS) S t ω with h' | h' <;> norm_num [h']
    · exact le_rfl
  D_le_one := by
    intro S t ω
    unfold D
    split_ifs with hS
    · rcases P.outS_bit (S.min' hS) S t ω with h' | h' <;> norm_num [h']
    · exact zero_le_one
  D_local := by
    intro S t ω ω' hS ht
    unfold D
    split_ifs with hne
    · exact P.outS_local (S.min' hne) (Finset.min'_mem S hne) hS ht
    · rfl
  b := P.outH i₀
  b_bit := P.outH_bit i₀

/-- **Security against one sampled fail-stop deviation** `X`.

* `bias_pos`, `bias_neg`: the coalition of everybody except `X.i` samples the coins of `X`,
  then runs the randomized stop whose conditional law is the positive (respectively
  negative) part of the test of `X`, with surviving set `X.S`.  The output of `X.i` has bias
  at most `e`.
* `agree`: when the parties outside the sampled set fall silent after a fixed round `t`,
  the party `X.i` disagrees with the least member of the set with probability at most `δ`. -/
structure SecureAt (e δ : ℝ) (X : Experiment ι T) : Prop where
  bias_pos : |X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (X.g κ s ω) 0)))
    - 1 / 2| ≤ e
  bias_neg : |X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (-X.g κ s ω) 0)))
    - 1 / 2| ≤ e
  agree : ∀ t, t ≤ P.r →
    X.A (fun κ => E (fun ω => |P.outS X.i (X.S κ) t ω - P.D (X.S κ) t ω|)) ≤ δ

variable {P} {e δ : ℝ}

/-- **Lemma `observable` for one sampled experiment**, with `ε = 2e + (r+1)δ`, from
`SecureAt` and the honest agreement of the designated party with `X.i`. -/
theorem SecureAt.obsBound {X : Experiment ι T} (h : P.SecureAt e δ X) (i₀ : ι)
    (hA : IsMean X.A) (hsum : ∀ κ ω, ∑ s ∈ range P.r, |X.g κ s ω| ≤ 1)
    (hhon : E (fun ω => |P.outH i₀ ω - P.outH X.i ω|) ≤ δ) :
    (P.samplingFallback i₀).ObsBound (2 * e + (P.r + 1) * δ) X := by
  show |X.A (fun κ => E (fun ω => ∑ s ∈ range P.r,
      (P.outH i₀ ω - P.D (X.S κ) (s + 1 - X.d) ω) * X.g κ s ω))| ≤ 2 * e + (P.r + 1) * δ
  have hpt : ∀ κ ω,
      ∑ s ∈ range P.r, (P.outH i₀ ω - P.D (X.S κ) (s + 1 - X.d) ω) * X.g κ s ω
      = (∑ s ∈ range P.r, (P.outH i₀ ω - P.outH X.i ω) * X.g κ s ω)
        - (P.mixOut X.i (X.S κ) X.d (fun s ω => max (X.g κ s ω) 0) ω
            - P.mixOut X.i (X.S κ) X.d (fun s ω => max (-X.g κ s ω) 0) ω)
        + ∑ s ∈ range P.r,
            (P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω)
              * X.g κ s ω := by
    intro κ ω
    rw [P.mixOut_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have e1 : (fun κ => E (fun ω => ∑ s ∈ range P.r,
        (P.outH i₀ ω - P.D (X.S κ) (s + 1 - X.d) ω) * X.g κ s ω))
      = fun κ => E (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.outH X.i ω) * X.g κ s ω)
        - (E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (X.g κ s ω) 0))
            - E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (-X.g κ s ω) 0)))
        + E (fun ω => ∑ s ∈ range P.r,
            (P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω)
              * X.g κ s ω) := by
    funext κ
    rw [← E_sub, ← E_sub, ← E_add]
    exact E_congr (hpt κ)
  rw [e1, hA.add, hA.sub, hA.sub]
  -- the designated party against the honest party of the experiment
  have hT1 : |X.A (fun κ => E (fun ω => ∑ s ∈ range P.r,
      (P.outH i₀ ω - P.outH X.i ω) * X.g κ s ω))| ≤ δ := by
    refine hA.abs_le_const fun κ => ?_
    refine (abs_E_le _).trans ((E_mono fun ω => ?_).trans hhon)
    rw [← Finset.mul_sum, abs_mul]
    calc |P.outH i₀ ω - P.outH X.i ω| * |∑ s ∈ range P.r, X.g κ s ω|
        ≤ |P.outH i₀ ω - P.outH X.i ω| * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (hsum κ ω)) (abs_nonneg _)
      _ = |P.outH i₀ ω - P.outH X.i ω| := mul_one _
  -- the two randomized stops
  have hPQ : |X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (X.g κ s ω) 0)))
      - X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (fun s ω => max (-X.g κ s ω) 0)))|
      ≤ 2 * e := by
    have h1 := abs_le.mp h.bias_pos
    have h2 := abs_le.mp h.bias_neg
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the honest party against the least member of the sampled set
  have hg1 : ∀ κ ω, ∀ s ∈ range P.r, |X.g κ s ω| ≤ 1 := fun κ ω s hs =>
    (Finset.single_le_sum (f := fun s => |X.g κ s ω|) (fun _ _ => abs_nonneg _) hs).trans
      (hsum κ ω)
  have hT3 : |X.A (fun κ => E (fun ω => ∑ s ∈ range P.r,
      (P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω) * X.g κ s ω))|
      ≤ P.r * δ := by
    have hpt3 : ∀ κ, |E (fun ω => ∑ s ∈ range P.r,
          (P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω) * X.g κ s ω)|
        ≤ ∑ s ∈ range P.r, E (fun ω =>
          |P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω|) := by
      intro κ
      refine le_of_le_of_eq ?_ (E_sum (range P.r) (fun s ω =>
        |P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω|))
      refine (abs_E_le _).trans (E_mono fun ω => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg1 κ ω s hs)
    refine (hA.abs_le _).trans ((hA.mono _ _ hpt3).trans ?_)
    rw [hA.sum]
    calc ∑ s ∈ range P.r, X.A (fun κ => E (fun ω =>
            |P.outS X.i (X.S κ) (s + 1 - X.d) ω - P.D (X.S κ) (s + 1 - X.d) ω|))
        ≤ ∑ _s ∈ range P.r, δ :=
          Finset.sum_le_sum fun s hs =>
            h.agree (s + 1 - X.d) (by have := Finset.mem_range.mp hs; omega)
      _ = P.r * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := abs_le.mp hT1
  have h2 := abs_le.mp hPQ
  have h3 := abs_le.mp hT3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Under the unrestricted fail-stop security of `Protocol.lean`, a randomized stop with
weights that the coalition can compute online has bias at most `3e`. -/
theorem Secure.mix_bias (h : P.Secure e δ) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range P.r, w s ω ≤ 1)
    (hwobs : ∀ s, s < P.r → Obs P.same i (s + 1) (w s)) :
    |E (P.mixOut i S d w) - 1 / 2| ≤ 3 * e := by
  have h1 := h.bias_hon i
  have h2 := h.weight_bound i S hi d hd w hw0 hw1 hwobs
  have e1 : E (P.mixOut i S d w) = E (P.outH i)
      + E (fun ω => ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * w s ω) := by
    rw [← E_add]
    rfl
  rw [e1]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- **Consistency with the unsampled model.**  The unrestricted fail-stop security of
`Protocol.lean` implies `SecureAt` for every legitimate experiment, with `3e` in place of
`e`. -/
theorem Secure.secureAt (h : P.Secure e δ) (i₀ : ι) {X : Experiment ι T}
    (hX : (P.samplingFallback i₀).Legit X) : P.SecureAt (3 * e) δ X := by
  have hbias : ∀ w : X.K → ℕ → (∀ i, T i) → ℝ, (∀ κ s ω, 0 ≤ w κ s ω) →
      (∀ κ ω, ∑ s ∈ range P.r, w κ s ω ≤ 1) →
      (∀ κ s, s < P.r → Obs P.same X.i (s + 1) (w κ s)) →
      |X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (w κ))) - 1 / 2| ≤ 3 * e := by
    intro w hw0 hw1 hwobs
    have e1 : X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (w κ))) - 1 / 2
        = X.A (fun κ => E (P.mixOut X.i (X.S κ) X.d (w κ)) - 1 / 2) := by
      rw [hX.mean.sub, hX.mean.const]
    rw [e1]
    exact hX.mean.abs_le_const fun κ =>
      h.mix_bias X.i (X.S κ) (hX.mem κ) X.d hX.d_le (w κ) (hw0 κ) (hw1 κ) (hwobs κ)
  refine ⟨?_, ?_, ?_⟩
  · refine hbias (fun κ s ω => max (X.g κ s ω) 0) (fun _ _ _ => le_max_right _ _) ?_ ?_
    · intro κ ω
      exact (Finset.sum_le_sum fun s _ => max_le (le_abs_self _) (abs_nonneg _)).trans
        (hX.sum_le κ ω)
    · intro κ s hs ω ω' hind
      show max (X.g κ s ω) 0 = max (X.g κ s ω') 0
      rw [hX.obs κ s hs ω ω' hind]
  · refine hbias (fun κ s ω => max (-X.g κ s ω) 0) (fun _ _ _ => le_max_right _ _) ?_ ?_
    · intro κ ω
      exact (Finset.sum_le_sum fun s _ => max_le (neg_le_abs _) (abs_nonneg _)).trans
        (hX.sum_le κ ω)
    · intro κ s hs ω ω' hind
      show max (-X.g κ s ω) 0 = max (-X.g κ s ω') 0
      rw [hX.obs κ s hs ω ω' hind]
  · intro t ht
    refine hX.mean.le_const fun κ => ?_
    have hne : (X.S κ).Nonempty := ⟨X.i, hX.mem κ⟩
    have e1 : (fun ω => |P.outS X.i (X.S κ) t ω - P.D (X.S κ) t ω|)
        = fun ω => |P.outS X.i (X.S κ) t ω - P.outS ((X.S κ).min' hne) (X.S κ) t ω| := by
      funext ω
      rw [P.D_eq hne]
    rw [e1]
    exact h.agree (X.S κ) t ht X.i (hX.mem κ) _ (Finset.min'_mem _ hne)

variable [∀ i, Nonempty (T i)]

/-- **The sampled lower bound for a concrete protocol.**  Let the designated party `i₀` have
honest bias at most `e` and agree with every other party up to `δ` in the honest execution.
Let the protocol be secure (`SecureAt e δ`) against each sampled fail-stop deviation of the
family for two disjoint blocks of `m + 1` parties and one further party, at the cap `√r`.
Then `(64 √r)^(-p) ≤ a^m + K₁ (2e + (r+1)δ) + K₂/√N + δ`. -/
theorem sampled_paths_bound (i₀ : ι) {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hsd : DisplacedIneq p C) (ha0 : 0 < a) (ha1 : a < 1)
    (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) (hr : 1 ≤ P.r) {N : ℕ}
    (hN : 0 < N) {m : ℕ} (b : Blocks ι m) (hbias : |E (P.outH i₀) - 1 / 2| ≤ e)
    (hhon : ∀ i, E (fun ω => |P.outH i₀ ω - P.outH i ω|) ≤ δ)
    (hsec : ∀ X, (P.samplingFallback i₀).Family p ρ θ (Real.sqrt P.r) N b.x b.y b.z b.X b.Y X →
      P.SecureAt e δ X) :
    (64 * Real.sqrt P.r) ^ (-p) ≤
      a ^ m + max 1 (2 * p * ρ / (1 - a)) * (2 * e + (P.r + 1) * δ)
        + max 1 (2 * C / (1 - a)) / Real.sqrt N + δ := by
  have he : 0 ≤ e := (abs_nonneg _).trans hbias
  have hδ : 0 ≤ δ := (E_nonneg fun _ => abs_nonneg _).trans (hhon i₀)
  have hr1 : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  have hs0 : 0 < Real.sqrt P.r := Real.sqrt_pos.mpr (by linarith)
  have hrδ : 0 ≤ ((P.r : ℝ) + 1) * δ := by positivity
  refine (P.samplingFallback i₀).sampled_paths_bound hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha0 ha1 h0 h1
    hr hN b.x b.y b.z b.X b.Y m b.lenX b.lenY b.xz b.yz b.xy b.zx b.zy b.yx b.xy' b.disj
    ?_ ?_ ?_
  · show |E (P.outH i₀) - 1 / 2| ≤ 2 * e + (P.r + 1) * δ
    linarith
  · refine (isMean_Bexp hρ0 hρ1 b.X.length).le_const fun c => ?_
    have hne : (sel {b.x} b.X c).Nonempty :=
      ⟨b.x, subset_sel {b.x} b.X c (Finset.mem_singleton_self b.x)⟩
    show E (fun ω => |P.outH i₀ ω - P.D (sel {b.x} b.X c) P.r ω|) ≤ δ
    have e1 : (fun ω => |P.outH i₀ ω - P.D (sel {b.x} b.X c) P.r ω|)
        = fun ω => |P.outH i₀ ω - P.outH ((sel {b.x} b.X c).min' hne) ω| := by
      funext ω
      rw [P.D_eq hne, P.outS_r]
    rw [e1]
    exact hhon _
  · intro X hX
    have hL := Sampling.Fallback.Family.legit (P.samplingFallback i₀) hp1.le hρ0 hρ1 hθ0 hθ1 hs0 b.ndX b.ndY
      b.xz b.yz b.xx b.yy b.zx b.zy b.yx b.xy' b.disj hX
    exact (hsec X hX).obsBound i₀ hL.mean hL.sum_le (hhon X.i)

/-- The sampled lower bound for a concrete protocol with the contraction factor `1 - ρ/2`:
`(64 √r)^(-p) ≤ (1 - ρ/2)^m + 8 (2e + (r+1)δ) + (8/ρ)/√N + δ`. -/
theorem sampled_paths_bound_half (i₀ : ι) {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : 4 * ρ ^ (p - 1) ≤ 1 - ρ / 2) (hr : 1 ≤ P.r) {N : ℕ}
    (hN : 0 < N) {m : ℕ} (b : Blocks ι m) (hbias : |E (P.outH i₀) - 1 / 2| ≤ e)
    (hhon : ∀ i, E (fun ω => |P.outH i₀ ω - P.outH i ω|) ≤ δ)
    (hsec : ∀ X, (P.samplingFallback i₀).Family p ρ (ρ / 2) (Real.sqrt P.r) N b.x b.y b.z b.X b.Y X →
      P.SecureAt e δ X) :
    (64 * Real.sqrt P.r) ^ (-p) ≤
      (1 - ρ / 2) ^ m + 8 * (2 * e + (P.r + 1) * δ) + 8 / ρ / Real.sqrt N + δ := by
  have he : 0 ≤ e := (abs_nonneg _).trans hbias
  have hδ : 0 ≤ δ := (E_nonneg fun _ => abs_nonneg _).trans (hhon i₀)
  have hε : 0 ≤ 2 * e + ((P.r : ℝ) + 1) * δ := by positivity
  obtain ⟨h0, h1⟩ := half_split hp1 hρ0 hρ1 hρ
  obtain ⟨hK₁, hK₂⟩ := half_consts hp2 hρ0 hρ1
  have hfin := sampled_paths_bound i₀ (θ := ρ / 2) (a := 1 - ρ / 2) (C := 2) hp1 hp2 hρ0.le
    hρ1 (by linarith) (by linarith) (by norm_num) (displacedIneq_two hp1 hp2) (by linarith)
    (by linarith) h0 h1 hr hN b hbias hhon hsec
  have h3 := mul_le_mul_of_nonneg_right hK₁ hε
  have h4 := div_le_div_of_nonneg_right hK₂ (Real.sqrt_nonneg N)
  linarith

/-- **The sampled lower bound at `p = 1 + 1/k` and `ρ = 8^(-k)`**, with contraction factor
`1 - 8^(-k)/2`:
`(64 √r)^(-(1+1/k)) ≤ (1 - 8^(-k)/2)^m + 8 (2e + (r+1)δ) + 8·8^k/√N + δ`. -/
theorem sampled_paths_bound_pow (i₀ : ι) {k : ℕ} (hk : 0 < k) (hr : 1 ≤ P.r) {N : ℕ}
    (hN : 0 < N) {m : ℕ} (b : Blocks ι m) (hbias : |E (P.outH i₀) - 1 / 2| ≤ e)
    (hhon : ∀ i, E (fun ω => |P.outH i₀ ω - P.outH i ω|) ≤ δ)
    (hsec : ∀ X, (P.samplingFallback i₀).Family (1 + 1 / (k : ℝ)) ((1 / 8 : ℝ) ^ k)
      ((1 / 8 : ℝ) ^ k / 2) (Real.sqrt P.r) N b.x b.y b.z b.X b.Y X → P.SecureAt e δ X) :
    (64 * Real.sqrt P.r) ^ (-(1 + 1 / (k : ℝ))) ≤
      (1 - (1 / 8 : ℝ) ^ k / 2) ^ m + 8 * (2 * e + (P.r + 1) * δ)
        + 8 * 8 ^ k / Real.sqrt N + δ := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp1 : (1 : ℝ) < 1 + 1 / (k : ℝ) := by
    have : (0 : ℝ) < 1 / k := one_div_pos.mpr hk0
    linarith
  have hp2 : 1 + 1 / (k : ℝ) ≤ 2 := by
    have : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk0]
      exact hk1
    linarith
  have hρ0 : (0 : ℝ) < (1 / 8) ^ k := by positivity
  have hρ1 : (1 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfin := sampled_paths_bound_half i₀ hp1 hp2 hρ0 hρ1 (eighth_split hk) hr hN b hbias
    hhon hsec
  have e8 : 8 / (1 / 8 : ℝ) ^ k = 8 * 8 ^ k := by
    rw [one_div, inv_pow, div_inv_eq_mul]
  rw [e8] at hfin
  exact hfin

/-- **Consistency with the unsampled model.**  A protocol with the unrestricted fail-stop
security of `Protocol.lean` and at least `2m + 3` parties satisfies the sampled bound, with
`3e` in place of `e`. -/
theorem Secure.sampled_paths_bound (h : P.Secure e δ) {p ρ θ a C : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hsd : DisplacedIneq p C) (ha0 : 0 < a) (ha1 : a < 1)
    (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) (hr : 1 ≤ P.r) {N : ℕ}
    (hN : 0 < N) (m : ℕ) (hn : 2 * m + 3 ≤ Fintype.card ι) :
    (64 * Real.sqrt P.r) ^ (-p) ≤
      a ^ m + max 1 (2 * p * ρ / (1 - a)) * (2 * (3 * e) + (P.r + 1) * δ)
        + max 1 (2 * C / (1 - a)) / Real.sqrt N + δ := by
  obtain ⟨b⟩ := Blocks.nonempty_of_card m hn
  have he := h.e_nonneg b.x
  have hr1 : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  have hs0 : 0 < Real.sqrt P.r := Real.sqrt_pos.mpr (by linarith)
  refine Protocol.sampled_paths_bound b.x hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha0 ha1 h0 h1 hr hN
    b ?_ ?_ ?_
  · exact (h.bias_hon b.x).trans (by linarith)
  · intro i
    have h2 := h.agree Finset.univ P.r le_rfl b.x (Finset.mem_univ _) i (Finset.mem_univ _)
    simp only [P.outS_r] at h2
    exact h2
  · intro X hX
    exact h.secureAt b.x
      (Sampling.Fallback.Family.legit (P.samplingFallback b.x) hp1.le hρ0 hρ1 hθ0 hθ1 hs0 b.ndX b.ndY b.xz
        b.yz b.xx b.yy b.zx b.zy b.yx b.xy' b.disj hX)

end Coin13.Protocol
