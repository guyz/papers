module
public import Coin13.Moment

@[expose] public section

/-!
# Stopping the product of two errors

The pathwise calculation with capped variation and the probabilistic argument of
Lemma `paths` of the paper, for an abstract `System`.

The randomized threshold of the paper is represented by its conditional law: the stop
selected by the path `f` falls in round `s + 1` with probability `capw H f s / H`.
-/

namespace Coin13

open Finset

/-! ### Deterministic path calculus -/

/-- Accumulated variation of a path through round `s`. -/
noncomputable def vari (f : ℕ → ℝ) (s : ℕ) : ℝ := ∑ j ∈ range s, |f (j + 1) - f j|

theorem vari_zero (f : ℕ → ℝ) : vari f 0 = 0 := by simp [vari]

theorem vari_succ (f : ℕ → ℝ) (s : ℕ) : vari f (s + 1) = vari f s + |f (s + 1) - f s| :=
  Finset.sum_range_succ _ _

theorem vari_nonneg (f : ℕ → ℝ) (s : ℕ) : 0 ≤ vari f s :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem vari_le_succ (f : ℕ → ℝ) (s : ℕ) : vari f s ≤ vari f (s + 1) := by
  rw [vari_succ]
  linarith [abs_nonneg (f (s + 1) - f s)]

theorem vari_congr {f f' : ℕ → ℝ} {s : ℕ} (h : ∀ j, j ≤ s → f j = f' j) :
    vari f s = vari f' s := by
  unfold vari
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [h j (by omega), h (j + 1) (by omega)]

/-- The cap indicator: both accumulated variations are at most `H` through round `s`. -/
noncomputable def cap (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) : ℝ :=
  if vari f s ≤ H ∧ vari g s ≤ H then 1 else 0

/-- The stopping weight read off a single path: the size of the jump in round `s + 1`,
kept while the variation of that path stays below the cap. -/
noncomputable def capw (H : ℝ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  if vari f (s + 1) ≤ H then |f (s + 1) - f s| else 0

theorem cap_nonneg (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) : 0 ≤ cap H f g s := by
  unfold cap
  split_ifs <;> norm_num

theorem cap_le_one (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) : cap H f g s ≤ 1 := by
  unfold cap
  split_ifs <;> norm_num

theorem cap_zero {H : ℝ} (hH : 0 ≤ H) (f g : ℕ → ℝ) : cap H f g 0 = 1 := by
  simp [cap, vari_zero, hH]

theorem cap_succ_le (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) : cap H f g (s + 1) ≤ cap H f g s := by
  by_cases h : vari f (s + 1) ≤ H ∧ vari g (s + 1) ≤ H
  · have h' : vari f s ≤ H ∧ vari g s ≤ H :=
      ⟨(vari_le_succ f s).trans h.1, (vari_le_succ g s).trans h.2⟩
    simp [cap, h, h']
  · have : cap H f g (s + 1) = 0 := by simp [cap, h]
    rw [this]
    exact cap_nonneg H f g s

theorem cap_comm (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) : cap H f g s = cap H g f s := by
  unfold cap
  simp only [and_comm]

theorem cap_congr {H : ℝ} {f f' g g' : ℕ → ℝ} {s : ℕ} (hf : ∀ j, j ≤ s → f j = f' j)
    (hg : ∀ j, j ≤ s → g j = g' j) : cap H f g s = cap H f' g' s := by
  unfold cap
  rw [vari_congr hf, vari_congr hg]

theorem capw_nonneg (H : ℝ) (f : ℕ → ℝ) (s : ℕ) : 0 ≤ capw H f s := by
  unfold capw
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem capw_congr {H : ℝ} {f f' : ℕ → ℝ} {s : ℕ} (hf : ∀ j, j ≤ s + 1 → f j = f' j) :
    capw H f s = capw H f' s := by
  unfold capw
  rw [vari_congr hf, hf (s + 1) le_rfl, hf s (Nat.le_succ s)]

theorem sum_capw_le_min {H : ℝ} (hH : 0 ≤ H) (f : ℕ → ℝ) :
    ∀ k, ∑ s ∈ range k, capw H f s ≤ min (vari f k) H := by
  intro k
  induction k with
  | zero => simp [vari_zero, hH]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : vari f (k + 1) ≤ H
    · have e : capw H f k = |f (k + 1) - f k| := by simp [capw, h]
      rw [e, min_eq_left h, vari_succ]
      linarith [min_le_left (vari f k) H]
    · have e : capw H f k = 0 := by simp [capw, h]
      rw [e, add_zero]
      exact ih.trans (min_le_min (vari_le_succ f k) le_rfl)

/-- The stopping weights of one path have total mass at most `H`. -/
theorem sum_capw_le {H : ℝ} (hH : 0 ≤ H) (f : ℕ → ℝ) (k : ℕ) :
    ∑ s ∈ range k, capw H f s ≤ H :=
  (sum_capw_le_min hH f k).trans (min_le_right _ _)

theorem abs_cap_mul_le (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) :
    |cap H f g (s + 1) * (f (s + 1) - f s)| ≤ capw H f s := by
  by_cases h1 : vari f (s + 1) ≤ H
  · have e : capw H f s = |f (s + 1) - f s| := by simp [capw, h1]
    rw [e, abs_mul, abs_of_nonneg (cap_nonneg H f g (s + 1))]
    exact mul_le_of_le_one_left (abs_nonneg _) (cap_le_one H f g (s + 1))
  · have e : cap H f g (s + 1) = 0 := by simp [cap, h1]
    rw [e, zero_mul, abs_zero]
    exact capw_nonneg H f s

theorem abs_cap_mul_le' (H : ℝ) (f g : ℕ → ℝ) (s : ℕ) :
    |cap H f g (s + 1) * (g (s + 1) - g s)| ≤ capw H g s := by
  rw [cap_comm]
  exact abs_cap_mul_le H g f s

theorem one_sub_cap_le {H : ℝ} (hH : 0 < H) (f g : ℕ → ℝ) (s : ℕ) :
    1 - cap H f g s ≤ H⁻¹ * vari f s + H⁻¹ * vari g s := by
  have hf := vari_nonneg f s
  have hg := vari_nonneg g s
  have hi : 0 < H⁻¹ := inv_pos.mpr hH
  by_cases h : vari f s ≤ H ∧ vari g s ≤ H
  · have e : cap H f g s = 1 := by simp [cap, h]
    rw [e, sub_self]
    positivity
  · have e : cap H f g s = 0 := by simp [cap, h]
    rw [e, sub_zero]
    rcases not_and_or.mp h with h' | h'
    · have : 1 < H⁻¹ * vari f s := by
        rw [inv_mul_eq_div, lt_div_iff₀ hH]
        linarith
      nlinarith [mul_nonneg hi.le hg]
    · have : 1 < H⁻¹ * vari g s := by
        rw [inv_mul_eq_div, lt_div_iff₀ hH]
        linarith
      nlinarith [mul_nonneg hi.le hf]

/-- Summation by parts for a product process `P` stopped by a multiplier `c`. -/
theorem stopped_telescope (c P : ℕ → ℝ) (r : ℕ) :
    c 0 * P 0 - ∑ s ∈ range r, c (s + 1) * (P s - P (s + 1))
      = c r * P r + ∑ s ∈ range r, (c s - c (s + 1)) * P s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- **The capped product inequality for a pair of paths.**  The product of the two errors at
time zero is at most the capped sum of the two families of signed increments, plus the
terminal product, plus the normalized total variation (which pays for the event that the cap
is reached). -/
theorem capped_path (b : ℝ) (x y : ℕ → ℝ) {H : ℝ} (hH : 0 < H)
    (hP : ∀ s, |(b - x s) * (b - y s)| ≤ 1) (r : ℕ) :
    (b - x 0) * (b - y 0) ≤
      ∑ s ∈ range r, cap H x y (s + 1) *
          ((b - y s) * (x (s + 1) - x s) + (b - x (s + 1)) * (y (s + 1) - y s))
        + |(b - x r) * (b - y r)| + (H⁻¹ * vari x r + H⁻¹ * vari y r) := by
  have htel := stopped_telescope (cap H x y) (fun s => (b - x s) * (b - y s)) r
  have hsum : ∑ s ∈ range r, cap H x y (s + 1) *
        ((b - y s) * (x (s + 1) - x s) + (b - x (s + 1)) * (y (s + 1) - y s))
      = ∑ s ∈ range r, cap H x y (s + 1) *
          ((b - x s) * (b - y s) - (b - x (s + 1)) * (b - y (s + 1))) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have h1 : ∑ s ∈ range r, (cap H x y s - cap H x y (s + 1)) * ((b - x s) * (b - y s))
      ≤ ∑ s ∈ range r, (cap H x y s - cap H x y (s + 1)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hc : 0 ≤ cap H x y s - cap H x y (s + 1) := by linarith [cap_succ_le H x y s]
    exact mul_le_of_le_one_right hc ((le_abs_self _).trans (hP s))
  rw [Finset.sum_range_sub'] at h1
  have h2 : cap H x y r * ((b - x r) * (b - y r)) ≤ |(b - x r) * (b - y r)| := by
    calc cap H x y r * ((b - x r) * (b - y r))
        ≤ cap H x y r * |(b - x r) * (b - y r)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (cap_nonneg H x y r)
      _ ≤ |(b - x r) * (b - y r)| :=
          mul_le_of_le_one_left (abs_nonneg _) (cap_le_one H x y r)
  have h3 := one_sub_cap_le hH x y r
  rw [cap_zero hH.le, one_mul] at htel
  rw [cap_zero hH.le] at h1
  rw [hsum]
  linarith

/-! ### The probabilistic argument -/

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

theorem Wbound_pos {p ρ C ε : ℝ} (hp : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (m : ℕ) : 0 < Wbound p ρ C ε m := by
  have ha : 0 < contr p ρ C := by
    unfold contr
    have h1 : 0 < (1 - ρ) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have h2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    linarith
  unfold Wbound
  have h1 : 0 < contr p ρ C ^ m := pow_pos ha m
  have h2 : 0 ≤ ∑ j ∈ range m, contr p ρ C ^ j :=
    Finset.sum_nonneg fun j _ => (pow_pos ha j).le
  have h3 : 0 ≤ 2 * p * ρ * ε * ∑ j ∈ range m, contr p ρ C ^ j := by positivity
  linarith

namespace System

variable (Sys : System ι T)

/-- The path `t ↦ Z_t({u}, B)` of one block at fixed tapes. -/
noncomputable def path (ρ : ℝ) (u : ι) (B : List ι) (ω : ∀ i, T i) : ℕ → ℝ :=
  fun t => Zavg Sys.D ρ {u} B t ω

theorem path_obs {ρ : ℝ} {i u : ι} {B : List ι} (hiu : i ≠ u) (hiB : i ∉ B) {s : ℕ}
    {ω ω' : ∀ i, T i} (h : Indist Sys.same i s ω ω') :
    ∀ j, j ≤ s → Sys.path ρ u B ω j = Sys.path ρ u B ω' j :=
  fun _ hj => Sys.Zavg_obs (by simpa using hiu) hiB hj h

/-- Lemma `observable` for a test at cutoff zero. -/
theorem obs_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ Sys.r) (i : ι)
    (f : (∀ i, T i) → ℝ) (hf : Obs Sys.same i 1 f) (hf1 : ∀ ω, |f ω| ≤ 1) (l : List ι)
    (G : Finset ι) (hG : i ∈ G) :
    |E (fun ω => (Sys.b ω - Zavg Sys.D ρ G l 0 ω) * f ω)| ≤ Sys.eps := by
  let g : ℕ → (∀ i, T i) → ℝ := fun s ω => if s = 0 then f ω else 0
  have hg : ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (g s) := by
    intro s _ ω ω' h
    show (if s = 0 then f ω else 0) = (if s = 0 then f ω' else 0)
    by_cases hs : s = 0
    · subst hs
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact hf ω ω' h
    · rw [ite_eq_right hs, ite_eq_right hs]
  have h0 : 0 ∈ range Sys.r := Finset.mem_range.mpr (by omega)
  have hsum : ∀ ω, ∑ s ∈ range Sys.r, |g s ω| ≤ 1 := by
    intro ω
    rw [Finset.sum_eq_single 0]
    · show |if (0 : ℕ) = 0 then f ω else 0| ≤ 1
      rw [ite_eq_left rfl]
      exact hf1 ω
    · intro s _ hs
      show |if s = 0 then f ω else 0| = 0
      rw [ite_eq_right hs, abs_zero]
    · intro h
      exact absurd h0 h
  have key := Sys.avg_obs hρ0 hρ1 i 1 le_rfl g hg hsum l G hG
  have e : (fun ω => ∑ s ∈ range Sys.r,
        (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - 1) ω) * g s ω)
      = fun ω => (Sys.b ω - Zavg Sys.D ρ G l 0 ω) * f ω := by
    funext ω
    rw [Finset.sum_eq_single 0]
    · show (Sys.b ω - Zavg Sys.D ρ G l 0 ω) * (if (0 : ℕ) = 0 then f ω else 0) = _
      rw [ite_eq_left rfl]
    · intro s _ hs
      show (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - 1) ω) * (if s = 0 then f ω else 0) = 0
      rw [ite_eq_right hs, mul_zero]
    · intro h
      exact absurd h0 h
  rwa [e] at key

/-- At the terminal time every fallback average is within `δ` of the designated output. -/
theorem terminal_avg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (l : List ι) (G : Finset ι), G.Nonempty →
      E (fun ω => |Sys.b ω - Zavg Sys.D ρ G l Sys.r ω|) ≤ Sys.delta := by
  intro l
  induction l with
  | nil => intro G hG; exact Sys.terminal G hG
  | cons i l ih =>
    intro G hG
    have h1 := ih G hG
    have h2 := ih (insert i G) (Finset.insert_nonempty i G)
    have hρ' : 0 ≤ 1 - ρ := by linarith
    have hpt : ∀ ω, |Sys.b ω - Zavg Sys.D ρ G (i :: l) Sys.r ω| ≤
        (1 - ρ) * |Sys.b ω - Zavg Sys.D ρ G l Sys.r ω|
          + ρ * |Sys.b ω - Zavg Sys.D ρ (insert i G) l Sys.r ω| := by
      intro ω
      have e : Sys.b ω - Zavg Sys.D ρ G (i :: l) Sys.r ω
          = (1 - ρ) * (Sys.b ω - Zavg Sys.D ρ G l Sys.r ω)
            + ρ * (Sys.b ω - Zavg Sys.D ρ (insert i G) l Sys.r ω) := by
        simp only [Zavg]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hρ', abs_of_nonneg hρ0]
    refine (E_mono hpt).trans ?_
    rw [E_add, E_const_mul, E_const_mul]
    calc (1 - ρ) * E (fun ω => |Sys.b ω - Zavg Sys.D ρ G l Sys.r ω|)
          + ρ * E (fun ω => |Sys.b ω - Zavg Sys.D ρ (insert i G) l Sys.r ω|)
        ≤ (1 - ρ) * Sys.delta + ρ * Sys.delta :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hρ') (mul_le_mul_of_nonneg_left h2 hρ0)
      _ = Sys.delta := by ring

variable [∀ i, Nonempty (T i)]

/-- First-moment form of the fractional moment bound. -/
theorem moment_abs {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) (l : List ι) (G G' : Finset ι) (hl : l.Nodup)
    (hG : ∀ j ∈ l, j ∉ G ∧ j ∉ G') (d d' : ℕ) (hd : d ≤ 1) (hd' : d' ≤ 1)
    (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range Sys.r, w s ω ≤ 1)
    (hwobs : ∀ i ∈ l, ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (w s)) :
    E (fun ω => ∑ s ∈ range Sys.r, w s ω * |Sys.Zdiff ρ G G' l d d' s ω|)
      ≤ Wbound p ρ C Sys.eps l.length ^ (1 / p) :=
  weighted_rpow_mean hp Sys.r w (fun s ω => Sys.Zdiff ρ G G' l d d' s ω) hw0 hw1
    (Wbound_pos (by linarith) hρ0 hρ1 hC Sys.eps_nonneg l.length)
    (Sys.moment hp hρ0 hρ1.le hC hsc l G G' hl hG d d' hd hd' w hw0 hw1 hwobs)

/-- Expected absolute increment of one block path at a deterministic round. -/
theorem incr_bound {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) (u : ι) (B : List ι) (hB : B.Nodup) (huB : u ∉ B) (s : ℕ)
    (hs : s < Sys.r) :
    E (fun ω => |Sys.path ρ u B ω (s + 1) - Sys.path ρ u B ω s|)
      ≤ Wbound p ρ C Sys.eps B.length ^ (1 / p) := by
  let w : ℕ → (∀ i, T i) → ℝ := fun j _ => if j = s then 1 else 0
  have hw0 : ∀ j ω, 0 ≤ w j ω := by
    intro j ω
    show (0 : ℝ) ≤ if j = s then 1 else 0
    split_ifs <;> norm_num
  have hsr : s ∈ range Sys.r := Finset.mem_range.mpr hs
  have hw1 : ∀ ω, ∑ j ∈ range Sys.r, w j ω ≤ 1 := by
    intro ω
    rw [Finset.sum_eq_single s]
    · show (if s = s then (1 : ℝ) else 0) ≤ 1
      rw [ite_eq_left rfl]
    · intro j _ hj
      show (if j = s then (1 : ℝ) else 0) = 0
      rw [ite_eq_right hj]
    · intro h
      exact absurd hsr h
  have hwobs : ∀ i ∈ B, ∀ j, j < Sys.r → Obs Sys.same i (j + 1) (w j) :=
    fun _ _ _ _ _ _ _ => rfl
  have hG : ∀ j ∈ B, j ∉ ({u} : Finset ι) ∧ j ∉ ({u} : Finset ι) := by
    intro j hj
    have : j ≠ u := fun h => huB (h ▸ hj)
    simp [this]
  have key := Sys.moment_abs hp hρ0 hρ1 hC hsc B {u} {u} hB hG 0 1 (Nat.zero_le 1) le_rfl
    w hw0 hw1 hwobs
  have e : (fun ω => ∑ j ∈ range Sys.r, w j ω * |Sys.Zdiff ρ {u} {u} B 0 1 j ω|)
      = fun ω => |Sys.path ρ u B ω (s + 1) - Sys.path ρ u B ω s| := by
    funext ω
    rw [Finset.sum_eq_single s]
    · show (if s = s then (1 : ℝ) else 0) * |Sys.Zdiff ρ {u} {u} B 0 1 s ω| = _
      rw [ite_eq_left rfl, one_mul]
      rfl
    · intro j _ hj
      show (if j = s then (1 : ℝ) else 0) * |Sys.Zdiff ρ {u} {u} B 0 1 j ω| = 0
      rw [ite_eq_right hj, zero_mul]
    · intro h
      exact absurd hsr h
  rwa [e] at key

/-- Expected total variation of one block path. -/
theorem E_vari_le {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) (u : ι) (B : List ι) (hB : B.Nodup) (huB : u ∉ B) :
    E (fun ω => vari (Sys.path ρ u B ω) Sys.r)
      ≤ Sys.r * Wbound p ρ C Sys.eps B.length ^ (1 / p) := by
  unfold vari
  rw [E_sum]
  calc ∑ s ∈ range Sys.r, E (fun ω => |Sys.path ρ u B ω (s + 1) - Sys.path ρ u B ω s|)
      ≤ ∑ _s ∈ range Sys.r, Wbound p ρ C Sys.eps B.length ^ (1 / p) :=
        Finset.sum_le_sum fun s hs =>
          Sys.incr_bound hp hρ0 hρ1 hC hsc u B hB huB s (Finset.mem_range.mp hs)
    _ = Sys.r * Wbound p ρ C Sys.eps B.length ^ (1 / p) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The cross term.**  A test `g` whose size is dominated by the stopping weights of the
path of block `u`, and which does not read the tape of `z`, has small correlation with the
error of the other block `v`: first add the survivor `z` to the block (cost `W^(1/p)` by the
moment bound, since the weights do not read the tapes of block `v`), then apply the
observable-deviation lemma at the honest party `z`. -/
theorem cross_term {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {H : ℝ} (hH : 0 < H) (u v z : ι) (BU BV : List ι)
    (hBV : BV.Nodup) (hvBV : v ∉ BV) (hzBV : z ∉ BV) (huBV : u ∉ BV)
    (hdisj : ∀ j ∈ BV, j ∉ BU) (d : ℕ) (hd : d ≤ 1) (g : ℕ → (∀ i, T i) → ℝ)
    (hgobs : ∀ s, s < Sys.r → Obs Sys.same z (s + 1) (g s))
    (hgbd : ∀ s ω, |g s ω| ≤ capw H (Sys.path ρ u BU ω) s / H) :
    |E (fun ω => ∑ s ∈ range Sys.r,
        (Sys.b ω - Zavg Sys.D ρ {v} BV (s + 1 - d) ω) * g s ω)|
      ≤ Sys.eps + Wbound p ρ C Sys.eps BV.length ^ (1 / p) := by
  let w : ℕ → (∀ i, T i) → ℝ := fun s ω => capw H (Sys.path ρ u BU ω) s / H
  have hw0 : ∀ s ω, 0 ≤ w s ω := fun s ω => div_nonneg (capw_nonneg _ _ _) hH.le
  have hw1 : ∀ ω, ∑ s ∈ range Sys.r, w s ω ≤ 1 := by
    intro ω
    show ∑ s ∈ range Sys.r, capw H (Sys.path ρ u BU ω) s / H ≤ 1
    rw [← Finset.sum_div, div_le_one hH]
    exact sum_capw_le hH.le _ _
  have hgsum : ∀ ω, ∑ s ∈ range Sys.r, |g s ω| ≤ 1 := fun ω =>
    (Finset.sum_le_sum fun s _ => hgbd s ω).trans (hw1 ω)
  have hwobs : ∀ i ∈ BV, ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (w s) := by
    intro i hi s _ ω ω' h
    have hiu : i ≠ u := fun h' => huBV (h' ▸ hi)
    show capw H (Sys.path ρ u BU ω) s / H = capw H (Sys.path ρ u BU ω') s / H
    rw [capw_congr (Sys.path_obs hiu (hdisj i hi) h)]
  have hG : ∀ j ∈ BV, j ∉ insert z ({v} : Finset ι) ∧ j ∉ ({v} : Finset ι) := by
    intro j hj
    have h1 : j ≠ v := fun h => hvBV (h ▸ hj)
    have h2 : j ≠ z := fun h => hzBV (h ▸ hj)
    simp [h1, h2]
  have hA := Sys.avg_obs hρ0 hρ1.le z d hd g hgobs hgsum BV (insert z {v})
    (Finset.mem_insert_self z _)
  have hB := Sys.moment_abs hp hρ0 hρ1 hC hsc BV (insert z {v}) {v} hBV hG d d hd hd
    w hw0 hw1 hwobs
  have e : (fun ω => ∑ s ∈ range Sys.r,
        (Sys.b ω - Zavg Sys.D ρ {v} BV (s + 1 - d) ω) * g s ω)
      = fun ω => (∑ s ∈ range Sys.r,
            (Sys.b ω - Zavg Sys.D ρ (insert z {v}) BV (s + 1 - d) ω) * g s ω)
          + ∑ s ∈ range Sys.r, Sys.Zdiff ρ (insert z {v}) {v} BV d d s ω * g s ω := by
    funext ω
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold Zdiff
    ring
  have hC' : |E (fun ω => ∑ s ∈ range Sys.r,
      Sys.Zdiff ρ (insert z {v}) {v} BV d d s ω * g s ω)|
      ≤ Wbound p ρ C Sys.eps BV.length ^ (1 / p) := by
    refine (abs_E_le _).trans ((E_mono fun ω => ?_).trans hB)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgbd s ω) (abs_nonneg _)
  rw [e, E_add]
  exact (abs_add_le _ _).trans (add_le_add hA hC')

/-- The mean of a block at time zero is close to `1/2`, and the block is nearly uncorrelated
with the designated output. -/
theorem block_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ Sys.r) (u z : ι)
    (B : List ι) (huz : u ≠ z) (hzB : z ∉ B) :
    |E (fun ω => Sys.path ρ u B ω 0 - 1 / 2)| ≤ 2 * Sys.eps ∧
    |E (fun ω => (Sys.b ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))| ≤ 2 * Sys.eps := by
  have hmem : ∀ ω, |Sys.path ρ u B ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := Sys.Zavg_mem hρ0 hρ1 B {u} 0 ω
    show |Zavg Sys.D ρ {u} B 0 ω - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  -- the mean
  have hb : |E (fun ω => Sys.b ω - Sys.path ρ u B ω 0)| ≤ Sys.eps := by
    have := Sys.obs_zero hρ0 hρ1 hr u (fun _ => 1) (fun _ _ _ => rfl)
      (fun _ => by norm_num) B {u} (Finset.mem_singleton_self u)
    simpa [path] using this
  have hmean : |E (fun ω => Sys.path ρ u B ω 0 - 1 / 2)| ≤ 2 * Sys.eps := by
    have e : (fun ω => Sys.path ρ u B ω 0 - 1 / 2)
        = fun ω => (Sys.b ω - 1 / 2) - (Sys.b ω - Sys.path ρ u B ω 0) := by
      funext ω
      ring
    rw [e, E_sub, E_sub, E_const]
    calc |E Sys.b - 1 / 2 - E (fun ω => Sys.b ω - Sys.path ρ u B ω 0)|
        ≤ |E Sys.b - 1 / 2| + |E (fun ω => Sys.b ω - Sys.path ρ u B ω 0)| := abs_sub _ _
      _ ≤ Sys.eps + Sys.eps := add_le_add Sys.bias hb
      _ = 2 * Sys.eps := by ring
  refine ⟨hmean, ?_⟩
  -- the correlation with `b`, through the singleton fallback of `z`
  have hobs : Obs Sys.same z 1 (fun ω => Sys.path ρ u B ω 0 - 1 / 2) := by
    intro ω ω' h
    show Sys.path ρ u B ω 0 - 1 / 2 = Sys.path ρ u B ω' 0 - 1 / 2
    rw [Sys.path_obs (Ne.symm huz) hzB h 0 (Nat.zero_le 1)]
  have h1 : |E (fun ω => (Sys.b ω - Sys.D {z} 0 ω) * (Sys.path ρ u B ω 0 - 1 / 2))|
      ≤ Sys.eps := by
    have := Sys.obs_zero (ρ := ρ) hρ0 hρ1 hr z (fun ω => Sys.path ρ u B ω 0 - 1 / 2) hobs
      (fun ω => (hmem ω).trans (by norm_num)) [] {z} (Finset.mem_singleton_self z)
    simpa [Zavg] using this
  have hDz : ∀ ω, |Sys.D {z} 0 ω - 1 / 2| ≤ 1 / 2 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [Sys.D_nonneg {z} 0 ω, Sys.D_le_one {z} 0 ω]
  have hind : E (fun ω => (Sys.D {z} 0 ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))
      = E (fun ω => Sys.D {z} 0 ω - 1 / 2) * E (fun ω => Sys.path ρ u B ω 0 - 1 / 2) := by
    refine E_mul_of_indep {z} _ _ ?_ ?_
    · intro ω ω' h
      rw [Sys.D_local {z} 0 ω ω' h (Sys.same_zero ω ω')]
    · intro ω ω' h
      have : Sys.path ρ u B ω 0 = Sys.path ρ u B ω' 0 := by
        refine Sys.Zavg_local B {u} 0 ω ω' ?_ ?_ (Sys.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simpa [hj] using huz)
        · intro j hj
          exact h j (by simpa using fun h' : j = z => hzB (h' ▸ hj))
      rw [this]
  have h2 : |E (fun ω => (Sys.D {z} 0 ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))|
      ≤ Sys.eps := by
    rw [hind, abs_mul]
    calc |E (fun ω => Sys.D {z} 0 ω - 1 / 2)| * |E (fun ω => Sys.path ρ u B ω 0 - 1 / 2)|
        ≤ 1 / 2 * (2 * Sys.eps) :=
          mul_le_mul (abs_E_le_of_abs_le hDz) hmean (abs_nonneg _) (by norm_num)
      _ = Sys.eps := by ring
  have e : (fun ω => (Sys.b ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))
      = fun ω => (Sys.b ω - Sys.D {z} 0 ω) * (Sys.path ρ u B ω 0 - 1 / 2)
          + (Sys.D {z} 0 ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2) := by
    funext ω
    ring
  rw [e, E_add]
  calc |E (fun ω => (Sys.b ω - Sys.D {z} 0 ω) * (Sys.path ρ u B ω 0 - 1 / 2))
          + E (fun ω => (Sys.D {z} 0 ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))|
      ≤ |E (fun ω => (Sys.b ω - Sys.D {z} 0 ω) * (Sys.path ρ u B ω 0 - 1 / 2))|
          + |E (fun ω => (Sys.D {z} 0 ω - 1 / 2) * (Sys.path ρ u B ω 0 - 1 / 2))| :=
        abs_add_le _ _
    _ ≤ Sys.eps + Sys.eps := add_le_add h1 h2
    _ = 2 * Sys.eps := by ring

/-- The expected product of the two errors at time zero is close to `1/4`. -/
theorem E_P0_ge {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ Sys.r) (x y z : ι)
    (BX BY : List ι) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hzX : z ∉ BX)
    (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY) :
    1 / 4 - 5 * Sys.eps ≤
      E (fun ω => (Sys.b ω - Sys.path ρ x BX ω 0) * (Sys.b ω - Sys.path ρ y BY ω 0)) := by
  obtain ⟨hmX, hbX⟩ := Sys.block_zero hρ0 hρ1 hr x z BX hxz hzX
  obtain ⟨-, hbY⟩ := Sys.block_zero hρ0 hρ1 hr y z BY hyz hzY
  have hmemY : ∀ ω, |Sys.path ρ y BY ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := Sys.Zavg_mem hρ0 hρ1 BY {y} 0 ω
    show |Zavg Sys.D ρ {y} BY 0 ω - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  have hind : E (fun ω => (Sys.path ρ x BX ω 0 - 1 / 2) * (Sys.path ρ y BY ω 0 - 1 / 2))
      = E (fun ω => Sys.path ρ x BX ω 0 - 1 / 2)
        * E (fun ω => Sys.path ρ y BY ω 0 - 1 / 2) := by
    refine E_mul_of_indep (insert x BX.toFinset) _ _ ?_ ?_
    · intro ω ω' h
      have : Sys.path ρ x BX ω 0 = Sys.path ρ x BX ω' 0 := by
        refine Sys.Zavg_local BX {x} 0 ω ω' ?_ ?_ (Sys.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simp [hj])
        · intro j hj
          exact h j (by simp [hj])
      rw [this]
    · intro ω ω' h
      have : Sys.path ρ y BY ω 0 = Sys.path ρ y BY ω' 0 := by
        refine Sys.Zavg_local BY {y} 0 ω ω' ?_ ?_ (Sys.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h j (by simp [Ne.symm hxy, hyX])
        · intro j hj
          have hjx : j ≠ x := fun h' => hxY (h' ▸ hj)
          have hjX : j ∉ BX := fun h' => hXY j h' hj
          exact h j (by simp [hjx, hjX])
      rw [this]
  have hXY' : |E (fun ω => (Sys.path ρ x BX ω 0 - 1 / 2) * (Sys.path ρ y BY ω 0 - 1 / 2))|
      ≤ Sys.eps := by
    rw [hind, abs_mul]
    calc |E (fun ω => Sys.path ρ x BX ω 0 - 1 / 2)|
          * |E (fun ω => Sys.path ρ y BY ω 0 - 1 / 2)|
        ≤ 2 * Sys.eps * (1 / 2) :=
          mul_le_mul hmX (abs_E_le_of_abs_le hmemY) (abs_nonneg _)
            (by linarith [Sys.eps_nonneg])
      _ = Sys.eps := by ring
  have e : (fun ω => (Sys.b ω - Sys.path ρ x BX ω 0) * (Sys.b ω - Sys.path ρ y BY ω 0))
      = fun ω => 1 / 4 - (Sys.b ω - 1 / 2) * (Sys.path ρ y BY ω 0 - 1 / 2)
          - (Sys.b ω - 1 / 2) * (Sys.path ρ x BX ω 0 - 1 / 2)
          + (Sys.path ρ x BX ω 0 - 1 / 2) * (Sys.path ρ y BY ω 0 - 1 / 2) := by
    funext ω
    rcases Sys.b_bit ω with h | h <;> rw [h] <;> ring
  rw [e, E_add, E_sub, E_sub, E_const]
  have h1 := abs_le.mp hbX
  have h2 := abs_le.mp hbY
  have h3 := abs_le.mp hXY'
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Lemma `paths`, inequality form.**  For two disjoint blocks `{x} ∪ BX`, `{y} ∪ BY` with
`m` optional labels each and a further party `z`, and any cap `H > 0`,
`1/4 ≤ 5ε + δ + 2H(ε + W^(1/p)) + 2 r W^(1/p) / H`, where `W` is the moment bound. -/
theorem capped_product {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) (hr : 1 ≤ Sys.r) {H : ℝ} (hH : 0 < H) (x y z : ι)
    (BX BY : List ι) (m : ℕ) (hlX : BX.length = m) (hlY : BY.length = m)
    (hBX : BX.Nodup) (hBY : BY.Nodup) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y)
    (hxX : x ∉ BX) (hyY : y ∉ BY) (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX)
    (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY) :
    1 / 4 ≤ 5 * Sys.eps + Sys.delta
      + 2 * H * (Sys.eps + Wbound p ρ C Sys.eps m ^ (1 / p))
      + 2 * Sys.r * Wbound p ρ C Sys.eps m ^ (1 / p) / H := by
  have hρ1' : ρ ≤ 1 := hρ1.le
  have hHne : H ≠ 0 := hH.ne'
  -- bounds on the paths
  have hmem : ∀ (u : ι) (B : List ι) (t : ℕ) (ω : ∀ i, T i),
      0 ≤ Sys.path ρ u B ω t ∧ Sys.path ρ u B ω t ≤ 1 :=
    fun u B t ω => Sys.Zavg_mem hρ0 hρ1' B {u} t ω
  have hbu : ∀ (u : ι) (B : List ι) (t : ℕ) (ω : ∀ i, T i),
      |Sys.b ω - Sys.path ρ u B ω t| ≤ 1 := by
    intro u B t ω
    obtain ⟨h1, h2⟩ := hmem u B t ω
    rw [abs_le]
    rcases Sys.b_bit ω with h | h <;> rw [h] <;> constructor <;> linarith
  have hP : ∀ ω s, |(Sys.b ω - Sys.path ρ x BX ω s) * (Sys.b ω - Sys.path ρ y BY ω s)| ≤ 1 := by
    intro ω s
    rw [abs_mul]
    calc |Sys.b ω - Sys.path ρ x BX ω s| * |Sys.b ω - Sys.path ρ y BY ω s| ≤ 1 * 1 :=
          mul_le_mul (hbu x BX s ω) (hbu y BY s ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- the two tests
  let gX : ℕ → (∀ i, T i) → ℝ := fun s ω =>
    cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
      * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s) / H
  let gY : ℕ → (∀ i, T i) → ℝ := fun s ω =>
    cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
      * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s) / H
  have hgXobs : ∀ s, s < Sys.r → Obs Sys.same z (s + 1) (gX s) := by
    intro s _ ω ω' h
    have eX := Sys.path_obs (ρ := ρ) (Ne.symm hxz) hzX h
    have eY := Sys.path_obs (ρ := ρ) (Ne.symm hyz) hzY h
    show cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
          * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s) / H
        = cap H (Sys.path ρ x BX ω') (Sys.path ρ y BY ω') (s + 1)
          * (Sys.path ρ x BX ω' (s + 1) - Sys.path ρ x BX ω' s) / H
    rw [cap_congr eX eY, eX (s + 1) le_rfl, eX s (Nat.le_succ s)]
  have hgYobs : ∀ s, s < Sys.r → Obs Sys.same z (s + 1) (gY s) := by
    intro s _ ω ω' h
    have eX := Sys.path_obs (ρ := ρ) (Ne.symm hxz) hzX h
    have eY := Sys.path_obs (ρ := ρ) (Ne.symm hyz) hzY h
    show cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
          * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s) / H
        = cap H (Sys.path ρ x BX ω') (Sys.path ρ y BY ω') (s + 1)
          * (Sys.path ρ y BY ω' (s + 1) - Sys.path ρ y BY ω' s) / H
    rw [cap_congr eX eY, eY (s + 1) le_rfl, eY s (Nat.le_succ s)]
  have hgXbd : ∀ s ω, |gX s ω| ≤ capw H (Sys.path ρ x BX ω) s / H := by
    intro s ω
    show |cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
          * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s) / H| ≤ _
    rw [abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right (abs_cap_mul_le _ _ _ _) hH.le
  have hgYbd : ∀ s ω, |gY s ω| ≤ capw H (Sys.path ρ y BY ω) s / H := by
    intro s ω
    show |cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
          * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s) / H| ≤ _
    rw [abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right (abs_cap_mul_le' _ _ _ _) hH.le
  -- the two cross terms
  have hT1 := Sys.cross_term hp hρ0 hρ1 hC hsc hH x y z BX BY hBY hyY hzY hxY
    (fun j hj hjX => hXY j hjX hj) 1 le_rfl gX hgXobs hgXbd
  have hT2 := Sys.cross_term hp hρ0 hρ1 hC hsc hH y x z BY BX hBX hxX hzX hyX
    hXY 0 (Nat.zero_le 1) gY hgYobs hgYbd
  rw [hlY] at hT1
  rw [hlX] at hT2
  -- variation and terminal terms
  have hVX := Sys.E_vari_le hp hρ0 hρ1 hC hsc x BX hBX hxX
  have hVY := Sys.E_vari_le hp hρ0 hρ1 hC hsc y BY hBY hyY
  rw [hlX] at hVX
  rw [hlY] at hVY
  have hterm : E (fun ω => |(Sys.b ω - Sys.path ρ x BX ω Sys.r)
      * (Sys.b ω - Sys.path ρ y BY ω Sys.r)|) ≤ Sys.delta := by
    refine (E_mono fun ω => ?_).trans
      (Sys.terminal_avg hρ0 hρ1' BX {x} (Finset.singleton_nonempty x))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbu y BY Sys.r ω)
  have hP0 := Sys.E_P0_ge hρ0 hρ1' hr x y z BX BY hxz hyz hxy hzX hzY hyX hxY hXY
  -- the pathwise inequality
  have hpath : ∀ ω, (Sys.b ω - Sys.path ρ x BX ω 0) * (Sys.b ω - Sys.path ρ y BY ω 0) ≤
      H * (∑ s ∈ range Sys.r, (Sys.b ω - Zavg Sys.D ρ {y} BY (s + 1 - 1) ω) * gX s ω)
      + H * (∑ s ∈ range Sys.r, (Sys.b ω - Zavg Sys.D ρ {x} BX (s + 1 - 0) ω) * gY s ω)
      + |(Sys.b ω - Sys.path ρ x BX ω Sys.r) * (Sys.b ω - Sys.path ρ y BY ω Sys.r)|
      + H⁻¹ * vari (Sys.path ρ x BX ω) Sys.r + H⁻¹ * vari (Sys.path ρ y BY ω) Sys.r := by
    intro ω
    have h := capped_path (Sys.b ω) (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) hH (hP ω) Sys.r
    have e : ∑ s ∈ range Sys.r, cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1) *
          ((Sys.b ω - Sys.path ρ y BY ω s) * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s)
            + (Sys.b ω - Sys.path ρ x BX ω (s + 1))
              * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s))
        = H * (∑ s ∈ range Sys.r, (Sys.b ω - Zavg Sys.D ρ {y} BY (s + 1 - 1) ω) * gX s ω)
          + H * (∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ {x} BX (s + 1 - 0) ω) * gY s ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      show cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1) *
          ((Sys.b ω - Sys.path ρ y BY ω s) * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s)
            + (Sys.b ω - Sys.path ρ x BX ω (s + 1))
              * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s))
        = H * ((Sys.b ω - Sys.path ρ y BY ω s)
              * (cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
                * (Sys.path ρ x BX ω (s + 1) - Sys.path ρ x BX ω s) / H))
          + H * ((Sys.b ω - Sys.path ρ x BX ω (s + 1))
              * (cap H (Sys.path ρ x BX ω) (Sys.path ρ y BY ω) (s + 1)
                * (Sys.path ρ y BY ω (s + 1) - Sys.path ρ y BY ω s) / H))
      field_simp
    rw [e] at h
    linarith
  have hE := E_mono hpath
  rw [E_add, E_add, E_add, E_add, E_const_mul, E_const_mul, E_const_mul, E_const_mul] at hE
  have hi : 0 < H⁻¹ := inv_pos.mpr hH
  have h1 := abs_le.mp hT1
  have h2 := abs_le.mp hT2
  set W' := Wbound p ρ C Sys.eps m ^ (1 / p) with hW'
  have hA : H * E (fun ω => ∑ s ∈ range Sys.r,
      (Sys.b ω - Zavg Sys.D ρ {y} BY (s + 1 - 1) ω) * gX s ω) ≤ H * (Sys.eps + W') :=
    mul_le_mul_of_nonneg_left h1.2 hH.le
  have hB : H * E (fun ω => ∑ s ∈ range Sys.r,
      (Sys.b ω - Zavg Sys.D ρ {x} BX (s + 1 - 0) ω) * gY s ω) ≤ H * (Sys.eps + W') :=
    mul_le_mul_of_nonneg_left h2.2 hH.le
  have hCX : H⁻¹ * E (fun ω => vari (Sys.path ρ x BX ω) Sys.r) ≤ H⁻¹ * (Sys.r * W') :=
    mul_le_mul_of_nonneg_left hVX hi.le
  have hCY : H⁻¹ * E (fun ω => vari (Sys.path ρ y BY ω) Sys.r) ≤ H⁻¹ * (Sys.r * W') :=
    mul_le_mul_of_nonneg_left hVY hi.le
  have e : 2 * (Sys.r : ℝ) * W' / H = H⁻¹ * (Sys.r * W') + H⁻¹ * (Sys.r * W') := by
    field_simp
    ring
  rw [e]
  linarith

end System

end Coin13
