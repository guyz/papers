module
public import Coin13.EfficientPaths

@[expose] public section

/-!
# Finite grids, rounded powers and uniform thresholds

* `Grid N x`: the real `x` is an integer multiple of `1 / N`.
* `qfloor p Nq`: the power `phi p` rounded down to the grid `1 / Nq`.  It satisfies
  `Approx p (1 / Nq)`.
* `thrEvent w N U`: the accumulated weight crosses the threshold `(U + 1) / N`.
* `thr_layer`: for weights on the grid `1 / N`, a uniform threshold `(U + 1) / N` with
  `U < N` stops in round `s + 1` with probability exactly `w s`.  This finite identity
  replaces the layer-cake integral over all real thresholds.
* For an inclusion probability `ρ = a / v` the fallback averages over `m` optional labels
  lie on the grid `1 / v ^ m`, and so do the tests built from them, up to the factors of
  the cap and of the rounded power.
-/

namespace Coin13

open Finset

/-- `x` is an integer multiple of `1 / N`. -/
def Grid (N : ℕ) (x : ℝ) : Prop := ∃ k : ℤ, x = k / N

namespace Grid

variable {N M : ℕ} {x y : ℝ}

theorem zero (N : ℕ) : Grid N 0 := ⟨0, by simp⟩

theorem one (hN : 0 < N) : Grid N 1 := by
  refine ⟨N, ?_⟩
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Int.cast_natCast, div_self h]

theorem of_bit (hN : 0 < N) (h : x = 0 ∨ x = 1) : Grid N x := by
  rcases h with h | h
  · rw [h]
    exact zero N
  · rw [h]
    exact one hN

theorem add (hx : Grid N x) (hy : Grid N y) : Grid N (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [Int.cast_add, add_div]⟩

theorem neg (hx : Grid N x) : Grid N (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by rw [Int.cast_neg, neg_div]⟩

theorem sub (hx : Grid N x) (hy : Grid N y) : Grid N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem abs (hx : Grid N x) : Grid N |x| := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨|a|, by rw [Int.cast_abs, abs_div, Nat.abs_cast]⟩

theorem pos_part (hx : Grid N x) : Grid N (max x 0) := by
  rcases le_total 0 x with h | h
  · rwa [max_eq_left h]
  · rw [max_eq_right h]
    exact zero N

theorem mul (hx : Grid N x) (hy : Grid M y) : Grid (N * M) (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]⟩

theorem scale (hx : Grid N x) {k : ℕ} (hk : 0 < k) : Grid (N * k) x := by
  obtain ⟨a, rfl⟩ := hx
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact ⟨a * k, by rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ h]⟩

theorem of_dvd (hx : Grid N x) (hM : 0 < M) (h : N ∣ M) : Grid M x := by
  obtain ⟨k, rfl⟩ := h
  refine hx.scale (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [h0, Nat.mul_zero] at hM
  exact lt_irrefl 0 hM

theorem div_nat (hx : Grid N x) (H : ℕ) : Grid (N * H) (x / H) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a, by rw [Nat.cast_mul, div_div]⟩

theorem sum {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ a ∈ s, Grid N (f a)) :
    Grid N (∑ a ∈ s, f a) :=
  Finset.sum_induction f (Grid N) (fun _ _ => add) (zero N) h

theorem half : Grid 2 (1 / 2) := ⟨1, by norm_num⟩

/-- A nonnegative grid point has a natural numerator. -/
theorem exists_nat (hN : 0 < N) (hx : Grid N x) (h0 : 0 ≤ x) : ∃ k : ℕ, x = k / N := by
  obtain ⟨a, rfl⟩ := hx
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha' : 0 ≤ a := by
    by_contra hneg
    have h1 : (a : ℝ) < 0 := by exact_mod_cast (not_le.mp hneg)
    exact absurd h0 (not_le.mpr (div_neg_of_neg_of_pos h1 hN'))
  lift a to ℕ using ha'
  exact ⟨a, by rw [Int.cast_natCast]⟩

end Grid

/-! ### The rounded power -/

/-- The power `phi p` rounded down to the grid `1 / Nq`. -/
noncomputable def qfloor (p : ℝ) (Nq : ℕ) (u : ℝ) : ℝ := (⌊(Nq : ℝ) * phi p u⌋ : ℝ) / Nq

theorem grid_qfloor (p : ℝ) (Nq : ℕ) (u : ℝ) : Grid Nq (qfloor p Nq u) := ⟨_, rfl⟩

/-- Rounding down to the grid `1 / Nq` changes `phi p` by at most `1 / Nq` and keeps the
bound by one. -/
theorem approx_qfloor {p : ℝ} (hp : 1 ≤ p) {Nq : ℕ} (hN : 0 < Nq) :
    Approx p (1 / Nq) (qfloor p Nq) where
  le_one := by
    intro u hu
    have hN' : (0 : ℝ) < Nq := Nat.cast_pos.mpr hN
    have hphi := abs_le.mp (abs_phi_le_one hp hu)
    have hy2 : (Nq : ℝ) * phi p u ≤ Nq := mul_le_of_le_one_right hN'.le hphi.2
    have hy1 : -(Nq : ℝ) ≤ (Nq : ℝ) * phi p u := by
      have := mul_le_mul_of_nonneg_left hphi.1 hN'.le
      linarith
    unfold qfloor
    rw [abs_div, abs_of_pos hN', div_le_one hN', abs_le]
    constructor
    · have h1 : ((-(Nq : ℤ) : ℤ) : ℝ) ≤ (Nq : ℝ) * phi p u := by
        push_cast
        exact hy1
      have h3 : ((-(Nq : ℤ) : ℤ) : ℝ) ≤ ((⌊(Nq : ℝ) * phi p u⌋ : ℤ) : ℝ) :=
        Int.cast_le.mpr (Int.le_floor.mpr h1)
      push_cast at h3
      exact h3
    · exact (Int.floor_le _).trans hy2
  close := by
    intro u _
    have hN' : (0 : ℝ) < Nq := Nat.cast_pos.mpr hN
    have h1 := Int.floor_le ((Nq : ℝ) * phi p u)
    have h2 := Int.lt_floor_add_one ((Nq : ℝ) * phi p u)
    have e : qfloor p Nq u - phi p u
        = ((⌊(Nq : ℝ) * phi p u⌋ : ℝ) - (Nq : ℝ) * phi p u) / Nq := by
      unfold qfloor
      field_simp
    rw [e, abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
    constructor <;> linarith

/-! ### Uniform thresholds on a grid -/

/-- Between two grid points `A ≤ B` of `[0, 1]` there are exactly `N (B - A)` thresholds
`(U + 1) / N`, `U < N`, in the interval `(A, B]`. -/
theorem thr_count {N : ℕ} (hN : 0 < N) {A B : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1)
    (hA : Grid N A) (hB : Grid N B) :
    ∑ U ∈ range N, (if A < ((U : ℝ) + 1) / N ∧ ((U : ℝ) + 1) / N ≤ B then (1 : ℝ) else 0)
      = N * (B - A) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨a, rfl⟩ := hA.exists_nat hN hA0
  obtain ⟨b, rfl⟩ := hB.exists_nat hN (hA0.trans hAB)
  have hab : a ≤ b := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hN').mp hAB)
  have hbN : b ≤ N := Nat.cast_le.mp ((div_le_one hN').mp hB1)
  have hcond : ∀ U : ℕ, ((a : ℝ) / N < ((U : ℝ) + 1) / N ∧ ((U : ℝ) + 1) / N ≤ (b : ℝ) / N)
      ↔ (a ≤ U ∧ U < b) := by
    intro U
    rw [div_lt_div_iff_of_pos_right hN', div_le_div_iff_of_pos_right hN']
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : a < U + 1 := by exact_mod_cast h1
      have h2' : U + 1 ≤ b := by exact_mod_cast h2
      omega
    · rintro ⟨h1, h2⟩
      have h1' : a < U + 1 := by omega
      have h2' : U + 1 ≤ b := by omega
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  have hfil : (range N).filter (fun U => a ≤ U ∧ U < b) = Finset.Ico a b := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨by omega, h⟩
  simp only [hcond]
  rw [Finset.sum_boole, hfil, Nat.card_Ico, Nat.cast_sub hab]
  field_simp

section Threshold

variable {Ω : Type*}

/-- The accumulated weight crosses the threshold `(U + 1) / N` in round `s + 1`. -/
def thrEvent (w : ℕ → Ω → ℝ) (N U : ℕ) (s : ℕ) (ω : Ω) : Prop :=
  ∑ j ∈ range s, w j ω < ((U : ℝ) + 1) / N ∧ ((U : ℝ) + 1) / N ≤ ∑ j ∈ range (s + 1), w j ω

/-- A threshold is crossed in at most one round. -/
theorem thrEvent_excl {w : ℕ → Ω → ℝ} (hw0 : ∀ s ω, 0 ≤ w s ω) (N U : ℕ) (ω : Ω)
    (s s' : ℕ) (h : thrEvent w N U s ω) (h' : thrEvent w N U s' ω) : s = s' := by
  have hmono : ∀ k k' : ℕ, k ≤ k' → ∑ j ∈ range k, w j ω ≤ ∑ j ∈ range k', w j ω :=
    fun k k' hkk' =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkk') (fun j _ _ => hw0 j ω)
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd (lt_of_le_of_lt (h.2.trans (hmono (s + 1) s' hlt)) h'.1) (lt_irrefl _)
  · exact heq
  · exact absurd (lt_of_le_of_lt (h'.2.trans (hmono (s' + 1) s hgt)) h.1) (lt_irrefl _)

/-- The event of round `s + 1` reads the weights of the rounds up to `s + 1` only. -/
theorem thrEvent_congr {w : ℕ → Ω → ℝ} {N U s : ℕ} {ω ω' : Ω}
    (h : ∀ j, j ≤ s → w j ω = w j ω') : thrEvent w N U s ω ↔ thrEvent w N U s ω' := by
  have e1 : ∑ j ∈ range s, w j ω = ∑ j ∈ range s, w j ω' :=
    Finset.sum_congr rfl fun j hj => h j (by have := Finset.mem_range.mp hj; omega)
  have e2 : ∑ j ∈ range (s + 1), w j ω = ∑ j ∈ range (s + 1), w j ω' :=
    Finset.sum_congr rfl fun j hj => h j (by have := Finset.mem_range.mp hj; omega)
  unfold thrEvent
  rw [e1, e2]

/-- **The finite threshold identity.**  For weights on the grid `1 / N` with total mass at
most one, the average over the `N` thresholds of the stopped quantity is the weighted
sum. -/
theorem thr_layer [Fintype Ω] (r : ℕ) {N : ℕ} (hN : 0 < N) (X w : ℕ → Ω → ℝ)
    (hw0 : ∀ s ω, 0 ≤ w s ω) (hw1 : ∀ ω, ∑ s ∈ range r, w s ω ≤ 1)
    (hgrid : ∀ s ω, Grid N (w s ω)) [∀ U s ω, Decidable (thrEvent w N U s ω)] :
    (∑ U ∈ range N, E (fun ω => ∑ s ∈ range r, if thrEvent w N U s ω then X s ω else 0)) / N
      = E (fun ω => ∑ s ∈ range r, X s ω * w s ω) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt : ∀ ω, ∑ U ∈ range N, ∑ s ∈ range r, (if thrEvent w N U s ω then X s ω else 0)
      = N * ∑ s ∈ range r, X s ω * w s ω := by
    intro ω
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have hA0 : 0 ≤ ∑ j ∈ range s, w j ω := Finset.sum_nonneg fun j _ => hw0 j ω
    have hsucc : ∑ j ∈ range (s + 1), w j ω = ∑ j ∈ range s, w j ω + w s ω :=
      Finset.sum_range_succ _ _
    have hAB : ∑ j ∈ range s, w j ω ≤ ∑ j ∈ range (s + 1), w j ω := by
      rw [hsucc]
      linarith [hw0 s ω]
    have hB1 : ∑ j ∈ range (s + 1), w j ω ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs')
        (fun j _ _ => hw0 j ω)).trans (hw1 ω)
    have hcount := thr_count hN hA0 hAB hB1 (Grid.sum _ _ fun j _ => hgrid j ω)
      (Grid.sum _ _ fun j _ => hgrid j ω)
    have e : ∀ U ∈ range N, (if thrEvent w N U s ω then X s ω else 0)
        = X s ω * (if (∑ j ∈ range s, w j ω < ((U : ℝ) + 1) / N
            ∧ ((U : ℝ) + 1) / N ≤ ∑ j ∈ range (s + 1), w j ω) then (1 : ℝ) else 0) := by
      intro U _
      by_cases h : thrEvent w N U s ω
      · have h' : ∑ j ∈ range s, w j ω < ((U : ℝ) + 1) / N
            ∧ ((U : ℝ) + 1) / N ≤ ∑ j ∈ range (s + 1), w j ω := h
        rw [ite_eq_left h, ite_eq_left h', mul_one]
      · have h' : ¬(∑ j ∈ range s, w j ω < ((U : ℝ) + 1) / N
            ∧ ((U : ℝ) + 1) / N ≤ ∑ j ∈ range (s + 1), w j ω) := h
        rw [ite_eq_right h, ite_eq_right h', mul_zero]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hcount, hsucc]
    ring
  have hsum := E_sum (range N)
    (fun U ω => ∑ s ∈ range r, if thrEvent w N U s ω then X s ω else 0)
  rw [← hsum, E_congr hpt, E_const_mul]
  field_simp

end Threshold

/-! ### Grids of the fallback averages and of the tests -/

section Tests

variable {ι : Type*} {T : ι → Type*}

theorem grid_ztest {N : ℕ} {f : (∀ i, T i) → ℝ} (hf : ∀ ω, Grid N (f ω)) (s : ℕ)
    (ω : ∀ i, T i) : Grid N (ztest f s ω) := by
  show Grid N (if s = 0 then f ω else 0)
  split_ifs
  · exact hf ω
  · exact Grid.zero N

theorem grid_wind {N : ℕ} (hN : 0 < N) (s0 s : ℕ) (ω : ∀ i, T i) :
    Grid N (wind s0 s ω : ℝ) := by
  show Grid N (if s = s0 then (1 : ℝ) else 0)
  split_ifs
  · exact Grid.one hN
  · exact Grid.zero N

end Tests

namespace Fallback

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
  (F : Fallback ι T)

theorem grid_D {N : ℕ} (hN : 0 < N) (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) :
    Grid N (F.D S t ω) :=
  Grid.of_bit hN (F.D_bit S t ω)

/-- For `ρ = a / v` a fallback average over `m` optional labels lies on the grid
`1 / v ^ m`. -/
theorem grid_Zavg (a : ℕ) {v : ℕ} (hv : 0 < v) :
    ∀ (l : List ι) (G : Finset ι) (t : ℕ) (ω : ∀ i, T i),
      Grid (v ^ l.length) (Zavg F.D ((a : ℝ) / v) G l t ω) := by
  intro l
  induction l with
  | nil =>
    intro G t ω
    exact F.grid_D (pow_pos hv _) G t ω
  | cons i l ih =>
    intro G t ω
    obtain ⟨k1, h1⟩ := ih G t ω
    obtain ⟨k2, h2⟩ := ih (insert i G) t ω
    refine ⟨((v : ℤ) - a) * k1 + a * k2, ?_⟩
    have hv' : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
    simp only [Zavg]
    rw [h1, h2, List.length_cons, pow_succ]
    push_cast
    field_simp

theorem grid_path (a : ℕ) {v : ℕ} (hv : 0 < v) (u : ι) (B : List ι) (ω : ∀ i, T i) (t : ℕ) :
    Grid (v ^ B.length) (F.path ((a : ℝ) / v) u B ω t) :=
  F.grid_Zavg a hv B {u} t ω

theorem grid_wcap (a : ℕ) {v : ℕ} (hv : 0 < v) (H : ℕ) (u : ι) (B : List ι) (s : ℕ)
    (ω : ∀ i, T i) : Grid (v ^ B.length * H) (F.wcap (H : ℝ) ((a : ℝ) / v) u B s ω) := by
  show Grid (v ^ B.length * H) (capw (H : ℝ) (F.path ((a : ℝ) / v) u B ω) s / (H : ℝ))
  refine Grid.div_nat ?_ H
  unfold capw
  split_ifs
  · exact ((F.grid_path a hv u B ω (s + 1)).sub (F.grid_path a hv u B ω s)).abs
  · exact Grid.zero _

theorem grid_gcap (a : ℕ) {v : ℕ} (hv : 0 < v) (H : ℕ) (u : ι) (B : List ι) (u' : ι)
    (B' : List ι) (s : ℕ) (ω : ∀ i, T i) :
    Grid (v ^ B.length * H) (F.gcap (H : ℝ) ((a : ℝ) / v) u B u' B' s ω) := by
  show Grid (v ^ B.length * H)
    (cap (H : ℝ) (F.path ((a : ℝ) / v) u B ω) (F.path ((a : ℝ) / v) u' B' ω) (s + 1)
      * (F.path ((a : ℝ) / v) u B ω (s + 1) - F.path ((a : ℝ) / v) u B ω s) / (H : ℝ))
  refine Grid.div_nat ?_ H
  unfold cap
  split_ifs
  · rw [one_mul]
    exact (F.grid_path a hv u B ω (s + 1)).sub (F.grid_path a hv u B ω s)
  · rw [zero_mul]
    exact Grid.zero _

theorem grid_mtest {Nw Nq : ℕ} {q : ℝ → ℝ} (hq : ∀ u, Grid Nq (q u))
    {w : ℕ → (∀ i, T i) → ℝ} (hw : ∀ s ω, Grid Nw (w s ω)) (ρ : ℝ) (G G' : Finset ι)
    (l : List ι) (d d' s : ℕ) (ω : ∀ i, T i) :
    Grid (Nw * Nq) (F.mtest q ρ G G' l d d' w s ω) :=
  (hw s ω).mul (hq _)

end Fallback

end Coin13
