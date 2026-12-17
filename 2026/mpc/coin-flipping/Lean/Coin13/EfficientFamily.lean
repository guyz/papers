module
public import Coin13.EfficientGrid
public import Coin13.Rate

@[expose] public section

/-!
# The listed experiments are finite, explicit and runnable

For the list `Fallback.pathExps` of the two-path argument this file proves three facts.

* `Exp.WF`: every test takes values on one common grid `1 / effGrid m v H Nq` and has total
  absolute mass at most one (`Fallback.pathExps_wf`).
* `Exp.Sound`: the honest party survives, the offset is `0` or `1`, every continuation
  output that the test of round `s + 1` reads belongs to a set without the honest party and
  to a cutoff of at most `s + 1`, and the test is a function of these outputs
  (`Fallback.pathExps_sound`).  A sound test is computable by the coalition (`Exp.Sound.obs`).
* Counts: the list has `2 + 2 ^ (m + 1) * (2 + m * (r + 1))` experiments
  (`Fallback.length_pathExps`) and the test of round `s + 1` reads at most
  `2 ^ (m + 1) * (s + 2)` continuation outputs (`Fallback.pathExps_queries`).
-/

namespace Coin13

open Finset

theorem length_flatMap_const {α β : Type*} (f : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) : ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const f c hf l,
      List.length_cons]
    ring

theorem length_pathQ {ι : Type*} [DecidableEq ι] (u : ι) (B : List ι) (k : ℕ) :
    (pathQ u B k).length = (k + 1) * 2 ^ B.length := by
  unfold pathQ
  rw [length_flatMap_const _ (2 ^ B.length) (fun t => length_cubeQ {u} B t),
    List.length_range]

theorem rho_mem {a v : ℕ} (hv : 0 < v) (hav : a ≤ v) :
    0 ≤ (a : ℝ) / v ∧ (a : ℝ) / v ≤ 1 := by
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  exact ⟨div_nonneg (Nat.cast_nonneg a) hv'.le, (div_le_one hv').mpr (Nat.cast_le.mpr hav)⟩

/-- The common grid of all tests: `ρ = a / v`, `m` optional labels per block, cap `H` and
rounding denominator `Nq`. -/
def effGrid (m v H Nq : ℕ) : ℕ := 2 * (v ^ m * H) * Nq

theorem effGrid_pos {m v H Nq : ℕ} (hv : 0 < v) (hH : 0 < H) (hNq : 0 < Nq) :
    0 < effGrid m v H Nq :=
  Nat.mul_pos (Nat.mul_pos Nat.two_pos (Nat.mul_pos (pow_pos hv m) hH)) hNq

theorem effGrid_dvd_two (m v H Nq : ℕ) : v ^ m * 2 ∣ effGrid m v H Nq :=
  Dvd.intro (H * Nq) (by unfold effGrid; ring)

theorem effGrid_dvd_cap (m v H Nq : ℕ) : v ^ m * H * Nq ∣ effGrid m v H Nq :=
  Dvd.intro 2 (by unfold effGrid; ring)

theorem effGrid_dvd_q (m v H Nq : ℕ) : Nq ∣ effGrid m v H Nq :=
  Dvd.intro_left (2 * (v ^ m * H)) rfl

section WF

variable {ι : Type*} {T : ι → Type*}

/-- The test of the experiment takes values on the grid `1 / N` and has total absolute mass
at most one over the `r` rounds. -/
structure Exp.WF (r N : ℕ) (x : Exp ι T) : Prop where
  grid : ∀ s ω, Grid N (x.g s ω)
  mass : ∀ ω, ∑ s ∈ range r, |x.g s ω| ≤ 1

theorem Exp.WF.of_dvd {r N M : ℕ} {x : Exp ι T} (h : x.WF r N) (hM : 0 < M) (hd : N ∣ M) :
    x.WF r M :=
  ⟨fun s ω => (h.grid s ω).of_dvd hM hd, h.mass⟩

end WF

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-- The coalition of everybody except `x.i` can run the experiment: the honest party is
among the survivors, the offset is `0` or `1`, each continuation output read in round
`s + 1` belongs to a set without the honest party and to a cutoff of at most `s + 1`, and
the test is a function of the outputs it reads. -/
structure Exp.Sound (F : Fallback ι T) (x : Exp ι T) : Prop where
  mem : x.i ∈ x.S
  off : x.d ≤ 1
  query : ∀ s, ∀ c ∈ x.Q s, x.i ∉ c.1 ∧ c.2 ≤ s + 1
  dep : ∀ s ω ω', (∀ c ∈ x.Q s, F.D c.1 c.2 ω = F.D c.1 c.2 ω') → x.g s ω = x.g s ω'

/-- The test of a sound experiment is computable by the coalition after round `s + 1`. -/
theorem Exp.Sound.obs {F : Fallback ι T} {x : Exp ι T} (h : x.Sound F) (s : ℕ) :
    Obs F.same x.i (s + 1) (x.g s) := by
  intro ω ω' hind
  refine h.dep s ω ω' fun c hc => ?_
  obtain ⟨hi, ht⟩ := h.query s c hc
  refine F.D_local c.1 c.2 ω ω' (fun j hj => hind.1 j (fun hji => hi ?_))
    (F.same_mono ht hind.2)
  rw [← hji]
  exact hj

namespace Fallback

variable (F : Fallback ι T)

/-! ### The tests are functions of the listed continuation outputs -/

theorem wcap_dep (H ρ : ℝ) (u : ι) (B : List ι) (s : ℕ) (ω ω' : ∀ i, T i)
    (h : ∀ c ∈ pathQ u B (s + 1), F.D c.1 c.2 ω = F.D c.1 c.2 ω') :
    F.wcap H ρ u B s ω = F.wcap H ρ u B s ω' := by
  have hf := F.path_dep (ρ := ρ) u B (s + 1) ω ω' h
  show capw H (F.path ρ u B ω) s / H = capw H (F.path ρ u B ω') s / H
  rw [capw_congr hf]

theorem gcap_dep (H ρ : ℝ) (u : ι) (B : List ι) (u' : ι) (B' : List ι) (s : ℕ)
    (ω ω' : ∀ i, T i)
    (h : ∀ c ∈ pathQ u B (s + 1) ++ pathQ u' B' (s + 1), F.D c.1 c.2 ω = F.D c.1 c.2 ω') :
    F.gcap H ρ u B u' B' s ω = F.gcap H ρ u B u' B' s ω' := by
  have hf := F.path_dep (ρ := ρ) u B (s + 1) ω ω'
    (fun c hc => h c (List.mem_append_left _ hc))
  have hg := F.path_dep (ρ := ρ) u' B' (s + 1) ω ω'
    (fun c hc => h c (List.mem_append_right _ hc))
  show cap H (F.path ρ u B ω) (F.path ρ u' B' ω) (s + 1)
        * (F.path ρ u B ω (s + 1) - F.path ρ u B ω s) / H
      = cap H (F.path ρ u B ω') (F.path ρ u' B' ω') (s + 1)
        * (F.path ρ u B ω' (s + 1) - F.path ρ u B ω' s) / H
  rw [cap_congr hf hg, hf (s + 1) le_rfl, hf s (Nat.le_succ s)]

theorem mtest_dep (q : ℝ → ℝ) (ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (Qw : ℕ → List (Finset ι × ℕ)) (s : ℕ) (ω ω' : ∀ i, T i)
    (hw : (∀ c ∈ Qw s, F.D c.1 c.2 ω = F.D c.1 c.2 ω') → w s ω = w s ω')
    (h : ∀ c ∈ mQ Qw G G' l d d' s, F.D c.1 c.2 ω = F.D c.1 c.2 ω') :
    F.mtest q ρ G G' l d d' w s ω = F.mtest q ρ G G' l d d' w s ω' := by
  have h' : ∀ c ∈ Qw s ++ cubeQ G l (s + 1 - d) ++ cubeQ G' l (s + 1 - d'),
      F.D c.1 c.2 ω = F.D c.1 c.2 ω' := h
  have h1 : w s ω = w s ω' :=
    hw fun c hc => h' c (List.mem_append_left _ (List.mem_append_left _ hc))
  have h2 := F.Zdiff_dep (ρ := ρ) G G' l d d' s ω ω' (fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact h' c (List.mem_append_left _ (List.mem_append_right _ hc))
    · exact h' c (List.mem_append_right _ hc))
  show w s ω * q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
    = w s ω' * q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω')
  rw [h1, h2]

/-! ### Soundness -/

theorem momentExps_sound {q : ℝ → ℝ} {ρ : ℝ} {d d' : ℕ} (hd : d ≤ 1) (hd' : d' ≤ 1)
    {w : ℕ → (∀ i, T i) → ℝ} {Qw : ℕ → List (Finset ι × ℕ)}
    (hwdep : ∀ s ω ω', (∀ c ∈ Qw s, F.D c.1 c.2 ω = F.D c.1 c.2 ω') → w s ω = w s ω') :
    ∀ (l : List ι) (G G' : Finset ι), l.Nodup → (∀ j ∈ l, j ∉ G) → (∀ j ∈ l, j ∉ G') →
      (∀ s, ∀ c ∈ Qw s, (∀ j ∈ l, j ∉ c.1) ∧ c.2 ≤ s + 1) →
      ∀ x ∈ F.momentExps q ρ d d' w Qw l G G', x.Sound F := by
  intro l
  induction l with
  | nil =>
    intro G G' _ _ _ _ x hx
    rw [F.momentExps_nil] at hx
    simp at hx
  | cons i l ih =>
    intro G G' hnd hG hG' hQ
    obtain ⟨hil, hndl⟩ := List.nodup_cons.mp hnd
    have hiG : i ∉ G := hG i List.mem_cons_self
    have hiG' : i ∉ G' := hG' i List.mem_cons_self
    have hquery : ∀ s, ∀ c ∈ mQ Qw G G' l d d' s, i ∉ c.1 ∧ c.2 ≤ s + 1 := by
      intro s c hc
      have hc' : c ∈ Qw s ++ cubeQ G l (s + 1 - d) ++ cubeQ G' l (s + 1 - d') := hc
      rcases List.mem_append.mp hc' with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact ⟨(hQ s c hc).1 i List.mem_cons_self, (hQ s c hc).2⟩
        · obtain ⟨h1, h2⟩ := mem_cubeQ.mp hc
          refine ⟨fun hic => ?_, by omega⟩
          rcases mem_of_mem_cube h1 hic with h | h
          · exact hiG h
          · exact hil h
      · obtain ⟨h1, h2⟩ := mem_cubeQ.mp hc
        refine ⟨fun hic => ?_, by omega⟩
        rcases mem_of_mem_cube h1 hic with h | h
        · exact hiG' h
        · exact hil h
    have hdep : ∀ s ω ω', (∀ c ∈ mQ Qw G G' l d d' s, F.D c.1 c.2 ω = F.D c.1 c.2 ω') →
        F.mtest q ρ G G' l d d' w s ω = F.mtest q ρ G G' l d d' w s ω' :=
      fun s ω ω' h => F.mtest_dep q ρ G G' l d d' w Qw s ω ω' (hwdep s ω ω') h
    have hQl : ∀ s, ∀ c ∈ Qw s, (∀ j ∈ l, j ∉ c.1) ∧ c.2 ≤ s + 1 := fun s c hc =>
      ⟨fun j hj => (hQ s c hc).1 j (List.mem_cons_of_mem _ hj), (hQ s c hc).2⟩
    refine F.forall_momentExps_cons.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      exact ⟨subset_of_mem_cube hS (Finset.mem_insert_self i G), hd, hquery, hdep⟩
    · intro S hS
      exact ⟨subset_of_mem_cube hS (Finset.mem_insert_self i G'), hd', hquery, hdep⟩
    · exact ih G G' hndl (fun j hj => hG j (List.mem_cons_of_mem _ hj))
        (fun j hj => hG' j (List.mem_cons_of_mem _ hj)) hQl
    · refine ih (insert i G) (insert i G') hndl ?_ ?_ hQl
      · intro j hj hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · rw [h] at hj
          exact hil hj
        · exact hG j (List.mem_cons_of_mem _ hj) h
      · intro j hj hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · rw [h] at hj
          exact hil hj
        · exact hG' j (List.mem_cons_of_mem _ hj) h

theorem zeroExps_sound (ρ : ℝ) (u z : ι) (B : List ι) (huz : u ≠ z) (hzB : z ∉ B) :
    ∀ x ∈ F.zeroExps ρ u z B, x.Sound F := by
  refine F.forall_zeroExps.mpr ⟨?_, ?_⟩
  · intro S hS
    refine ⟨subset_of_mem_cube hS (Finset.mem_singleton_self u), le_rfl, ?_, ?_⟩
    · intro s c hc
      have hc' : c ∈ ([] : List (Finset ι × ℕ)) := hc
      simp at hc'
    · intro s ω ω' _
      rfl
  · refine ⟨Finset.mem_singleton_self z, le_rfl, ?_, ?_⟩
    · intro s c hc
      have hc' : c ∈ cubeQ {u} B 0 := hc
      obtain ⟨h1, h2⟩ := mem_cubeQ.mp hc'
      refine ⟨fun hzc => ?_, by omega⟩
      rcases mem_of_mem_cube h1 hzc with h | h
      · exact huz (Finset.mem_singleton.mp h).symm
      · exact hzB h
    · intro s ω ω' h
      have h' : ∀ c ∈ cubeQ {u} B 0, F.D c.1 c.2 ω = F.D c.1 c.2 ω' := h
      have e : F.path ρ u B ω 0 = F.path ρ u B ω' 0 := F.Zavg_dep B {u} 0 ω ω' h'
      show (if s = 0 then F.path ρ u B ω 0 - 1 / 2 else 0)
        = (if s = 0 then F.path ρ u B ω' 0 - 1 / 2 else 0)
      rw [e]

theorem crossExps_sound (q : ℝ → ℝ) (ρ H : ℝ) (u : ι) (BU : List ι) (u' : ι)
    (BU' : List ι) (z : ι) {d : ℕ} (hd : d ≤ 1) (hzu : z ≠ u) (hzU : z ∉ BU)
    (hzu' : z ≠ u') (hzU' : z ∉ BU') (huU' : u ∉ BU') (hu'U' : u' ∉ BU')
    (hnd : BU'.Nodup) (hdisj : ∀ j ∈ BU', j ∉ BU) :
    ∀ x ∈ F.crossExps q ρ H u BU u' BU' z d, x.Sound F := by
  refine F.forall_crossExps.mpr ⟨?_, ?_⟩
  · intro S hS
    refine ⟨subset_of_mem_cube hS (Finset.mem_insert_self z {u'}), hd, ?_, ?_⟩
    · intro s c hc
      have hc' : c ∈ pathQ u BU (s + 1) ++ pathQ u' BU' (s + 1) := hc
      rcases List.mem_append.mp hc' with hc | hc
      · obtain ⟨h1, h2⟩ := mem_pathQ.mp hc
        refine ⟨fun hzc => ?_, h2⟩
        rcases mem_of_mem_cube h1 hzc with h | h
        · exact hzu (Finset.mem_singleton.mp h)
        · exact hzU h
      · obtain ⟨h1, h2⟩ := mem_pathQ.mp hc
        refine ⟨fun hzc => ?_, h2⟩
        rcases mem_of_mem_cube h1 hzc with h | h
        · exact hzu' (Finset.mem_singleton.mp h)
        · exact hzU' h
    · intro s ω ω' h
      exact F.gcap_dep H ρ u BU u' BU' s ω ω' h
  · refine F.momentExps_sound hd hd (fun s ω ω' h => F.wcap_dep H ρ u BU s ω ω' h) BU'
      (insert z {u'}) {u'} hnd ?_ ?_ ?_
    · intro j hj hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h] at hj
        exact hzU' hj
      · rw [Finset.mem_singleton.mp h] at hj
        exact hu'U' hj
    · intro j hj hmem
      rw [Finset.mem_singleton.mp hmem] at hj
      exact hu'U' hj
    · intro s c hc
      obtain ⟨h1, h2⟩ := mem_pathQ.mp hc
      refine ⟨fun j hj hjc => ?_, h2⟩
      rcases mem_of_mem_cube h1 hjc with h | h
      · rw [Finset.mem_singleton.mp h] at hj
        exact huU' hj
      · exact hdisj j hj h

theorem incrExps_sound (q : ℝ → ℝ) (ρ : ℝ) (u : ι) (B : List ι) (hnd : B.Nodup)
    (huB : u ∉ B) : ∀ x ∈ F.incrExps q ρ u B, x.Sound F := by
  refine F.forall_incrExps.mpr fun s0 _ => ?_
  refine F.momentExps_sound (Nat.zero_le 1) le_rfl (fun s ω ω' _ => rfl) B {u} {u} hnd
    ?_ ?_ ?_
  · intro j hj hmem
    rw [Finset.mem_singleton.mp hmem] at hj
    exact huB hj
  · intro j hj hmem
    rw [Finset.mem_singleton.mp hmem] at hj
    exact huB hj
  · intro s c hc
    simp at hc

/-- **Every listed experiment is runnable by its coalition.** -/
theorem pathExps_sound (q : ℝ → ℝ) (ρ H : ℝ) {m : ℕ} (b : Blocks ι m) :
    ∀ x ∈ F.pathExps q ρ H b.x b.y b.z b.X b.Y, x.Sound F :=
  F.forall_pathExps.mpr
    ⟨F.zeroExps_sound ρ b.x b.z b.X b.xz b.zx, F.zeroExps_sound ρ b.y b.z b.Y b.yz b.zy,
      F.crossExps_sound q ρ H b.x b.X b.y b.Y b.z le_rfl b.xz.symm b.zx b.yz.symm b.zy b.xy'
        b.yy b.ndY (fun j hj hjX => b.disj j hjX hj),
      F.crossExps_sound q ρ H b.y b.Y b.x b.X b.z (Nat.zero_le 1) b.yz.symm b.zy b.xz.symm
        b.zx b.yx b.xx b.ndX b.disj,
      F.incrExps_sound q ρ b.x b.X b.ndX b.xx, F.incrExps_sound q ρ b.y b.Y b.ndY b.yy⟩

/-! ### Grid and mass -/

theorem momentExps_wf {q : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq1 : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) {Nq Nw : ℕ} (hqg : ∀ u, Grid Nq (q u)) (d d' : ℕ)
    {w : ℕ → (∀ i, T i) → ℝ} (Qw : ℕ → List (Finset ι × ℕ)) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) (hwg : ∀ s ω, Grid Nw (w s ω)) :
    ∀ (l : List ι) (G G' : Finset ι),
      ∀ x ∈ F.momentExps q ρ d d' w Qw l G G', x.WF F.r (Nw * Nq) := by
  intro l
  induction l with
  | nil =>
    intro G G' x hx
    rw [F.momentExps_nil] at hx
    simp at hx
  | cons i l ih =>
    intro G G'
    have hnode : Exp.WF F.r (Nw * Nq)
        (⟨i, G, d, F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩ : Exp ι T) :=
      ⟨fun s ω => F.grid_mtest hqg hwg ρ G G' l d d' s ω, fun ω =>
        (Finset.sum_le_sum fun s _ =>
          F.mtest_abs_le hρ0 hρ1 hq1 G G' l d d' w hw0 s ω).trans (hw1 ω)⟩
    exact F.forall_momentExps_cons.mpr
      ⟨fun S _ => ⟨hnode.grid, hnode.mass⟩, fun S _ => ⟨hnode.grid, hnode.mass⟩, ih G G',
        ih (insert i G) (insert i G')⟩

theorem zeroExps_wf (a : ℕ) {v : ℕ} (hv : 0 < v) (hav : a ≤ v) (u z : ι) (B : List ι)
    {N : ℕ} (hN : 0 < N) (hdvd : v ^ B.length * 2 ∣ N) :
    ∀ x ∈ F.zeroExps ((a : ℝ) / v) u z B, x.WF F.r N := by
  obtain ⟨hρ0, hρ1⟩ := rho_mem hv hav
  refine F.forall_zeroExps.mpr ⟨?_, ?_⟩
  · intro S _
    refine ⟨fun s ω => grid_ztest (fun _ => Grid.one hN) s ω, fun ω => ?_⟩
    exact (sum_abs_ztest_le (fun _ => (1 : ℝ)) F.r ω).trans (le_of_eq abs_one)
  · have hg : ∀ ω, Grid N (F.path ((a : ℝ) / v) u B ω 0 - 1 / 2) := fun ω =>
      (((F.grid_path a hv u B ω 0).scale Nat.two_pos).sub
        (Grid.half.of_dvd (Nat.mul_pos (pow_pos hv _) Nat.two_pos)
          (dvd_mul_left 2 _))).of_dvd hN hdvd
    refine ⟨fun s ω => grid_ztest hg s ω, fun ω => ?_⟩
    · refine (sum_abs_ztest_le (fun ω => F.path ((a : ℝ) / v) u B ω 0 - 1 / 2) F.r ω).trans ?_
      obtain ⟨h1, h2⟩ := F.Zavg_mem hρ0 hρ1 B {u} 0 ω
      show |Zavg F.D ((a : ℝ) / v) {u} B 0 ω - 1 / 2| ≤ 1
      rw [abs_le]
      constructor <;> linarith

theorem crossExps_wf (a : ℕ) {v : ℕ} (hv : 0 < v) (hav : a ≤ v) {H : ℕ} (hH : 0 < H)
    {q : ℝ → ℝ} (hq1 : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) {Nq : ℕ} (hqg : ∀ u, Grid Nq (q u))
    (u : ι) (BU : List ι) (u' : ι) (BU' : List ι) (z : ι) (d : ℕ) {N : ℕ} (hN : 0 < N)
    (hdvd : v ^ BU.length * H * Nq ∣ N) :
    ∀ x ∈ F.crossExps q ((a : ℝ) / v) (H : ℝ) u BU u' BU' z d, x.WF F.r N := by
  obtain ⟨hρ0, hρ1⟩ := rho_mem hv hav
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  refine F.forall_crossExps.mpr ⟨?_, ?_⟩
  · intro S _
    refine ⟨fun s ω => (F.grid_gcap a hv H u BU u' BU' s ω).of_dvd hN
      ((dvd_mul_right _ Nq).trans hdvd), fun ω => ?_⟩
    exact (Finset.sum_le_sum fun s _ =>
      F.abs_gcap_le hH' ((a : ℝ) / v) u BU u' BU' s ω).trans
        (F.sum_wcap_le hH' ((a : ℝ) / v) u BU F.r ω)
  · intro x hx
    exact (F.momentExps_wf hρ0 hρ1 hq1 hqg d d (fun s => pathQ u BU (s + 1))
      (fun s ω => F.wcap_nonneg hH'.le ((a : ℝ) / v) u BU s ω)
      (fun ω => F.sum_wcap_le hH' ((a : ℝ) / v) u BU F.r ω)
      (fun s ω => F.grid_wcap a hv H u BU s ω) BU' _ _ x hx).of_dvd hN hdvd

theorem incrExps_wf {q : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq1 : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) {Nq : ℕ} (hqg : ∀ u, Grid Nq (q u)) (u : ι)
    (B : List ι) {N : ℕ} (hN : 0 < N) (hdvd : Nq ∣ N) :
    ∀ x ∈ F.incrExps q ρ u B, x.WF F.r N := by
  refine F.forall_incrExps.mpr fun s0 _ x hx => ?_
  have h := F.momentExps_wf hρ0 hρ1 hq1 hqg 0 1 (fun _ => []) (wind_nonneg s0)
    (sum_wind_le s0 F.r) (fun s ω => grid_wind Nat.one_pos s0 s ω) B {u} {u} x hx
  exact h.of_dvd hN (by rw [one_mul]; exact hdvd)

/-- **Every listed test lies on the common grid and has mass at most one.** -/
theorem pathExps_wf (a : ℕ) {v : ℕ} (hv : 0 < v) (hav : a ≤ v) {H : ℕ} (hH : 0 < H)
    {q : ℝ → ℝ} (hq1 : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) {Nq : ℕ} (hNq : 0 < Nq)
    (hqg : ∀ u, Grid Nq (q u)) (x y z : ι) (BX BY : List ι) {m : ℕ} (hlX : BX.length = m)
    (hlY : BY.length = m) :
    ∀ e ∈ F.pathExps q ((a : ℝ) / v) (H : ℝ) x y z BX BY, e.WF F.r (effGrid m v H Nq) := by
  obtain ⟨hρ0, hρ1⟩ := rho_mem hv hav
  have hN := effGrid_pos (m := m) hv hH hNq
  have h2X : v ^ BX.length * 2 ∣ effGrid m v H Nq := by
    rw [hlX]
    exact effGrid_dvd_two m v H Nq
  have h2Y : v ^ BY.length * 2 ∣ effGrid m v H Nq := by
    rw [hlY]
    exact effGrid_dvd_two m v H Nq
  have hcX : v ^ BX.length * H * Nq ∣ effGrid m v H Nq := by
    rw [hlX]
    exact effGrid_dvd_cap m v H Nq
  have hcY : v ^ BY.length * H * Nq ∣ effGrid m v H Nq := by
    rw [hlY]
    exact effGrid_dvd_cap m v H Nq
  have hq := effGrid_dvd_q m v H Nq
  exact F.forall_pathExps.mpr
    ⟨F.zeroExps_wf a hv hav x z BX hN h2X, F.zeroExps_wf a hv hav y z BY hN h2Y,
      F.crossExps_wf a hv hav hH hq1 hqg x BX y BY z 1 hN hcX,
      F.crossExps_wf a hv hav hH hq1 hqg y BY x BX z 0 hN hcY,
      F.incrExps_wf hρ0 hρ1 hq1 hqg x BX hN hq, F.incrExps_wf hρ0 hρ1 hq1 hqg y BY hN hq⟩

/-! ### Counts -/

theorem length_zeroExps (ρ : ℝ) (u z : ι) (B : List ι) :
    (F.zeroExps ρ u z B).length = 2 ^ B.length + 1 := by
  unfold zeroExps
  rw [List.length_append, List.length_map, length_cube, List.length_singleton]

theorem length_crossExps (q : ℝ → ℝ) (ρ H : ℝ) (u : ι) (BU : List ι) (u' : ι)
    (BU' : List ι) (z : ι) (d : ℕ) :
    (F.crossExps q ρ H u BU u' BU' z d).length
      = 2 ^ BU'.length + BU'.length * 2 ^ BU'.length := by
  unfold crossExps
  rw [List.length_append, List.length_map, length_cube, F.length_momentExps]

theorem length_incrExps (q : ℝ → ℝ) (ρ : ℝ) (u : ι) (B : List ι) :
    (F.incrExps q ρ u B).length = F.r * (B.length * 2 ^ B.length) := by
  unfold incrExps
  rw [length_flatMap_const _ (B.length * 2 ^ B.length)
    (fun s0 => F.length_momentExps q ρ 0 1 (wind s0) (fun _ => []) B {u} {u}),
    List.length_range]

/-- **The number of listed experiments.** -/
theorem length_pathExps (q : ℝ → ℝ) (ρ H : ℝ) (x y z : ι) (BX BY : List ι) {m : ℕ}
    (hlX : BX.length = m) (hlY : BY.length = m) :
    (F.pathExps q ρ H x y z BX BY).length = 2 + 2 ^ (m + 1) * (2 + m * (F.r + 1)) := by
  unfold pathExps
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, F.length_zeroExps, F.length_zeroExps, F.length_crossExps,
    F.length_crossExps, F.length_incrExps, F.length_incrExps, hlX, hlY]
  ring

theorem momentExps_queries (q : ℝ → ℝ) (ρ : ℝ) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (Qw : ℕ → List (Finset ι × ℕ)) :
    ∀ (l : List ι) (G G' : Finset ι), ∀ x ∈ F.momentExps q ρ d d' w Qw l G G',
      ∀ s, (x.Q s).length ≤ (Qw s).length + 2 ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro G G' x hx
    rw [F.momentExps_nil] at hx
    simp at hx
  | cons i l ih =>
    intro G G'
    have hnode : ∀ s, (mQ Qw G G' l d d' s).length ≤ (Qw s).length + 2 ^ (i :: l).length := by
      intro s
      have e : (mQ Qw G G' l d d' s).length = (Qw s).length + 2 ^ l.length + 2 ^ l.length := by
        show (Qw s ++ cubeQ G l (s + 1 - d) ++ cubeQ G' l (s + 1 - d')).length = _
        rw [List.length_append, List.length_append, length_cubeQ, length_cubeQ]
      rw [e, List.length_cons, pow_succ]
      omega
    have hpow : 2 ^ l.length ≤ 2 ^ (i :: l).length :=
      Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
    refine F.forall_momentExps_cons.mpr ⟨fun S _ => hnode, fun S _ => hnode, ?_, ?_⟩
    · intro x hx s
      have := ih G G' x hx s
      omega
    · intro x hx s
      have := ih (insert i G) (insert i G') x hx s
      omega

theorem zeroExps_queries (ρ : ℝ) (u z : ι) (B : List ι) :
    ∀ e ∈ F.zeroExps ρ u z B, ∀ s, (e.Q s).length ≤ 2 ^ B.length :=
  F.forall_zeroExps.mpr
    ⟨fun _ _ _ => Nat.zero_le _, fun _ => le_of_eq (length_cubeQ {u} B 0)⟩

theorem crossExps_queries (q : ℝ → ℝ) (ρ H : ℝ) (u : ι) (BU : List ι) (u' : ι)
    (BU' : List ι) (z : ι) (d : ℕ) :
    ∀ e ∈ F.crossExps q ρ H u BU u' BU' z d, ∀ s,
      (e.Q s).length ≤ (s + 2) * 2 ^ BU.length + (s + 2) * 2 ^ BU'.length := by
  have h1 : ∀ s, (pathQ u BU (s + 1)).length = (s + 2) * 2 ^ BU.length :=
    fun s => length_pathQ u BU (s + 1)
  have h2 : ∀ s, (pathQ u' BU' (s + 1)).length = (s + 2) * 2 ^ BU'.length :=
    fun s => length_pathQ u' BU' (s + 1)
  refine F.forall_crossExps.mpr ⟨fun S _ s => ?_, fun e he s => ?_⟩
  · have e : (pathQ u BU (s + 1) ++ pathQ u' BU' (s + 1)).length
        = (s + 2) * 2 ^ BU.length + (s + 2) * 2 ^ BU'.length := by
      rw [List.length_append, h1, h2]
    exact le_of_eq e
  · have h := F.momentExps_queries q ρ d d (F.wcap H ρ u BU) (fun s => pathQ u BU (s + 1))
      BU' _ _ e he s
    have h' : (e.Q s).length ≤ (pathQ u BU (s + 1)).length + 2 ^ BU'.length := h
    have h3 : 2 ^ BU'.length ≤ (s + 2) * 2 ^ BU'.length :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [h1] at h'
    omega

theorem incrExps_queries (q : ℝ → ℝ) (ρ : ℝ) (u : ι) (B : List ι) :
    ∀ e ∈ F.incrExps q ρ u B, ∀ s, (e.Q s).length ≤ 2 ^ B.length := by
  refine F.forall_incrExps.mpr fun s0 _ e he s => ?_
  have h := F.momentExps_queries q ρ 0 1 (wind s0) (fun _ => []) B {u} {u} e he s
  have h' : (e.Q s).length ≤ 0 + 2 ^ B.length := h
  omega

/-- **The number of continuation outputs read per round.**  The test of round `s + 1` of a
listed experiment reads at most `2 ^ (m + 1) * (s + 2)` continuation outputs. -/
theorem pathExps_queries (q : ℝ → ℝ) (ρ H : ℝ) (x y z : ι) (BX BY : List ι) {m : ℕ}
    (hlX : BX.length = m) (hlY : BY.length = m) :
    ∀ e ∈ F.pathExps q ρ H x y z BX BY, ∀ s, (e.Q s).length ≤ 2 ^ (m + 1) * (s + 2) := by
  have hQ : ∀ s : ℕ, 2 ^ (m + 1) * (s + 2) = (s + 2) * 2 ^ m + (s + 2) * 2 ^ m := by
    intro s
    rw [pow_succ]
    ring
  have hP : ∀ s : ℕ, 2 ^ m ≤ (s + 2) * 2 ^ m := fun s => Nat.le_mul_of_pos_left _ (by omega)
  have hzero : ∀ (u : ι) (B : List ι), B.length = m →
      ∀ e ∈ F.zeroExps ρ u z B, ∀ s, (e.Q s).length ≤ 2 ^ (m + 1) * (s + 2) := by
    intro u B hl e he s
    have h := F.zeroExps_queries ρ u z B e he s
    rw [hl] at h
    rw [hQ]
    exact (h.trans (hP s)).trans (Nat.le_add_right _ _)
  have hincr : ∀ (u : ι) (B : List ι), B.length = m →
      ∀ e ∈ F.incrExps q ρ u B, ∀ s, (e.Q s).length ≤ 2 ^ (m + 1) * (s + 2) := by
    intro u B hl e he s
    have h := F.incrExps_queries q ρ u B e he s
    rw [hl] at h
    rw [hQ]
    exact (h.trans (hP s)).trans (Nat.le_add_right _ _)
  have hcross : ∀ (u : ι) (BU : List ι) (u' : ι) (BU' : List ι) (d : ℕ), BU.length = m →
      BU'.length = m → ∀ e ∈ F.crossExps q ρ H u BU u' BU' z d, ∀ s,
        (e.Q s).length ≤ 2 ^ (m + 1) * (s + 2) := by
    intro u BU u' BU' d hl hl' e he s
    have h := F.crossExps_queries q ρ H u BU u' BU' z d e he s
    rw [hl, hl'] at h
    rw [hQ]
    exact h
  exact F.forall_pathExps.mpr
    ⟨hzero x BX hlX, hzero y BY hlY, hcross x BX y BY 1 hlX hlY, hcross y BY x BX 0 hlY hlX,
      hincr x BX hlX, hincr y BY hlY⟩

end Fallback

end Coin13
