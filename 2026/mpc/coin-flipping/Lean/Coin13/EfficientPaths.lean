module
public import Coin13.EfficientMoment

@[expose] public section

/-!
# The two-path argument from an explicit list of experiments

`Fallback.pathExps` lists every stopping experiment used by the proof of Lemma `paths`:

* `zeroExps`: the tests at cutoff zero (a constant test against the sets of one block, and
  the centred block average against the singleton of the extra party);
* `crossExps`: the capped signed increment of one block against the other block with the
  extra party added, and the moment recursion for the cost of adding that party;
* `incrExps`: the moment recursion for the increment of one block at each fixed round.

`Fallback.capped_r` proves the capped-product inequality from a correlation bound for the
listed experiments, the bias of the designated output and terminal agreement.
-/

namespace Coin13

open Finset

section Tests

variable {ι : Type*} {T : ι → Type*}

/-- A test that is active only at the first stop index. -/
def ztest (f : (∀ i, T i) → ℝ) : ℕ → (∀ i, T i) → ℝ := fun s ω => if s = 0 then f ω else 0

/-- The weight of a deterministic stop in round `s0 + 1`. -/
def wind (s0 : ℕ) : ℕ → (∀ i, T i) → ℝ := fun s _ => if s = s0 then 1 else 0

theorem sum_abs_ztest_le (f : (∀ i, T i) → ℝ) (r : ℕ) (ω : ∀ i, T i) :
    ∑ s ∈ range r, |ztest f s ω| ≤ |f ω| := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [Finset.sum_eq_single 0]
    · show |if (0 : ℕ) = 0 then f ω else 0| ≤ |f ω|
      rw [ite_eq_left rfl]
    · intro s _ hs
      show |if s = 0 then f ω else 0| = 0
      rw [ite_eq_right hs, abs_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr h) h0

theorem wind_nonneg (s0 s : ℕ) (ω : ∀ i, T i) : 0 ≤ wind s0 s ω := by
  show (0 : ℝ) ≤ if s = s0 then 1 else 0
  split_ifs <;> norm_num

theorem sum_wind_le (s0 r : ℕ) (ω : ∀ i, T i) : ∑ s ∈ range r, wind s0 s ω ≤ 1 := by
  by_cases h : s0 < r
  · rw [Finset.sum_eq_single s0]
    · show (if s0 = s0 then (1 : ℝ) else 0) ≤ 1
      rw [ite_eq_left rfl]
    · intro j _ hj
      show (if j = s0 then (1 : ℝ) else 0) = 0
      rw [ite_eq_right hj]
    · intro h'
      exact absurd (Finset.mem_range.mpr h) h'
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      show (if j = s0 then (1 : ℝ) else 0) = 0
      rw [ite_eq_right]
      intro hjs
      exact h (hjs ▸ Finset.mem_range.mp hj)

end Tests

section PathQ

variable {ι : Type*} [DecidableEq ι]

/-- The continuation outputs read by the path of the block `{u} ∪ B` through time `k`. -/
def pathQ (u : ι) (B : List ι) (k : ℕ) : List (Finset ι × ℕ) :=
  (List.range (k + 1)).flatMap (fun t => cubeQ {u} B t)

theorem mem_pathQ {u : ι} {B : List ι} {k : ℕ} {c : Finset ι × ℕ} :
    c ∈ pathQ u B k ↔ c.1 ∈ cube {u} B ∧ c.2 ≤ k := by
  unfold pathQ
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hc⟩
    have := List.mem_range.mp ht
    obtain ⟨h1, h2⟩ := mem_cubeQ.mp hc
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c.2, List.mem_range.mpr (by omega), mem_cubeQ.mpr ⟨h1, rfl⟩⟩

end PathQ

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

namespace Fallback

variable (F : Fallback ι T)

/-- The path `t ↦ Z_t({u}, B)` of one block at fixed tapes. -/
noncomputable def path (ρ : ℝ) (u : ι) (B : List ι) (ω : ∀ i, T i) : ℕ → ℝ :=
  fun t => Zavg F.D ρ {u} B t ω

/-- The path through time `k` is a function of the outputs listed by `pathQ`. -/
theorem path_dep {ρ : ℝ} (u : ι) (B : List ι) (k : ℕ) (ω ω' : ∀ i, T i)
    (h : ∀ c ∈ pathQ u B k, F.D c.1 c.2 ω = F.D c.1 c.2 ω') :
    ∀ j, j ≤ k → F.path ρ u B ω j = F.path ρ u B ω' j := by
  intro j hj
  refine F.Zavg_dep B {u} j ω ω' fun c hc => h c ?_
  obtain ⟨h1, h2⟩ := mem_cubeQ.mp hc
  exact mem_pathQ.mpr ⟨h1, by omega⟩

/-- The capped signed increment of the block `u`, normalized by the cap.  The cap reads the
variation of both blocks. -/
noncomputable def gcap (H ρ : ℝ) (u : ι) (BU : List ι) (v : ι) (BV : List ι) :
    ℕ → (∀ i, T i) → ℝ :=
  fun s ω => cap H (F.path ρ u BU ω) (F.path ρ v BV ω) (s + 1)
    * (F.path ρ u BU ω (s + 1) - F.path ρ u BU ω s) / H

/-- The stopping weight of the block `u`: its capped absolute increment, normalized by the
cap.  It reads the tapes of that block only. -/
noncomputable def wcap (H ρ : ℝ) (u : ι) (BU : List ι) : ℕ → (∀ i, T i) → ℝ :=
  fun s ω => capw H (F.path ρ u BU ω) s / H

theorem wcap_nonneg {H : ℝ} (hH : 0 ≤ H) (ρ : ℝ) (u : ι) (BU : List ι) (s : ℕ)
    (ω : ∀ i, T i) : 0 ≤ F.wcap H ρ u BU s ω :=
  div_nonneg (capw_nonneg _ _ _) hH

theorem sum_wcap_le {H : ℝ} (hH : 0 < H) (ρ : ℝ) (u : ι) (BU : List ι) (k : ℕ)
    (ω : ∀ i, T i) : ∑ s ∈ range k, F.wcap H ρ u BU s ω ≤ 1 := by
  show ∑ s ∈ range k, capw H (F.path ρ u BU ω) s / H ≤ 1
  rw [← Finset.sum_div, div_le_one hH]
  exact sum_capw_le hH.le _ _

theorem abs_gcap_le {H : ℝ} (hH : 0 < H) (ρ : ℝ) (u : ι) (BU : List ι) (v : ι)
    (BV : List ι) (s : ℕ) (ω : ∀ i, T i) :
    |F.gcap H ρ u BU v BV s ω| ≤ F.wcap H ρ u BU s ω := by
  show |cap H (F.path ρ u BU ω) (F.path ρ v BV ω) (s + 1)
        * (F.path ρ u BU ω (s + 1) - F.path ρ u BU ω s) / H|
      ≤ capw H (F.path ρ u BU ω) s / H
  rw [abs_div, abs_of_pos hH]
  exact div_le_div_of_nonneg_right (abs_cap_mul_le _ _ _ _) hH.le

/-- The experiments at cutoff zero for the block `{u} ∪ B` and the extra party `z`. -/
noncomputable def zeroExps (ρ : ℝ) (u z : ι) (B : List ι) : List (Exp ι T) :=
  (cube {u} B).map (fun S => ⟨u, S, 1, ztest (fun _ => 1), fun _ => []⟩)
    ++ [⟨z, {z}, 1, ztest (fun ω => F.path ρ u B ω 0 - 1 / 2), fun _ => cubeQ {u} B 0⟩]

/-- The experiments for the cross term: the round is selected by the block `u`, and the
error of the block `v` is tested with the extra party `z` added. -/
noncomputable def crossExps (q : ℝ → ℝ) (ρ H : ℝ) (u : ι) (BU : List ι) (v : ι)
    (BV : List ι) (z : ι) (d : ℕ) : List (Exp ι T) :=
  (cube (insert z {v}) BV).map
      (fun S => ⟨z, S, d, F.gcap H ρ u BU v BV,
        fun s => pathQ u BU (s + 1) ++ pathQ v BV (s + 1)⟩)
    ++ F.momentExps q ρ d d (F.wcap H ρ u BU) (fun s => pathQ u BU (s + 1)) BV
      (insert z {v}) {v}

/-- The experiments for the expected increment of the block `{u} ∪ B` at every round. -/
noncomputable def incrExps (q : ℝ → ℝ) (ρ : ℝ) (u : ι) (B : List ι) : List (Exp ι T) :=
  (List.range F.r).flatMap
    (fun s0 => F.momentExps q ρ 0 1 (wind s0) (fun _ => []) B {u} {u})

/-- **All experiments of the two-path argument** for the blocks `{x} ∪ BX`, `{y} ∪ BY` and
the extra party `z`, with rounded power `q`, inclusion probability `ρ` and cap `H`. -/
noncomputable def pathExps (q : ℝ → ℝ) (ρ H : ℝ) (x y z : ι) (BX BY : List ι) :
    List (Exp ι T) :=
  F.zeroExps ρ x z BX ++ F.zeroExps ρ y z BY
    ++ F.crossExps q ρ H x BX y BY z 1 ++ F.crossExps q ρ H y BY x BX z 0
    ++ F.incrExps q ρ x BX ++ F.incrExps q ρ y BY

theorem forall_zeroExps {ρ : ℝ} {u z : ι} {B : List ι} {P : Exp ι T → Prop} :
    (∀ e ∈ F.zeroExps ρ u z B, P e) ↔
      (∀ S ∈ cube {u} B, P ⟨u, S, 1, ztest (fun _ => 1), fun _ => []⟩) ∧
      P ⟨z, {z}, 1, ztest (fun ω => F.path ρ u B ω 0 - 1 / 2), fun _ => cubeQ {u} B 0⟩ := by
  unfold zeroExps
  constructor
  · intro h
    exact ⟨fun S hS => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨S, hS, rfl⟩)),
      h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp he
      exact h1 S hS
    · rw [List.mem_singleton.mp he]
      exact h2

theorem forall_crossExps {q : ℝ → ℝ} {ρ H : ℝ} {u : ι} {BU : List ι} {v : ι} {BV : List ι}
    {z : ι} {d : ℕ} {P : Exp ι T → Prop} :
    (∀ e ∈ F.crossExps q ρ H u BU v BV z d, P e) ↔
      (∀ S ∈ cube (insert z {v}) BV, P ⟨z, S, d, F.gcap H ρ u BU v BV,
        fun s => pathQ u BU (s + 1) ++ pathQ v BV (s + 1)⟩) ∧
      ∀ e ∈ F.momentExps q ρ d d (F.wcap H ρ u BU) (fun s => pathQ u BU (s + 1)) BV
        (insert z {v}) {v}, P e := by
  unfold crossExps
  simp only [List.forall_mem_append, List.forall_mem_map]

theorem forall_incrExps {q : ℝ → ℝ} {ρ : ℝ} {u : ι} {B : List ι} {P : Exp ι T → Prop} :
    (∀ e ∈ F.incrExps q ρ u B, P e) ↔
      ∀ s0, s0 < F.r →
        ∀ e ∈ F.momentExps q ρ 0 1 (wind s0) (fun _ => []) B {u} {u}, P e := by
  unfold incrExps
  constructor
  · intro h s0 hs0 e he
    exact h e (List.mem_flatMap.mpr ⟨s0, List.mem_range.mpr hs0, he⟩)
  · intro h e he
    obtain ⟨s0, hs0, he'⟩ := List.mem_flatMap.mp he
    exact h s0 (List.mem_range.mp hs0) e he'

theorem forall_pathExps {q : ℝ → ℝ} {ρ H : ℝ} {x y z : ι} {BX BY : List ι}
    {P : Exp ι T → Prop} :
    (∀ e ∈ F.pathExps q ρ H x y z BX BY, P e) ↔
      (∀ e ∈ F.zeroExps ρ x z BX, P e) ∧ (∀ e ∈ F.zeroExps ρ y z BY, P e) ∧
      (∀ e ∈ F.crossExps q ρ H x BX y BY z 1, P e) ∧
      (∀ e ∈ F.crossExps q ρ H y BY x BX z 0, P e) ∧
      (∀ e ∈ F.incrExps q ρ x BX, P e) ∧ ∀ e ∈ F.incrExps q ρ y BY, P e := by
  unfold pathExps
  simp only [List.forall_mem_append, and_assoc]

/-- The correlation of a test at cutoff zero. -/
theorem corr_ztest (hr : 1 ≤ F.r) (S : Finset ι) (f : (∀ i, T i) → ℝ) :
    F.corr S 1 (ztest f) = E (fun ω => (F.b ω - F.D S 0 ω) * f ω) := by
  unfold corr
  refine E_congr fun ω => ?_
  have h0 : 0 ∈ range F.r := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · show (F.b ω - F.D S 0 ω) * (if (0 : ℕ) = 0 then f ω else 0) = _
    rw [ite_eq_left rfl]
  · intro s _ hs
    show (F.b ω - F.D S (s + 1 - 1) ω) * (if s = 0 then f ω else 0) = 0
    rw [ite_eq_right hs, mul_zero]
  · intro h
    exact absurd h0 h

/-- A test at cutoff zero against a fallback average. -/
theorem avg_zero {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r)
    (f : (∀ i, T i) → ℝ) (l : List ι) (G : Finset ι)
    (h : ∀ S ∈ cube G l, |F.corr S 1 (ztest f)| ≤ ε) :
    |E (fun ω => (F.b ω - Zavg F.D ρ G l 0 ω) * f ω)| ≤ ε := by
  have key := F.avg_corr hρ0 hρ1 1 (ztest f) l G h
  have h0 : 0 ∈ range F.r := Finset.mem_range.mpr (by omega)
  have e : (fun ω => ∑ s ∈ range F.r,
        (F.b ω - Zavg F.D ρ G l (s + 1 - 1) ω) * ztest f s ω)
      = fun ω => (F.b ω - Zavg F.D ρ G l 0 ω) * f ω := by
    funext ω
    rw [Finset.sum_eq_single 0]
    · show (F.b ω - Zavg F.D ρ G l 0 ω) * (if (0 : ℕ) = 0 then f ω else 0) = _
      rw [ite_eq_left rfl]
    · intro s _ hs
      show (F.b ω - Zavg F.D ρ G l (s + 1 - 1) ω) * (if s = 0 then f ω else 0) = 0
      rw [ite_eq_right hs, mul_zero]
    · intro h'
      exact absurd h0 h'
  rwa [e] at key

/-- Terminal agreement passes from the sets of a cube to the fallback average. -/
theorem terminal_avg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (l : List ι) (G : Finset ι),
      (∀ S ∈ cube G l, E (fun ω => |F.b ω - F.D S F.r ω|) ≤ δ) →
      E (fun ω => |F.b ω - Zavg F.D ρ G l F.r ω|) ≤ δ := by
  intro l
  induction l with
  | nil =>
    intro G h
    exact h G (List.mem_singleton.mpr rfl)
  | cons i l ih =>
    intro G h
    have h1 := ih G (fun S hS => h S (mem_cube_cons.mpr (Or.inl hS)))
    have h2 := ih (insert i G) (fun S hS => h S (mem_cube_cons.mpr (Or.inr hS)))
    have hρ' : 0 ≤ 1 - ρ := by linarith
    have hpt : ∀ ω, |F.b ω - Zavg F.D ρ G (i :: l) F.r ω| ≤
        (1 - ρ) * |F.b ω - Zavg F.D ρ G l F.r ω|
          + ρ * |F.b ω - Zavg F.D ρ (insert i G) l F.r ω| := by
      intro ω
      have e : F.b ω - Zavg F.D ρ G (i :: l) F.r ω
          = (1 - ρ) * (F.b ω - Zavg F.D ρ G l F.r ω)
            + ρ * (F.b ω - Zavg F.D ρ (insert i G) l F.r ω) := by
        simp only [Zavg]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hρ', abs_of_nonneg hρ0]
    refine (E_mono hpt).trans ?_
    rw [E_add, E_const_mul, E_const_mul]
    calc (1 - ρ) * E (fun ω => |F.b ω - Zavg F.D ρ G l F.r ω|)
          + ρ * E (fun ω => |F.b ω - Zavg F.D ρ (insert i G) l F.r ω|)
        ≤ (1 - ρ) * δ + ρ * δ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hρ') (mul_le_mul_of_nonneg_left h2 hρ0)
      _ = δ := by ring

variable [∀ i, Nonempty (T i)]

/-- Expected absolute increment of one block path at a deterministic round. -/
theorem incr_bound_r {p ρ C η ε : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (hε : 0 ≤ ε) (u : ι)
    (B : List ι) (s : ℕ) (hs : s < F.r)
    (h : ∀ e ∈ F.momentExps q ρ 0 1 (wind s) (fun _ => []) B {u} {u}, F.Good ε e) :
    E (fun ω => |F.path ρ u B ω (s + 1) - F.path ρ u B ω s|)
      ≤ Wbound p ρ C (ε + η / 2) B.length ^ (1 / p) := by
  have hsr : s ∈ range F.r := Finset.mem_range.mpr hs
  have key := F.moment_abs_r hp hρ0 hρ1 hC hsc hq hε 0 1 (wind s) (fun _ => [])
    (wind_nonneg s) (sum_wind_le s F.r) B {u} {u} h
  have e : (fun ω => ∑ j ∈ range F.r, wind s j ω * |F.Zdiff ρ {u} {u} B 0 1 j ω|)
      = fun ω => |F.path ρ u B ω (s + 1) - F.path ρ u B ω s| := by
    funext ω
    rw [Finset.sum_eq_single s]
    · show (if s = s then (1 : ℝ) else 0) * |F.Zdiff ρ {u} {u} B 0 1 s ω| = _
      rw [ite_eq_left rfl, one_mul]
      rfl
    · intro j _ hj
      show (if j = s then (1 : ℝ) else 0) * |F.Zdiff ρ {u} {u} B 0 1 j ω| = 0
      rw [ite_eq_right hj, zero_mul]
    · intro h'
      exact absurd hsr h'
  rwa [e] at key

/-- Expected total variation of one block path. -/
theorem E_vari_le_r {p ρ C η ε : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (hε : 0 ≤ ε) (u : ι)
    (B : List ι) (h : ∀ e ∈ F.incrExps q ρ u B, F.Good ε e) :
    E (fun ω => vari (F.path ρ u B ω) F.r)
      ≤ F.r * Wbound p ρ C (ε + η / 2) B.length ^ (1 / p) := by
  have h' := F.forall_incrExps.mp h
  unfold vari
  rw [E_sum]
  calc ∑ s ∈ range F.r, E (fun ω => |F.path ρ u B ω (s + 1) - F.path ρ u B ω s|)
      ≤ ∑ _s ∈ range F.r, Wbound p ρ C (ε + η / 2) B.length ^ (1 / p) :=
        Finset.sum_le_sum fun s hs =>
          F.incr_bound_r hp hρ0 hρ1 hC hsc hq hε u B s (Finset.mem_range.mp hs)
            (h' s (Finset.mem_range.mp hs))
    _ = F.r * Wbound p ρ C (ε + η / 2) B.length ^ (1 / p) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The cross term.**  The capped signed increment of the block `u` has small correlation
with the error of the block `v`: first add the extra party `z` to the block `v` (cost
`W^(1/p)` by the moment bound), then use the listed experiments at the honest party `z`. -/
theorem cross_term_r {p ρ C η ε : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (hε : 0 ≤ ε) {H : ℝ}
    (hH : 0 < H) (u : ι) (BU : List ι) (v : ι) (BV : List ι) (z : ι) (d : ℕ)
    (h : ∀ e ∈ F.crossExps q ρ H u BU v BV z d, F.Good ε e) :
    |E (fun ω => ∑ s ∈ range F.r,
        (F.b ω - Zavg F.D ρ {v} BV (s + 1 - d) ω) * F.gcap H ρ u BU v BV s ω)|
      ≤ ε + Wbound p ρ C (ε + η / 2) BV.length ^ (1 / p) := by
  obtain ⟨hcube, hmom⟩ := F.forall_crossExps.mp h
  have hw0 : ∀ s ω, 0 ≤ F.wcap H ρ u BU s ω := fun s ω => F.wcap_nonneg hH.le ρ u BU s ω
  have hw1 : ∀ ω, ∑ s ∈ range F.r, F.wcap H ρ u BU s ω ≤ 1 :=
    fun ω => F.sum_wcap_le hH ρ u BU F.r ω
  have hgbd : ∀ s ω, |F.gcap H ρ u BU v BV s ω| ≤ F.wcap H ρ u BU s ω :=
    fun s ω => F.abs_gcap_le hH ρ u BU v BV s ω
  have hA := F.avg_corr hρ0 hρ1.le d (F.gcap H ρ u BU v BV) BV (insert z {v}) hcube
  have hB := F.moment_abs_r hp hρ0 hρ1 hC hsc hq hε d d (F.wcap H ρ u BU)
    (fun s => pathQ u BU (s + 1)) hw0 hw1 BV (insert z {v}) {v} hmom
  have e : (fun ω => ∑ s ∈ range F.r,
        (F.b ω - Zavg F.D ρ {v} BV (s + 1 - d) ω) * F.gcap H ρ u BU v BV s ω)
      = fun ω => (∑ s ∈ range F.r,
            (F.b ω - Zavg F.D ρ (insert z {v}) BV (s + 1 - d) ω) * F.gcap H ρ u BU v BV s ω)
          + ∑ s ∈ range F.r,
            F.Zdiff ρ (insert z {v}) {v} BV d d s ω * F.gcap H ρ u BU v BV s ω := by
    funext ω
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold Zdiff
    ring
  have hC' : |E (fun ω => ∑ s ∈ range F.r,
      F.Zdiff ρ (insert z {v}) {v} BV d d s ω * F.gcap H ρ u BU v BV s ω)|
      ≤ Wbound p ρ C (ε + η / 2) BV.length ^ (1 / p) := by
    refine (abs_E_le _).trans ((E_mono fun ω => ?_).trans hB)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgbd s ω) (abs_nonneg _)
  rw [e, E_add]
  exact (abs_add_le _ _).trans (add_le_add hA hC')

/-- The mean of a block at time zero is close to `1/2`, and the block is nearly uncorrelated
with the designated output. -/
theorem block_zero_r {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (u z : ι)
    (B : List ι) (huz : u ≠ z) (hzB : z ∉ B) (hbias : |E F.b - 1 / 2| ≤ ε)
    (h : ∀ e ∈ F.zeroExps ρ u z B, F.Good ε e) :
    |E (fun ω => F.path ρ u B ω 0 - 1 / 2)| ≤ 2 * ε ∧
    |E (fun ω => (F.b ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))| ≤ 2 * ε := by
  obtain ⟨hconst, hpath⟩ := F.forall_zeroExps.mp h
  have hmem : ∀ ω, |F.path ρ u B ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := F.Zavg_mem hρ0 hρ1 B {u} 0 ω
    show |Zavg F.D ρ {u} B 0 ω - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  -- the mean
  have hb : |E (fun ω => F.b ω - F.path ρ u B ω 0)| ≤ ε := by
    have := F.avg_zero hρ0 hρ1 hr (fun _ => 1) B {u} hconst
    simpa [path] using this
  have hmean : |E (fun ω => F.path ρ u B ω 0 - 1 / 2)| ≤ 2 * ε := by
    have e : (fun ω => F.path ρ u B ω 0 - 1 / 2)
        = fun ω => (F.b ω - 1 / 2) - (F.b ω - F.path ρ u B ω 0) := by
      funext ω
      ring
    rw [e, E_sub, E_sub, E_const]
    calc |E F.b - 1 / 2 - E (fun ω => F.b ω - F.path ρ u B ω 0)|
        ≤ |E F.b - 1 / 2| + |E (fun ω => F.b ω - F.path ρ u B ω 0)| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hbias hb
      _ = 2 * ε := by ring
  refine ⟨hmean, ?_⟩
  -- the correlation with `b`, through the singleton fallback of `z`
  have h1 : |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.path ρ u B ω 0 - 1 / 2))| ≤ ε := by
    have h1' : |F.corr {z} 1 (ztest (fun ω => F.path ρ u B ω 0 - 1 / 2))| ≤ ε := hpath
    rwa [F.corr_ztest hr] at h1'
  have hDz : ∀ ω, |F.D {z} 0 ω - 1 / 2| ≤ 1 / 2 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [F.D_nonneg {z} 0 ω, F.D_le_one {z} 0 ω]
  have hind : E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))
      = E (fun ω => F.D {z} 0 ω - 1 / 2) * E (fun ω => F.path ρ u B ω 0 - 1 / 2) := by
    refine E_mul_of_indep {z} _ _ ?_ ?_
    · intro ω ω' h
      rw [F.D_local {z} 0 ω ω' h (F.same_zero ω ω')]
    · intro ω ω' h
      have : F.path ρ u B ω 0 = F.path ρ u B ω' 0 := by
        refine F.Zavg_local B {u} 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simpa [hj] using huz)
        · intro j hj
          exact h j (by simpa using fun h' : j = z => hzB (h' ▸ hj))
      rw [this]
  have h2 : |E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))| ≤ ε := by
    have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
    rw [hind, abs_mul]
    calc |E (fun ω => F.D {z} 0 ω - 1 / 2)| * |E (fun ω => F.path ρ u B ω 0 - 1 / 2)|
        ≤ 1 / 2 * (2 * ε) :=
          mul_le_mul (abs_E_le_of_abs_le hDz) hmean (abs_nonneg _) (by norm_num)
      _ = ε := by ring
  have e : (fun ω => (F.b ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))
      = fun ω => (F.b ω - F.D {z} 0 ω) * (F.path ρ u B ω 0 - 1 / 2)
          + (F.D {z} 0 ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2) := by
    funext ω
    ring
  rw [e, E_add]
  calc |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.path ρ u B ω 0 - 1 / 2))
          + E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))|
      ≤ |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.path ρ u B ω 0 - 1 / 2))|
          + |E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.path ρ u B ω 0 - 1 / 2))| :=
        abs_add_le _ _
    _ ≤ ε + ε := add_le_add h1 h2
    _ = 2 * ε := by ring

/-- The expected product of the two errors at time zero is close to `1/4`. -/
theorem E_P0_ge_r {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (x y z : ι)
    (BX BY : List ι) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hzX : z ∉ BX)
    (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    (hbias : |E F.b - 1 / 2| ≤ ε)
    (hzX' : ∀ e ∈ F.zeroExps ρ x z BX, F.Good ε e)
    (hzY' : ∀ e ∈ F.zeroExps ρ y z BY, F.Good ε e) :
    1 / 4 - 5 * ε ≤
      E (fun ω => (F.b ω - F.path ρ x BX ω 0) * (F.b ω - F.path ρ y BY ω 0)) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  obtain ⟨hmX, hbX⟩ := F.block_zero_r hρ0 hρ1 hr x z BX hxz hzX hbias hzX'
  obtain ⟨-, hbY⟩ := F.block_zero_r hρ0 hρ1 hr y z BY hyz hzY hbias hzY'
  have hmemY : ∀ ω, |F.path ρ y BY ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := F.Zavg_mem hρ0 hρ1 BY {y} 0 ω
    show |Zavg F.D ρ {y} BY 0 ω - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  have hind : E (fun ω => (F.path ρ x BX ω 0 - 1 / 2) * (F.path ρ y BY ω 0 - 1 / 2))
      = E (fun ω => F.path ρ x BX ω 0 - 1 / 2)
        * E (fun ω => F.path ρ y BY ω 0 - 1 / 2) := by
    refine E_mul_of_indep (insert x BX.toFinset) _ _ ?_ ?_
    · intro ω ω' h
      have : F.path ρ x BX ω 0 = F.path ρ x BX ω' 0 := by
        refine F.Zavg_local BX {x} 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simp [hj])
        · intro j hj
          exact h j (by simp [hj])
      rw [this]
    · intro ω ω' h
      have : F.path ρ y BY ω 0 = F.path ρ y BY ω' 0 := by
        refine F.Zavg_local BY {y} 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h j (by simp [Ne.symm hxy, hyX])
        · intro j hj
          have hjx : j ≠ x := fun h' => hxY (h' ▸ hj)
          have hjX : j ∉ BX := fun h' => hXY j h' hj
          exact h j (by simp [hjx, hjX])
      rw [this]
  have hXY' : |E (fun ω => (F.path ρ x BX ω 0 - 1 / 2) * (F.path ρ y BY ω 0 - 1 / 2))|
      ≤ ε := by
    rw [hind, abs_mul]
    calc |E (fun ω => F.path ρ x BX ω 0 - 1 / 2)|
          * |E (fun ω => F.path ρ y BY ω 0 - 1 / 2)|
        ≤ 2 * ε * (1 / 2) :=
          mul_le_mul hmX (abs_E_le_of_abs_le hmemY) (abs_nonneg _) (by linarith)
      _ = ε := by ring
  have e : (fun ω => (F.b ω - F.path ρ x BX ω 0) * (F.b ω - F.path ρ y BY ω 0))
      = fun ω => 1 / 4 - (F.b ω - 1 / 2) * (F.path ρ y BY ω 0 - 1 / 2)
          - (F.b ω - 1 / 2) * (F.path ρ x BX ω 0 - 1 / 2)
          + (F.path ρ x BX ω 0 - 1 / 2) * (F.path ρ y BY ω 0 - 1 / 2) := by
    funext ω
    rcases F.b_bit ω with h | h <;> rw [h] <;> ring
  rw [e, E_add, E_sub, E_sub, E_const]
  have h1 := abs_le.mp hbX
  have h2 := abs_le.mp hbY
  have h3 := abs_le.mp hXY'
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The capped-product inequality from the listed experiments.**  If every experiment of
`pathExps` has correlation at most `ε`, the designated output has bias at most `ε`, and the
terminal fallbacks of the sets of the first block agree with it up to `δ`, then
`1/4 ≤ 5ε + δ + 2H(ε + W^(1/p)) + 2 r W^(1/p) / H` with `W = Wbound p ρ C (ε + η/2) m`. -/
theorem capped_r {p ρ C η ε δ : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (hr : 1 ≤ F.r) {H : ℝ}
    (hH : 0 < H) (x y z : ι) (BX BY : List ι) (m : ℕ) (hlX : BX.length = m)
    (hlY : BY.length = m) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hzX : z ∉ BX)
    (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    (hbias : |E F.b - 1 / 2| ≤ ε)
    (hterm : ∀ S ∈ cube {x} BX, E (fun ω => |F.b ω - F.D S F.r ω|) ≤ δ)
    (hexp : ∀ e ∈ F.pathExps q ρ H x y z BX BY, F.Good ε e) :
    1 / 4 ≤ 5 * ε + δ
      + 2 * H * (ε + Wbound p ρ C (ε + η / 2) m ^ (1 / p))
      + 2 * F.r * Wbound p ρ C (ε + η / 2) m ^ (1 / p) / H := by
  obtain ⟨hzX', hzY', hcX, hcY, hiX, hiY⟩ := F.forall_pathExps.mp hexp
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  have hρ1' : ρ ≤ 1 := hρ1.le
  have hHne : H ≠ 0 := hH.ne'
  -- bounds on the paths
  have hmem : ∀ (u : ι) (B : List ι) (t : ℕ) (ω : ∀ i, T i),
      0 ≤ F.path ρ u B ω t ∧ F.path ρ u B ω t ≤ 1 :=
    fun u B t ω => F.Zavg_mem hρ0 hρ1' B {u} t ω
  have hbu : ∀ (u : ι) (B : List ι) (t : ℕ) (ω : ∀ i, T i),
      |F.b ω - F.path ρ u B ω t| ≤ 1 := by
    intro u B t ω
    obtain ⟨h1, h2⟩ := hmem u B t ω
    rw [abs_le]
    rcases F.b_bit ω with h | h <;> rw [h] <;> constructor <;> linarith
  have hP : ∀ ω s, |(F.b ω - F.path ρ x BX ω s) * (F.b ω - F.path ρ y BY ω s)| ≤ 1 := by
    intro ω s
    rw [abs_mul]
    calc |F.b ω - F.path ρ x BX ω s| * |F.b ω - F.path ρ y BY ω s| ≤ 1 * 1 :=
          mul_le_mul (hbu x BX s ω) (hbu y BY s ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- the two cross terms
  have hT1 := F.cross_term_r hp hρ0 hρ1 hC hsc hq hε hH x BX y BY z 1 hcX
  have hT2 := F.cross_term_r hp hρ0 hρ1 hC hsc hq hε hH y BY x BX z 0 hcY
  rw [hlY] at hT1
  rw [hlX] at hT2
  -- variation and terminal terms
  have hVX := F.E_vari_le_r hp hρ0 hρ1 hC hsc hq hε x BX hiX
  have hVY := F.E_vari_le_r hp hρ0 hρ1 hC hsc hq hε y BY hiY
  rw [hlX] at hVX
  rw [hlY] at hVY
  have hterm' : E (fun ω => |(F.b ω - F.path ρ x BX ω F.r)
      * (F.b ω - F.path ρ y BY ω F.r)|) ≤ δ := by
    refine (E_mono fun ω => ?_).trans (F.terminal_avg hρ0 hρ1' BX {x} hterm)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbu y BY F.r ω)
  have hP0 := F.E_P0_ge_r hρ0 hρ1' hr x y z BX BY hxz hyz hxy hzX hzY hyX hxY hXY hbias
    hzX' hzY'
  -- the pathwise inequality
  have hpath : ∀ ω, (F.b ω - F.path ρ x BX ω 0) * (F.b ω - F.path ρ y BY ω 0) ≤
      H * (∑ s ∈ range F.r,
        (F.b ω - Zavg F.D ρ {y} BY (s + 1 - 1) ω) * F.gcap H ρ x BX y BY s ω)
      + H * (∑ s ∈ range F.r,
        (F.b ω - Zavg F.D ρ {x} BX (s + 1 - 0) ω) * F.gcap H ρ y BY x BX s ω)
      + |(F.b ω - F.path ρ x BX ω F.r) * (F.b ω - F.path ρ y BY ω F.r)|
      + H⁻¹ * vari (F.path ρ x BX ω) F.r + H⁻¹ * vari (F.path ρ y BY ω) F.r := by
    intro ω
    have h := capped_path (F.b ω) (F.path ρ x BX ω) (F.path ρ y BY ω) hH (hP ω) F.r
    have e : ∑ s ∈ range F.r, cap H (F.path ρ x BX ω) (F.path ρ y BY ω) (s + 1) *
          ((F.b ω - F.path ρ y BY ω s) * (F.path ρ x BX ω (s + 1) - F.path ρ x BX ω s)
            + (F.b ω - F.path ρ x BX ω (s + 1))
              * (F.path ρ y BY ω (s + 1) - F.path ρ y BY ω s))
        = H * (∑ s ∈ range F.r,
            (F.b ω - Zavg F.D ρ {y} BY (s + 1 - 1) ω) * F.gcap H ρ x BX y BY s ω)
          + H * (∑ s ∈ range F.r,
            (F.b ω - Zavg F.D ρ {x} BX (s + 1 - 0) ω) * F.gcap H ρ y BY x BX s ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      show cap H (F.path ρ x BX ω) (F.path ρ y BY ω) (s + 1) *
          ((F.b ω - F.path ρ y BY ω s) * (F.path ρ x BX ω (s + 1) - F.path ρ x BX ω s)
            + (F.b ω - F.path ρ x BX ω (s + 1))
              * (F.path ρ y BY ω (s + 1) - F.path ρ y BY ω s))
        = H * ((F.b ω - F.path ρ y BY ω s)
              * (cap H (F.path ρ x BX ω) (F.path ρ y BY ω) (s + 1)
                * (F.path ρ x BX ω (s + 1) - F.path ρ x BX ω s) / H))
          + H * ((F.b ω - F.path ρ x BX ω (s + 1))
              * (cap H (F.path ρ y BY ω) (F.path ρ x BX ω) (s + 1)
                * (F.path ρ y BY ω (s + 1) - F.path ρ y BY ω s) / H))
      rw [cap_comm H (F.path ρ y BY ω) (F.path ρ x BX ω) (s + 1)]
      field_simp
    rw [e] at h
    linarith
  have hE := E_mono hpath
  rw [E_add, E_add, E_add, E_add, E_const_mul, E_const_mul, E_const_mul, E_const_mul] at hE
  have hi : 0 < H⁻¹ := inv_pos.mpr hH
  have h1 := abs_le.mp hT1
  have h2 := abs_le.mp hT2
  set W' := Wbound p ρ C (ε + η / 2) m ^ (1 / p) with hW'
  have hA : H * E (fun ω => ∑ s ∈ range F.r,
      (F.b ω - Zavg F.D ρ {y} BY (s + 1 - 1) ω) * F.gcap H ρ x BX y BY s ω)
      ≤ H * (ε + W') :=
    mul_le_mul_of_nonneg_left h1.2 hH.le
  have hB : H * E (fun ω => ∑ s ∈ range F.r,
      (F.b ω - Zavg F.D ρ {x} BX (s + 1 - 0) ω) * F.gcap H ρ y BY x BX s ω)
      ≤ H * (ε + W') :=
    mul_le_mul_of_nonneg_left h2.2 hH.le
  have hCX : H⁻¹ * E (fun ω => vari (F.path ρ x BX ω) F.r) ≤ H⁻¹ * (F.r * W') :=
    mul_le_mul_of_nonneg_left hVX hi.le
  have hCY : H⁻¹ * E (fun ω => vari (F.path ρ y BY ω) F.r) ≤ H⁻¹ * (F.r * W') :=
    mul_le_mul_of_nonneg_left hVY hi.le
  have e : 2 * (F.r : ℝ) * W' / H = H⁻¹ * (F.r * W') + H⁻¹ * (F.r * W') := by
    field_simp
    ring
  rw [e]
  linarith

end Fallback

end Coin13
