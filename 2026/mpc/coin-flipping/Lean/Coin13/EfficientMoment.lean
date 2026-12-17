module
public import Coin13.Paths

@[expose] public section

/-!
# Explicit stopping experiments and the rounded moment recursion

`Coin13.Moment` assumes the correlation bound of Lemma `observable` for every test that a
coalition can compute.  This file replaces that assumption by a bound for an explicit finite
list of experiments.

* `Fallback` holds the fallback outputs of a protocol, with no security assumption.
* `Exp` describes one stopping experiment: the honest party, the surviving set, the cutoff
  offset, the signed test, and the continuation outputs that the test reads in each round.
* `cube G l` lists the `2 ^ l.length` sets `G ∪ I` with `I ⊆ l`.
* `Fallback.momentExps` lists the `l.length * 2 ^ l.length` experiments used by the moment
  recursion below one root.  Their tests use a rounded power `q` in place of `phi p`.
* `Fallback.moment_r` proves the fractional moment bound from a correlation bound for the
  listed experiments alone.  Rounding within `η` replaces `ε` by `ε + η / 2`.
-/

namespace Coin13

open Finset

section Cube

variable {ι : Type*} [DecidableEq ι]

/-- The sets `G ∪ I` for `I ⊆ l`, as a list of length `2 ^ l.length`. -/
def cube : Finset ι → List ι → List (Finset ι)
  | G, [] => [G]
  | G, i :: l => cube G l ++ cube (insert i G) l

theorem cube_nil (G : Finset ι) : cube G [] = [G] := rfl

theorem cube_cons (G : Finset ι) (i : ι) (l : List ι) :
    cube G (i :: l) = cube G l ++ cube (insert i G) l := rfl

theorem mem_cube_cons {G S : Finset ι} {i : ι} {l : List ι} :
    S ∈ cube G (i :: l) ↔ S ∈ cube G l ∨ S ∈ cube (insert i G) l := by
  rw [cube_cons, List.mem_append]

theorem length_cube (l : List ι) : ∀ G : Finset ι, (cube G l).length = 2 ^ l.length := by
  induction l with
  | nil => intro G; rfl
  | cons i l ih =>
    intro G
    rw [cube_cons, List.length_append, ih G, ih (insert i G), List.length_cons, pow_succ]
    ring

theorem subset_of_mem_cube {l : List ι} {G S : Finset ι} (h : S ∈ cube G l) : G ⊆ S := by
  induction l generalizing G with
  | nil =>
    rw [cube_nil, List.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | cons i l ih =>
    rcases mem_cube_cons.mp h with h | h
    · exact ih h
    · exact (Finset.subset_insert i G).trans (ih h)

theorem mem_of_mem_cube {l : List ι} {G S : Finset ι} (h : S ∈ cube G l) {j : ι}
    (hj : j ∈ S) : j ∈ G ∨ j ∈ l := by
  induction l generalizing G with
  | nil =>
    rw [cube_nil, List.mem_singleton] at h
    subst h
    exact Or.inl hj
  | cons i l ih =>
    rcases mem_cube_cons.mp h with h | h
    · rcases ih h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    · rcases ih h with h' | h'
      · rcases Finset.mem_insert.mp h' with h'' | h''
        · exact Or.inr (h'' ▸ List.mem_cons_self)
        · exact Or.inl h''
      · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The continuation outputs `D S t` read by a fallback average at time `t`. -/
def cubeQ (G : Finset ι) (l : List ι) (t : ℕ) : List (Finset ι × ℕ) :=
  (cube G l).map (fun S => (S, t))

theorem mem_cubeQ {G : Finset ι} {l : List ι} {t : ℕ} {c : Finset ι × ℕ} :
    c ∈ cubeQ G l t ↔ c.1 ∈ cube G l ∧ c.2 = t := by
  unfold cubeQ
  rw [List.mem_map]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨hS, rfl⟩
  · rintro ⟨hS, ht⟩
    exact ⟨c.1, hS, by rw [← ht]⟩

theorem length_cubeQ (G : Finset ι) (l : List ι) (t : ℕ) :
    (cubeQ G l t).length = 2 ^ l.length := by
  unfold cubeQ
  rw [List.length_map, length_cube]

/-- The continuation outputs read by a test of the moment recursion: those of the weight,
then those of the two excluded averages. -/
def mQ (Qw : ℕ → List (Finset ι × ℕ)) (G G' : Finset ι) (l : List ι) (d d' : ℕ) :
    ℕ → List (Finset ι × ℕ) :=
  fun s => Qw s ++ cubeQ G l (s + 1 - d) ++ cubeQ G' l (s + 1 - d')

end Cube

/-- One stopping experiment.  The coalition of everybody except `i` follows the protocol
until it stops; from then on the parties outside `S` are silent.  Index `s` stands for a stop
in round `s + 1`, with cutoff `s + 1 - d`.  The signed test `g s` gives the probability of a
stop in round `s + 1` (its positive and negative parts are run as two deviations).  `Q s`
lists the continuation outputs `D S' t` that `g s` reads. -/
structure Exp (ι : Type*) (T : ι → Type*) where
  /-- the honest party -/
  i : ι
  /-- the parties that keep sending after the stop -/
  S : Finset ι
  /-- the cutoff offset, `0` or `1` -/
  d : ℕ
  /-- the signed test -/
  g : ℕ → (∀ i, T i) → ℝ
  /-- the continuation outputs read by the test in each round -/
  Q : ℕ → List (Finset ι × ℕ)

/-- `q` approximates `phi p` within `η` on `[-1, 1]` and is bounded by one there. -/
structure Approx (p η : ℝ) (q : ℝ → ℝ) : Prop where
  le_one : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1
  close : ∀ u : ℝ, |u| ≤ 1 → |q u - phi p u| ≤ η

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-- The fallback outputs of a protocol on a finite product of tapes, with their locality.
No security assumption is part of this structure. -/
structure Fallback (ι : Type*) [DecidableEq ι] [Fintype ι] (T : ι → Type*)
    [∀ i, Fintype (T i)] where
  /-- number of rounds -/
  r : ℕ
  /-- `same s ω ω'`: the public prefixes through round `s` coincide -/
  same : ℕ → (∀ i, T i) → (∀ i, T i) → Prop
  same_mono : ∀ {s t : ℕ} {ω ω' : ∀ i, T i}, s ≤ t → same t ω ω' → same s ω ω'
  same_zero : ∀ ω ω' : ∀ i, T i, same 0 ω ω'
  /-- fallback output of the set `S` when everybody else falls silent after `t` rounds -/
  D : Finset ι → ℕ → (∀ i, T i) → ℝ
  D_bit : ∀ S t ω, D S t ω = 0 ∨ D S t ω = 1
  D_local : ∀ S t (ω ω' : ∀ i, T i), (∀ j ∈ S, ω j = ω' j) → same t ω ω' →
    D S t ω = D S t ω'
  /-- the designated honest output -/
  b : (∀ i, T i) → ℝ
  b_bit : ∀ ω, b ω = 0 ∨ b ω = 1

namespace Fallback

variable (F : Fallback ι T)

theorem D_nonneg (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) : 0 ≤ F.D S t ω := by
  rcases F.D_bit S t ω with h | h <;> linarith

theorem D_le_one (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) : F.D S t ω ≤ 1 := by
  rcases F.D_bit S t ω with h | h <;> linarith

theorem Zavg_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (l : List ι) (G : Finset ι) (t : ℕ) (ω : ∀ i, T i),
      0 ≤ Zavg F.D ρ G l t ω ∧ Zavg F.D ρ G l t ω ≤ 1 := by
  intro l
  induction l with
  | nil => intro G t ω; exact ⟨F.D_nonneg G t ω, F.D_le_one G t ω⟩
  | cons i l ih =>
    intro G t ω
    obtain ⟨h1, h2⟩ := ih G t ω
    obtain ⟨h3, h4⟩ := ih (insert i G) t ω
    have hρ' : 0 ≤ 1 - ρ := by linarith
    simp only [Zavg]
    constructor
    · exact add_nonneg (mul_nonneg hρ' h1) (mul_nonneg hρ0 h3)
    · nlinarith [mul_le_mul_of_nonneg_left h2 hρ', mul_le_mul_of_nonneg_left h4 hρ0]

theorem Zavg_local {ρ : ℝ} :
    ∀ (l : List ι) (G : Finset ι) (t : ℕ) (ω ω' : ∀ i, T i),
      (∀ j ∈ G, ω j = ω' j) → (∀ j ∈ l, ω j = ω' j) → F.same t ω ω' →
      Zavg F.D ρ G l t ω = Zavg F.D ρ G l t ω' := by
  intro l
  induction l with
  | nil => intro G t ω ω' hG _ hs; exact F.D_local G t ω ω' hG hs
  | cons i l ih =>
    intro G t ω ω' hG hl hs
    have hl' : ∀ j ∈ l, ω j = ω' j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hi : ω i = ω' i := hl i List.mem_cons_self
    have hG' : ∀ j ∈ insert i G, ω j = ω' j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hG j hj
    simp only [Zavg]
    rw [ih G t ω ω' hG hl' hs, ih (insert i G) t ω ω' hG' hl' hs]

/-- A fallback average at time `t` is a function of the `2 ^ l.length` continuation outputs
listed by `cubeQ G l t`. -/
theorem Zavg_dep {ρ : ℝ} :
    ∀ (l : List ι) (G : Finset ι) (t : ℕ) (ω ω' : ∀ i, T i),
      (∀ c ∈ cubeQ G l t, F.D c.1 c.2 ω = F.D c.1 c.2 ω') →
      Zavg F.D ρ G l t ω = Zavg F.D ρ G l t ω' := by
  intro l
  induction l with
  | nil =>
    intro G t ω ω' h
    simp only [Zavg]
    exact h (G, t) (mem_cubeQ.mpr ⟨List.mem_singleton.mpr rfl, rfl⟩)
  | cons i l ih =>
    intro G t ω ω' h
    have h1 := ih G t ω ω' (fun c hc => h c (mem_cubeQ.mpr
      ⟨mem_cube_cons.mpr (Or.inl (mem_cubeQ.mp hc).1), (mem_cubeQ.mp hc).2⟩))
    have h2 := ih (insert i G) t ω ω' (fun c hc => h c (mem_cubeQ.mpr
      ⟨mem_cube_cons.mpr (Or.inr (mem_cubeQ.mp hc).1), (mem_cubeQ.mp hc).2⟩))
    simp only [Zavg]
    rw [h1, h2]

/-- Correlation of a test with the error of the fallback output of `S` at offset `d`. -/
noncomputable def corr (S : Finset ι) (d : ℕ) (g : ℕ → (∀ i, T i) → ℝ) : ℝ :=
  E (fun ω => ∑ s ∈ range F.r, (F.b ω - F.D S (s + 1 - d) ω) * g s ω)

/-- The correlation of the experiment is at most `ε`. -/
def Good (ε : ℝ) (x : Exp ι T) : Prop := |F.corr x.S x.d x.g| ≤ ε

/-- A correlation bound for every set of a cube passes to the fallback average. -/
theorem avg_corr {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ)
    (g : ℕ → (∀ i, T i) → ℝ) :
    ∀ (l : List ι) (G : Finset ι), (∀ S ∈ cube G l, |F.corr S d g| ≤ ε) →
      |E (fun ω => ∑ s ∈ range F.r,
          (F.b ω - Zavg F.D ρ G l (s + 1 - d) ω) * g s ω)| ≤ ε := by
  intro l
  induction l with
  | nil =>
    intro G h
    exact h G (List.mem_singleton.mpr rfl)
  | cons j l ih =>
    intro G h
    have h1 := ih G (fun S hS => h S (mem_cube_cons.mpr (Or.inl hS)))
    have h2 := ih (insert j G) (fun S hS => h S (mem_cube_cons.mpr (Or.inr hS)))
    have e : (fun ω => ∑ s ∈ range F.r,
          (F.b ω - Zavg F.D ρ G (j :: l) (s + 1 - d) ω) * g s ω)
        = fun ω => (1 - ρ) * (∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ G l (s + 1 - d) ω) * g s ω)
            + ρ * (∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ (insert j G) l (s + 1 - d) ω) * g s ω) := by
      funext ω
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Zavg]
      ring
    rw [e, E_add, E_const_mul, E_const_mul]
    have hρ' : 0 ≤ 1 - ρ := by linarith
    calc |(1 - ρ) * E (fun ω => ∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ G l (s + 1 - d) ω) * g s ω)
            + ρ * E (fun ω => ∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ (insert j G) l (s + 1 - d) ω) * g s ω)|
        ≤ |(1 - ρ) * E (fun ω => ∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ G l (s + 1 - d) ω) * g s ω)|
            + |ρ * E (fun ω => ∑ s ∈ range F.r,
              (F.b ω - Zavg F.D ρ (insert j G) l (s + 1 - d) ω) * g s ω)| :=
          abs_add_le _ _
      _ ≤ (1 - ρ) * ε + ρ * ε := by
          rw [abs_mul, abs_mul, abs_of_nonneg hρ', abs_of_nonneg hρ0]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hρ')
            (mul_le_mul_of_nonneg_left h2 hρ0)
      _ = ε := by ring

/-- The stopped difference of two fallback averages: stop index `s` (round `s + 1`),
offsets `d` and `d'`. -/
noncomputable def Zdiff (ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ) (s : ℕ)
    (ω : ∀ i, T i) : ℝ :=
  Zavg F.D ρ G l (s + 1 - d) ω - Zavg F.D ρ G' l (s + 1 - d') ω

theorem Zdiff_cons (ρ : ℝ) (G G' : Finset ι) (i : ι) (l : List ι) (d d' s : ℕ)
    (ω : ∀ i, T i) :
    F.Zdiff ρ G G' (i :: l) d d' s ω =
      (1 - ρ) * F.Zdiff ρ G G' l d d' s ω
        + ρ * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω := by
  simp only [Zdiff, Zavg]
  ring

theorem abs_Zdiff_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι) (l : List ι)
    (d d' s : ℕ) (ω : ∀ i, T i) : |F.Zdiff ρ G G' l d d' s ω| ≤ 1 := by
  obtain ⟨h1, h2⟩ := F.Zavg_mem hρ0 hρ1 l G (s + 1 - d) ω
  obtain ⟨h3, h4⟩ := F.Zavg_mem hρ0 hρ1 l G' (s + 1 - d') ω
  unfold Zdiff
  rw [abs_le]
  constructor <;> linarith

/-- The stopped difference reads the continuation outputs of its two averages. -/
theorem Zdiff_dep {ρ : ℝ} (G G' : Finset ι) (l : List ι) (d d' s : ℕ) (ω ω' : ∀ i, T i)
    (h : ∀ c ∈ cubeQ G l (s + 1 - d) ++ cubeQ G' l (s + 1 - d'),
      F.D c.1 c.2 ω = F.D c.1 c.2 ω') :
    F.Zdiff ρ G G' l d d' s ω = F.Zdiff ρ G G' l d d' s ω' := by
  unfold Zdiff
  rw [F.Zavg_dep l G (s + 1 - d) ω ω' (fun c hc => h c (List.mem_append_left _ hc)),
    F.Zavg_dep l G' (s + 1 - d') ω ω' (fun c hc => h c (List.mem_append_right _ hc))]

/-- The weighted `p`-th moment of a stopped difference. -/
noncomputable def Mom (p ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) : ℝ :=
  E (fun ω => ∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' l d d' s ω| ^ p)

/-- The test of the moment recursion: the stopping weight times the rounded power `q` of the
excluded child. -/
noncomputable def mtest (q : ℝ → ℝ) (ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) : ℕ → (∀ i, T i) → ℝ :=
  fun s ω => w s ω * q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)

theorem mtest_abs_le {q : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω) (s : ℕ) (ω : ∀ i, T i) :
    |F.mtest q ρ G G' l d d' w s ω| ≤ w s ω := by
  have hρ' : 0 ≤ 1 - ρ := by linarith
  have h1 : |(1 - ρ) * F.Zdiff ρ G G' l d d' s ω| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hρ']
    calc (1 - ρ) * |F.Zdiff ρ G G' l d d' s ω| ≤ 1 * 1 :=
          mul_le_mul (by linarith) (F.abs_Zdiff_le_one hρ0 hρ1 G G' l d d' s ω)
            (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  show |w s ω * q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)| ≤ w s ω
  rw [abs_mul, abs_of_nonneg (hw0 s ω)]
  exact mul_le_of_le_one_right (hw0 s ω) (hq _ h1)

/-- **The experiments of the moment recursion.**  For the optional labels `i :: l` and the
distinguished sets `G`, `G'`, the honest party is `i` and the test is `mtest` of the excluded
child.  It is run against every set of the two included cubes.  The recursion continues in
the excluded and in the included child.  The weight `w` reads the outputs `Qw`. -/
noncomputable def momentExps (q : ℝ → ℝ) (ρ : ℝ) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (Qw : ℕ → List (Finset ι × ℕ)) : List ι → Finset ι → Finset ι → List (Exp ι T)
  | [], _, _ => []
  | i :: l, G, G' =>
    (cube (insert i G) l).map
        (fun S => ⟨i, S, d, F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩)
      ++ (cube (insert i G') l).map
        (fun S => ⟨i, S, d', F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩)
      ++ momentExps q ρ d d' w Qw l G G'
      ++ momentExps q ρ d d' w Qw l (insert i G) (insert i G')

theorem momentExps_nil (q : ℝ → ℝ) (ρ : ℝ) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (Qw : ℕ → List (Finset ι × ℕ)) (G G' : Finset ι) :
    F.momentExps q ρ d d' w Qw [] G G' = [] := rfl

theorem momentExps_cons (q : ℝ → ℝ) (ρ : ℝ) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (Qw : ℕ → List (Finset ι × ℕ)) (i : ι) (l : List ι) (G G' : Finset ι) :
    F.momentExps q ρ d d' w Qw (i :: l) G G' =
      (cube (insert i G) l).map
          (fun S => ⟨i, S, d, F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩)
        ++ (cube (insert i G') l).map
          (fun S => ⟨i, S, d', F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩)
        ++ F.momentExps q ρ d d' w Qw l G G'
        ++ F.momentExps q ρ d d' w Qw l (insert i G) (insert i G') := rfl

/-- A property holds for the experiments below a node exactly when it holds for the tests of
the node against its two cubes and for the experiments below its two children. -/
theorem forall_momentExps_cons {q : ℝ → ℝ} {ρ : ℝ} {d d' : ℕ} {w : ℕ → (∀ i, T i) → ℝ}
    {Qw : ℕ → List (Finset ι × ℕ)} {i : ι} {l : List ι} {G G' : Finset ι}
    {P : Exp ι T → Prop} :
    (∀ x ∈ F.momentExps q ρ d d' w Qw (i :: l) G G', P x) ↔
      (∀ S ∈ cube (insert i G) l,
        P ⟨i, S, d, F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩) ∧
      (∀ S ∈ cube (insert i G') l,
        P ⟨i, S, d', F.mtest q ρ G G' l d d' w, mQ Qw G G' l d d'⟩) ∧
      (∀ x ∈ F.momentExps q ρ d d' w Qw l G G', P x) ∧
      ∀ x ∈ F.momentExps q ρ d d' w Qw l (insert i G) (insert i G'), P x := by
  rw [momentExps_cons]
  simp only [List.forall_mem_append, List.forall_mem_map, and_assoc]

/-- The moment recursion below a root with `m` optional labels uses `m * 2 ^ m`
experiments. -/
theorem length_momentExps (q : ℝ → ℝ) (ρ : ℝ) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (Qw : ℕ → List (Finset ι × ℕ)) (l : List ι) :
    ∀ G G' : Finset ι,
      (F.momentExps q ρ d d' w Qw l G G').length = l.length * 2 ^ l.length := by
  induction l with
  | nil => intro G G'; rfl
  | cons i l ih =>
    intro G G'
    rw [momentExps_cons, List.length_append, List.length_append, List.length_append,
      List.length_map, List.length_map, length_cube, length_cube, ih G G',
      ih (insert i G) (insert i G'), List.length_cons, pow_succ]
    ring

variable [∀ i, Nonempty (T i)]

theorem Mom_le_one {p ρ : ℝ} (hp : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι)
    (l : List ι) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) : F.Mom p ρ G G' l d d' w ≤ 1 := by
  refine E_le_of_le fun ω => ?_
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (hw1 ω)
  exact mul_le_of_le_one_right (hw0 s ω)
    (Real.rpow_le_one (abs_nonneg _) (F.abs_Zdiff_le_one hρ0 hρ1 G G' l d d' s ω) hp)

/-- **Fractional moment bound from the listed experiments.**  If every experiment of
`momentExps` has correlation at most `ε` and `q` approximates `phi p` within `η`, the
weighted `p`-th moment of the stopped difference is at most
`a^m + 2pρ(ε + η/2)(1 + a + ... + a^(m-1))`. -/
theorem moment_r {p ρ C η ε : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (Qw : ℕ → List (Finset ι × ℕ)) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) :
    ∀ (l : List ι) (G G' : Finset ι),
      (∀ x ∈ F.momentExps q ρ d d' w Qw l G G', F.Good ε x) →
      F.Mom p ρ G G' l d d' w ≤ Wbound p ρ C (ε + η / 2) l.length := by
  have hp0 : 0 < p := lt_trans one_pos hp
  have hη : 0 ≤ η := (abs_nonneg _).trans (hq.close 0 (by norm_num))
  intro l
  induction l with
  | nil =>
    intro G G' _
    have hW : Wbound p ρ C (ε + η / 2) ([] : List ι).length = 1 := by simp [Wbound]
    rw [hW]
    exact F.Mom_le_one hp0.le hρ0 hρ1 G G' [] d d' w hw0 hw1
  | cons i l ih =>
    intro G G' hx
    obtain ⟨hA, hB, hx0, hx1⟩ := F.forall_momentExps_cons.mp hx
    have hρ' : 0 ≤ 1 - ρ := by linarith
    let g : ℕ → (∀ i, T i) → ℝ := F.mtest q ρ G G' l d d' w
    -- the mixed term is controlled by the listed experiments
    have hmixed : |E (fun ω => ∑ s ∈ range F.r,
        g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)| ≤ 2 * ε := by
      have hA' := F.avg_corr hρ0 hρ1 d g l (insert i G) hA
      have hB' := F.avg_corr hρ0 hρ1 d' g l (insert i G') hB
      have e : (fun ω => ∑ s ∈ range F.r,
            g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
          = fun ω => (∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)
              - (∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G) l (s + 1 - d) ω) * g s ω) := by
        funext ω
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold Zdiff
        ring
      rw [e, E_sub]
      calc |E (fun ω => ∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)
              - E (fun ω => ∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G) l (s + 1 - d) ω) * g s ω)|
          ≤ |E (fun ω => ∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)|
              + |E (fun ω => ∑ s ∈ range F.r,
                (F.b ω - Zavg F.D ρ (insert i G) l (s + 1 - d) ω) * g s ω)| :=
            abs_sub _ _
        _ ≤ ε + ε := add_le_add hB' hA'
        _ = 2 * ε := by ring
    have h0 := ih G G' hx0
    have h1 := ih (insert i G) (insert i G') hx1
    -- pointwise scalar inequality, with the rounding error
    have hpt : ∀ ω, ∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' (i :: l) d d' s ω| ^ p ≤
        (1 - ρ) ^ p * (∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' l d d' s ω| ^ p)
        + p * ρ * (∑ s ∈ range F.r,
            g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
        + C * ρ ^ p * (∑ s ∈ range F.r,
            w s ω * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p)
        + p * ρ * η * (∑ s ∈ range F.r, w s ω) := by
      intro ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have h := hsc ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
        (ρ * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
      have e1 : |(1 - ρ) * F.Zdiff ρ G G' l d d' s ω| ^ p
          = (1 - ρ) ^ p * |F.Zdiff ρ G G' l d d' s ω| ^ p := by
        rw [abs_mul, abs_of_nonneg hρ', Real.mul_rpow hρ' (abs_nonneg _)]
      have e2 : |ρ * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p
          = ρ ^ p * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p := by
        rw [abs_mul, abs_of_nonneg hρ0, Real.mul_rpow hρ0 (abs_nonneg _)]
      rw [e1, e2] at h
      rw [F.Zdiff_cons]
      have hu : |(1 - ρ) * F.Zdiff ρ G G' l d d' s ω| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hρ']
        calc (1 - ρ) * |F.Zdiff ρ G G' l d d' s ω| ≤ 1 * 1 :=
              mul_le_mul (by linarith) (F.abs_Zdiff_le_one hρ0 hρ1 G G' l d d' s ω)
                (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hZ1 := F.abs_Zdiff_le_one hρ0 hρ1 (insert i G) (insert i G') l d d' s ω
      have hcl := hq.close _ hu
      have hφ : phi p ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
            * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω
          ≤ q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
            * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω + η := by
        have h3 : (phi p ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
              - q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω))
            * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω
            ≤ |phi p ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
              - q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)|
            * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h4 : |phi p ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
              - q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)|
            * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ≤ η * 1 :=
          mul_le_mul (by rw [abs_sub_comm]; exact hcl) hZ1 (abs_nonneg _) hη
        linarith
      have hm1 := mul_le_mul_of_nonneg_left h (hw0 s ω)
      have hm2 := mul_le_mul_of_nonneg_left hφ
        (mul_nonneg (mul_nonneg hp0.le hρ0) (hw0 s ω))
      show w s ω * |(1 - ρ) * F.Zdiff ρ G G' l d d' s ω
            + ρ * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p
          ≤ (1 - ρ) ^ p * (w s ω * |F.Zdiff ρ G G' l d d' s ω| ^ p)
            + p * ρ * (w s ω * q ((1 - ρ) * F.Zdiff ρ G G' l d d' s ω)
              * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
            + C * ρ ^ p * (w s ω * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p)
            + p * ρ * η * w s ω
      linarith
    have hpρη : 0 ≤ p * ρ * η := mul_nonneg (mul_nonneg hp0.le hρ0) hη
    have hE : F.Mom p ρ G G' (i :: l) d d' w ≤
        (1 - ρ) ^ p * F.Mom p ρ G G' l d d' w
        + p * ρ * E (fun ω => ∑ s ∈ range F.r,
            g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
        + C * ρ ^ p * F.Mom p ρ (insert i G) (insert i G') l d d' w
        + p * ρ * η := by
      have hpt' : ∀ ω, ∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' (i :: l) d d' s ω| ^ p ≤
          (1 - ρ) ^ p * (∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' l d d' s ω| ^ p)
          + p * ρ * (∑ s ∈ range F.r,
              g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
          + C * ρ ^ p * (∑ s ∈ range F.r,
              w s ω * |F.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p)
          + p * ρ * η := by
        intro ω
        have h2 := hpt ω
        have h3 := mul_le_mul_of_nonneg_left (hw1 ω) hpρη
        linarith
      unfold Mom
      refine (E_mono hpt').trans_eq ?_
      rw [E_add, E_const, E_add, E_add, E_const_mul, E_const_mul, E_const_mul]
    have hpρ : 0 ≤ p * ρ := mul_nonneg hp0.le hρ0
    have ha1 : 0 ≤ (1 - ρ) ^ p := Real.rpow_nonneg hρ' p
    have ha2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    have hmix' : p * ρ * E (fun ω => ∑ s ∈ range F.r,
        g s ω * F.Zdiff ρ (insert i G) (insert i G') l d d' s ω) ≤ p * ρ * (2 * ε) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmixed) hpρ
    have hW : Wbound p ρ C (ε + η / 2) (i :: l).length
        = contr p ρ C * Wbound p ρ C (ε + η / 2) l.length + 2 * p * ρ * (ε + η / 2) := by
      simp only [Wbound, List.length_cons, geom_sum_succ, pow_succ]
      ring
    rw [hW]
    have hm0 := mul_le_mul_of_nonneg_left h0 ha1
    have hm1 := mul_le_mul_of_nonneg_left h1 ha2
    unfold contr
    nlinarith

/-- First-moment form of the moment bound from the listed experiments. -/
theorem moment_abs_r {p ρ C η ε : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) {q : ℝ → ℝ} (hq : Approx p η q) (hε : 0 ≤ ε) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (Qw : ℕ → List (Finset ι × ℕ)) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) (l : List ι) (G G' : Finset ι)
    (hx : ∀ x ∈ F.momentExps q ρ d d' w Qw l G G', F.Good ε x) :
    E (fun ω => ∑ s ∈ range F.r, w s ω * |F.Zdiff ρ G G' l d d' s ω|)
      ≤ Wbound p ρ C (ε + η / 2) l.length ^ (1 / p) := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hq.close 0 (by norm_num))
  exact weighted_rpow_mean hp F.r w (fun s ω => F.Zdiff ρ G G' l d d' s ω) hw0 hw1
    (Wbound_pos (by linarith) hρ0 hρ1 hC (by linarith) l.length)
    (F.moment_r hp hρ0 hρ1.le hC hsc hq d d' w Qw hw0 hw1 l G G' hx)

end Fallback

end Coin13
