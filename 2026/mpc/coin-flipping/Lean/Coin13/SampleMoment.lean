module
public import Coin13.Moment
public import Coin13.SampleScalar

@[expose] public section

/-!
# The sampled fractional moment bound

This file proves the moment recursion of the section "Sampling when the number of parties
grows" from finite experiments.

* `Fallback` holds the fallback outputs of a protocol, without any security assumption.
* `Experiment` is one sampled deviation: the sampler's coins and their law, the honest
  party, the random surviving set, the offset and the signed test.  `Fallback.ObsBound`
  is Lemma `observable` for that single experiment, with the absolute value taken after
  averaging over the coins.
* `Fallback.splitExp` is the experiment of the mixed term at one depth of the recursion:
  a prefix of membership bits with probability `θ`, `N` independent suffixes that estimate
  the excluded child, and one independent suffix for the included child.
* `Fallback.sampled_moment` bounds the exact moment by
  `a^m + (2pρε + 2C/√N)(1 + a + ... + a^(m-1))` from these experiments alone.

The exact averages `Zavg` only appear in the analysis.  The tests evaluate `φ` at the
empirical mean of `N` sampled differences.
-/

namespace Coin13.Sampling

open Finset

/-! ### Sampled subsets -/

section Sel

variable {ι : Type*} [DecidableEq ι]

/-- The superset of `G` selected from the labels `l` by the membership bits `c`. -/
def sel (G : Finset ι) : List ι → List Bool → Finset ι
  | i :: l, true :: c => insert i (sel G l c)
  | _ :: l, false :: c => sel G l c
  | _, _ => G

theorem sel_nil (G : Finset ι) (c : List Bool) : sel G [] c = G := by
  cases c with
  | nil => rfl
  | cons b c => cases b <;> rfl

theorem sel_cons_true (G : Finset ι) (i : ι) (l : List ι) (c : List Bool) :
    sel G (i :: l) (true :: c) = insert i (sel G l c) := rfl

theorem sel_cons_false (G : Finset ι) (i : ι) (l : List ι) (c : List Bool) :
    sel G (i :: l) (false :: c) = sel G l c := rfl

theorem subset_sel (G : Finset ι) : ∀ (l : List ι) (c : List Bool), G ⊆ sel G l c
  | [], c => by rw [sel_nil]
  | _ :: _, [] => Finset.Subset.refl G
  | i :: l, true :: c => (subset_sel G l c).trans (Finset.subset_insert i _)
  | _ :: l, false :: c => subset_sel G l c

theorem mem_sel {G : Finset ι} {j : ι} :
    ∀ (l : List ι) (c : List Bool), j ∈ sel G l c → j ∈ G ∨ j ∈ l
  | [], c, h => by
    rw [sel_nil] at h
    exact Or.inl h
  | _ :: _, [], h => Or.inl h
  | i :: l, true :: c, h => by
    have h' : j ∈ insert i (sel G l c) := h
    rcases Finset.mem_insert.mp h' with rfl | h''
    · exact Or.inr List.mem_cons_self
    · rcases mem_sel l c h'' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1)
  | _ :: l, false :: c, h => by
    have h' : j ∈ sel G l c := h
    rcases mem_sel l c h' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem sel_insert (j : ι) (G : Finset ι) :
    ∀ (l : List ι) (c : List Bool), sel (insert j G) l c = insert j (sel G l c)
  | [], c => by rw [sel_nil, sel_nil]
  | _ :: _, [] => rfl
  | i :: l, true :: c => by
    rw [sel_cons_true, sel_cons_true, sel_insert j G l c]
    exact Finset.insert_comm i j _
  | _ :: l, false :: c => sel_insert j G l c

end Sel

section Bridge

variable {ι : Type*} [DecidableEq ι] {T : ι → Type*}

/-- **Split of the weights.**  The average `Zavg` over a random superset is the expectation
of one sampled fallback output: each label is added independently with probability `ρ`. -/
theorem Zavg_eq_Bexp (D : Finset ι → ℕ → (∀ i, T i) → ℝ) (ρ : ℝ) (t : ℕ) (ω : ∀ i, T i) :
    ∀ (l : List ι) (G : Finset ι),
      Zavg D ρ G l t ω = Bexp ρ l.length (fun c => D (sel G l c) t ω)
  | [], _ => rfl
  | i :: l, G => by
    have h0 := Zavg_eq_Bexp D ρ t ω l G
    have h1 := Zavg_eq_Bexp D ρ t ω l (insert i G)
    simp only [sel_insert] at h1
    show (1 - ρ) * Zavg D ρ G l t ω + ρ * Zavg D ρ (insert i G) l t ω = _
    rw [h0, h1]
    exact (Bexp_succ ρ l.length (fun c => D (sel G (i :: l) c) t ω)).symm

end Bridge

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-! ### Fallback outputs and experiments -/

/-- The fallback outputs of a protocol on product tapes: `D S t` is the output of the set
`S` when everybody else falls silent after `t` rounds, and `b` is the designated honest
output.  No security property is part of this structure. -/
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
  D_nonneg : ∀ S t ω, 0 ≤ D S t ω
  D_le_one : ∀ S t ω, D S t ω ≤ 1
  D_local : ∀ S t (ω ω' : ∀ i, T i), (∀ j ∈ S, ω j = ω' j) → same t ω ω' →
    D S t ω = D S t ω'
  /-- the designated honest output -/
  b : (∀ i, T i) → ℝ
  b_bit : ∀ ω, b ω = 0 ∨ b ω = 1

/-- The fallback outputs of a `System`, forgetting its security hypotheses. -/
def System.toFallback (Sys : System ι T) : Fallback ι T where
  r := Sys.r
  same := Sys.same
  same_mono := Sys.same_mono
  same_zero := Sys.same_zero
  D := Sys.D
  D_nonneg := Sys.D_nonneg
  D_le_one := Sys.D_le_one
  D_local := Sys.D_local
  b := Sys.b
  b_bit := Sys.b_bit

/-- A sampled deviation: the sampler's coins `K` with their law `A`, the honest party `i`,
the surviving set `S`, the offset `d` and the signed test `g`.  The set and the test may
depend on the coins. -/
structure Experiment (ι : Type*) (T : ι → Type*) where
  /-- the sampler's coins -/
  K : Type
  /-- the law of the coins, as an expectation operator -/
  A : (K → ℝ) → ℝ
  /-- the honest party -/
  i : ι
  /-- the surviving set -/
  S : K → Finset ι
  /-- the offset of the cutoff -/
  d : ℕ
  /-- the signed test at stop index `s` -/
  g : K → ℕ → (∀ i, T i) → ℝ

namespace Fallback

variable (F : Fallback ι T)

/-- The correlation of a test with `b - D S` at the stopped cutoff, on fixed coins. -/
noncomputable def corr (S : Finset ι) (d : ℕ) (g : ℕ → (∀ i, T i) → ℝ) : ℝ :=
  E (fun ω => ∑ s ∈ range F.r, (F.b ω - F.D S (s + 1 - d) ω) * g s ω)

/-- Lemma `observable` for one sampled experiment.  The absolute value is taken after
averaging over the sampler's coins. -/
def ObsBound (ε : ℝ) (X : Experiment ι T) : Prop :=
  |X.A (fun κ => F.corr (X.S κ) X.d (X.g κ))| ≤ ε

/-- The experiment is a deviation that the coalition of everybody except `X.i` can run:
the coins have a law, the honest party always survives, and on all coins the test is
computable from the other tapes and the public prefix, with total absolute mass at most
one. -/
structure Legit (X : Experiment ι T) : Prop where
  mean : IsMean X.A
  mem : ∀ κ, X.i ∈ X.S κ
  d_le : X.d ≤ 1
  obs : ∀ κ s, s < F.r → Obs F.same X.i (s + 1) (X.g κ s)
  sum_le : ∀ κ ω, ∑ s ∈ range F.r, |X.g κ s ω| ≤ 1

/-- One sampled difference of fallback outputs: the subset `c` of the labels `l` is added
to both distinguished sets. -/
noncomputable def smp (G G' : Finset ι) (l : List ι) (d d' s : ℕ) (ω : ∀ i, T i)
    (c : List Bool) : ℝ :=
  F.D (sel G l c) (s + 1 - d) ω - F.D (sel G' l c) (s + 1 - d') ω

/-- The exact stopped difference of two fallback averages. -/
noncomputable def Zd (ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' s : ℕ)
    (ω : ∀ i, T i) : ℝ :=
  Zavg F.D ρ G l (s + 1 - d) ω - Zavg F.D ρ G' l (s + 1 - d') ω

theorem abs_smp_le_one (G G' : Finset ι) (l : List ι) (d d' s : ℕ) (ω : ∀ i, T i)
    (c : List Bool) : |F.smp G G' l d d' s ω c| ≤ 1 := by
  have h1 := F.D_nonneg (sel G l c) (s + 1 - d) ω
  have h2 := F.D_le_one (sel G l c) (s + 1 - d) ω
  have h3 := F.D_nonneg (sel G' l c) (s + 1 - d') ω
  have h4 := F.D_le_one (sel G' l c) (s + 1 - d') ω
  unfold smp
  rw [abs_le]
  constructor <;> linarith

theorem Zavg_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G : Finset ι) (l : List ι) (t : ℕ)
    (ω : ∀ i, T i) : 0 ≤ Zavg F.D ρ G l t ω ∧ Zavg F.D ρ G l t ω ≤ 1 := by
  rw [Zavg_eq_Bexp]
  have hB := isMean_Bexp hρ0 hρ1 l.length
  exact ⟨hB.nonneg fun c => F.D_nonneg _ _ _, hB.le_const fun c => F.D_le_one _ _ _⟩

/-- The exact difference is the expectation of one sampled difference. -/
theorem Bexp_smp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι) (l : List ι)
    (d d' s : ℕ) (ω : ∀ i, T i) :
    Bexp ρ l.length (F.smp G G' l d d' s ω) = F.Zd ρ G G' l d d' s ω := by
  unfold Zd
  rw [Zavg_eq_Bexp, Zavg_eq_Bexp]
  exact (isMean_Bexp hρ0 hρ1 l.length).sub _ _

theorem abs_Zd_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι) (l : List ι)
    (d d' s : ℕ) (ω : ∀ i, T i) : |F.Zd ρ G G' l d d' s ω| ≤ 1 := by
  obtain ⟨h1, h2⟩ := F.Zavg_mem hρ0 hρ1 G l (s + 1 - d) ω
  obtain ⟨h3, h4⟩ := F.Zavg_mem hρ0 hρ1 G' l (s + 1 - d') ω
  unfold Zd
  rw [abs_le]
  constructor <;> linarith

theorem Zd_cons (ρ : ℝ) (G G' : Finset ι) (i : ι) (l : List ι) (d d' s : ℕ)
    (ω : ∀ i, T i) :
    F.Zd ρ G G' (i :: l) d d' s ω =
      (1 - ρ) * F.Zd ρ G G' l d d' s ω
        + ρ * F.Zd ρ (insert i G) (insert i G') l d d' s ω := by
  simp only [Zd, Zavg]
  ring

/-- A sampled fallback output that does not involve party `i` is computable by the
coalition of everybody except `i` once its cutoff has passed. -/
theorem D_sel_obs {i : ι} {G : Finset ι} {l : List ι} (hG : i ∉ G) (hl : i ∉ l)
    (c : List Bool) {t s : ℕ} (hts : t ≤ s) {ω ω' : ∀ i, T i}
    (h : Indist F.same i s ω ω') : F.D (sel G l c) t ω = F.D (sel G l c) t ω' := by
  refine F.D_local _ t ω ω' ?_ (F.same_mono hts h.2)
  intro j hj
  refine h.1 j ?_
  rintro rfl
  rcases mem_sel l c hj with h1 | h1
  · exact hG h1
  · exact hl h1

/-- The weighted `p`-th moment of a stopped difference.  The weights `w s` are the
conditional law of a randomized stop. -/
noncomputable def Mom (p ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) : ℝ :=
  E (fun ω => ∑ s ∈ range F.r, w s ω * |F.Zd ρ G G' l d d' s ω| ^ p)

theorem Mom_nonneg (p ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω) : 0 ≤ F.Mom p ρ G G' l d d' w :=
  E_nonneg fun ω => Finset.sum_nonneg fun s _ =>
    mul_nonneg (hw0 s ω) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The test of the mixed term on a fixed root: the stop weight times `φ` of the empirical
estimate of the excluded child, computed from the `N` sampled suffixes `ξ`. -/
noncomputable def stepTest (p ρ : ℝ) {N : ℕ} (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) (ξ : Fin N → List Bool) (s : ℕ) (ω : ∀ i, T i) : ℝ :=
  w s ω * phi p ((1 - ρ) * emp (F.smp G G' l d d' s ω) ξ)

/-- The correlation of the test with one side of the included child, averaged over the
independent suffix of that child. -/
noncomputable def sideCorr (p ρ : ℝ) {N : ℕ} (i : ι) (l : List ι) (G G' : Finset ι)
    (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ) (Gs : Finset ι) (ds : ℕ)
    (ξ : Fin N → List Bool) : ℝ :=
  Bexp ρ l.length (fun c =>
    F.corr (sel (insert i Gs) l c) ds (F.stepTest p ρ G G' l d d' w ξ))

/-- The experiment of the mixed term for a family of roots indexed by `Q`.  The coins are
the root coins `q`, the `N` suffixes `ξ` of the estimate and the suffix `c` of the included
child.  `Gs` and `ds` select the side of the difference. -/
noncomputable def mixExp (p ρ : ℝ) (N : ℕ) {Q : Type} (M : (Q → ℝ) → ℝ) (i : ι)
    (l : List ι) (Gq Gq' : Q → Finset ι) (d d' : ℕ) (w : Q → ℕ → (∀ i, T i) → ℝ)
    (Gs : Q → Finset ι) (ds : ℕ) : Experiment ι T where
  K := Q × (Fin N → List Bool) × List Bool
  A := fun f => M (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
    Bexp ρ l.length (fun c => f (q, ξ, c))))
  i := i
  S := fun x => sel (insert i (Gs x.1)) l x.2.2
  d := ds
  g := fun x => F.stepTest p ρ (Gq x.1) (Gq' x.1) l d d' (w x.1) x.2.1

variable [∀ i, Nonempty (T i)]

theorem Mom_le_one {p ρ : ℝ} (hp : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι)
    (l : List ι) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) : F.Mom p ρ G G' l d d' w ≤ 1 := by
  refine E_le_of_le fun ω => ?_
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (hw1 ω)
  exact mul_le_of_le_one_right (hw0 s ω)
    (Real.rpow_le_one (abs_nonneg _) (F.abs_Zd_le_one hρ0 hρ1 G G' l d d' s ω) hp)

/-- **One step of the sampled recursion on a fixed root.**  Split the first label `i`.  The
test uses the empirical estimate of the excluded child.  The estimate costs `2C/√N` by the
empirical mean estimate, and the mixed term is a difference of two correlations of the same
test with the two sides of the included child. -/
theorem mom_step_fixed {p ρ C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hsd : DisplacedIneq p C) {N : ℕ} (hN : 0 < N) (i : ι) (l : List ι)
    (G G' : Finset ι) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range F.r, w s ω ≤ 1) :
    F.Mom p ρ G G' (i :: l) d d' w ≤
      (1 - ρ) ^ p * F.Mom p ρ G G' l d d' w
      + C * ρ ^ p * F.Mom p ρ (insert i G) (insert i G') l d d' w
      + p * ρ * Iexp (Bexp ρ l.length) N (fun ξ =>
          F.sideCorr p ρ i l G G' d d' w G' d' ξ - F.sideCorr p ρ i l G G' d d' w G d ξ)
      + 2 * C / Real.sqrt N := by
  have hp0 : 0 < p := by linarith
  have hρ' : 0 ≤ 1 - ρ := by linarith
  have hB := isMean_Bexp hρ0 hρ1 l.length
  have hI := isMean_Iexp hB N
  -- the pointwise inequality
  have hpt : ∀ (ξ : Fin N → List Bool) (ω : ∀ i, T i),
      ∑ s ∈ range F.r, w s ω * |F.Zd ρ G G' (i :: l) d d' s ω| ^ p ≤
        (1 - ρ) ^ p * (∑ s ∈ range F.r, w s ω * |F.Zd ρ G G' l d d' s ω| ^ p)
        + C * ρ ^ p * (∑ s ∈ range F.r,
            w s ω * |F.Zd ρ (insert i G) (insert i G') l d d' s ω| ^ p)
        + p * ρ * (∑ s ∈ range F.r, F.stepTest p ρ G G' l d d' w ξ s ω
            * F.Zd ρ (insert i G) (insert i G') l d d' s ω)
        + 2 * C * (∑ s ∈ range F.r,
            w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|) := by
    intro ξ ω
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hest1 : |emp (F.smp G G' l d d' s ω) ξ| ≤ 1 :=
      abs_emp_le (F.abs_smp_le_one G G' l d d' s ω) ξ
    have hZ01 : |F.Zd ρ G G' l d d' s ω| ≤ 1 := F.abs_Zd_le_one hρ0 hρ1 G G' l d d' s ω
    have h := hsd ((1 - ρ) * F.Zd ρ G G' l d d' s ω)
      ((1 - ρ) * emp (F.smp G G' l d d' s ω) ξ)
      (ρ * F.Zd ρ (insert i G) (insert i G') l d d' s ω)
    have e1 : |(1 - ρ) * F.Zd ρ G G' l d d' s ω| ^ p
        = (1 - ρ) ^ p * |F.Zd ρ G G' l d d' s ω| ^ p := by
      rw [abs_mul, abs_of_nonneg hρ', Real.mul_rpow hρ' (abs_nonneg _)]
    have e2 : |ρ * F.Zd ρ (insert i G) (insert i G') l d d' s ω| ^ p
        = ρ ^ p * |F.Zd ρ (insert i G) (insert i G') l d d' s ω| ^ p := by
      rw [abs_mul, abs_of_nonneg hρ0, Real.mul_rpow hρ0 (abs_nonneg _)]
    have e3 : |(1 - ρ) * F.Zd ρ G G' l d d' s ω - (1 - ρ) * emp (F.smp G G' l d d' s ω) ξ| ^ p
        ≤ 2 * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω| := by
      have e4 : (1 - ρ) * F.Zd ρ G G' l d d' s ω - (1 - ρ) * emp (F.smp G G' l d d' s ω) ξ
          = (1 - ρ) * (F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ) := by ring
      rw [e4, abs_mul, abs_of_nonneg hρ', Real.mul_rpow hρ' (abs_nonneg _),
        abs_sub_comm (emp (F.smp G G' l d d' s ω) ξ)]
      have h5 : (1 - ρ) ^ p ≤ 1 := Real.rpow_le_one hρ' (by linarith) hp0.le
      have h6 : |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      have h7 := abs_rpow_le_two_mul hp1.le hp2 h6
      have h8 : 0 ≤ |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| ^ p :=
        Real.rpow_nonneg (abs_nonneg _) _
      calc (1 - ρ) ^ p * |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| ^ p
          ≤ 1 * |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| ^ p :=
            mul_le_mul_of_nonneg_right h5 h8
        _ = |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| ^ p := one_mul _
        _ ≤ 2 * |F.Zd ρ G G' l d d' s ω - emp (F.smp G G' l d d' s ω) ξ| := h7
    rw [e1, e2] at h
    rw [F.Zd_cons]
    have hw := hw0 s ω
    have h9 := mul_le_mul_of_nonneg_left h hw
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hC) hw
    show w s ω * |(1 - ρ) * F.Zd ρ G G' l d d' s ω
          + ρ * F.Zd ρ (insert i G) (insert i G') l d d' s ω| ^ p
        ≤ (1 - ρ) ^ p * (w s ω * |F.Zd ρ G G' l d d' s ω| ^ p)
          + C * ρ ^ p * (w s ω * |F.Zd ρ (insert i G) (insert i G') l d d' s ω| ^ p)
          + p * ρ * (w s ω * phi p ((1 - ρ) * emp (F.smp G G' l d d' s ω) ξ)
              * F.Zd ρ (insert i G) (insert i G') l d d' s ω)
          + 2 * C * (w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|)
    linarith
  -- expectation over the tapes
  have hE1 : ∀ ξ : Fin N → List Bool,
      F.Mom p ρ G G' (i :: l) d d' w ≤
        (1 - ρ) ^ p * F.Mom p ρ G G' l d d' w
        + C * ρ ^ p * F.Mom p ρ (insert i G) (insert i G') l d d' w
        + p * ρ * E (fun ω => ∑ s ∈ range F.r, F.stepTest p ρ G G' l d d' w ξ s ω
            * F.Zd ρ (insert i G) (insert i G') l d d' s ω)
        + 2 * C * E (fun ω => ∑ s ∈ range F.r,
            w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|) := by
    intro ξ
    unfold Mom
    refine (E_mono (hpt ξ)).trans_eq ?_
    rw [E_add, E_add, E_add, E_const_mul, E_const_mul, E_const_mul, E_const_mul]
  -- expectation over the estimate
  have hI1 : F.Mom p ρ G G' (i :: l) d d' w ≤
        (1 - ρ) ^ p * F.Mom p ρ G G' l d d' w
        + C * ρ ^ p * F.Mom p ρ (insert i G) (insert i G') l d d' w
        + p * ρ * Iexp (Bexp ρ l.length) N (fun ξ =>
            E (fun ω => ∑ s ∈ range F.r, F.stepTest p ρ G G' l d d' w ξ s ω
              * F.Zd ρ (insert i G) (insert i G') l d d' s ω))
        + 2 * C * Iexp (Bexp ρ l.length) N (fun ξ =>
            E (fun ω => ∑ s ∈ range F.r,
              w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|)) := by
    have h := hI.mono _ _ hE1
    rw [hI.const, hI.add, hI.add, hI.add, hI.const, hI.const, hI.smul, hI.smul] at h
    exact h
  -- the estimate
  have herr : Iexp (Bexp ρ l.length) N (fun ξ =>
      E (fun ω => ∑ s ∈ range F.r,
        w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|))
      ≤ 1 / Real.sqrt N := by
    rw [hI.E_comm]
    refine E_le_of_le fun ω => ?_
    rw [hI.sum]
    have hsq : (0 : ℝ) ≤ 1 / Real.sqrt N := by positivity
    calc ∑ s ∈ range F.r, Iexp (Bexp ρ l.length) N (fun ξ =>
            w s ω * |emp (F.smp G G' l d d' s ω) ξ - F.Zd ρ G G' l d d' s ω|)
        ≤ ∑ s ∈ range F.r, w s ω * (1 / Real.sqrt N) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [hI.smul]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 s ω)
          have h := Iexp_abs_emp_sub_le hB (h := F.smp G G' l d d' s ω)
            (F.abs_smp_le_one G G' l d d' s ω) hN
          rwa [F.Bexp_smp hρ0 hρ1] at h
      _ = (∑ s ∈ range F.r, w s ω) * (1 / Real.sqrt N) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / Real.sqrt N) := mul_le_mul_of_nonneg_right (hw1 ω) hsq
      _ = 1 / Real.sqrt N := one_mul _
  -- the mixed term
  have hmix : ∀ ξ : Fin N → List Bool,
      E (fun ω => ∑ s ∈ range F.r, F.stepTest p ρ G G' l d d' w ξ s ω
          * F.Zd ρ (insert i G) (insert i G') l d d' s ω)
        = F.sideCorr p ρ i l G G' d d' w G' d' ξ - F.sideCorr p ρ i l G G' d d' w G d ξ := by
    intro ξ
    unfold sideCorr corr
    rw [hB.E_comm, hB.E_comm, ← E_sub]
    refine E_congr fun ω => ?_
    rw [hB.sum, hB.sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hB.mul_const, hB.mul_const, hB.sub, hB.sub, hB.const]
    unfold Zd
    rw [Zavg_eq_Bexp, Zavg_eq_Bexp]
    ring
  rw [funext hmix] at hI1
  have h2C : (0 : ℝ) ≤ 2 * C := by positivity
  have h11 := mul_le_mul_of_nonneg_left herr h2C
  have e5 : 2 * C * (1 / Real.sqrt N) = 2 * C / Real.sqrt N := by ring
  linarith

/-- **One step of the sampled recursion for a family of roots.**  The two correlations of
the mixed term are bounded by the two experiments `mixExp`, after averaging over the root
coins. -/
theorem mom_step {p ρ C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hsd : DisplacedIneq p C) {N : ℕ} (hN : 0 < N) {Q : Type}
    {M : (Q → ℝ) → ℝ} (hM : IsMean M) (i : ι) (l : List ι) (Gq Gq' : Q → Finset ι)
    (d d' : ℕ) (w : Q → ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ q s ω, 0 ≤ w q s ω)
    (hw1 : ∀ q ω, ∑ s ∈ range F.r, w q s ω ≤ 1) {ε : ℝ}
    (hA : F.ObsBound ε (F.mixExp p ρ N M i l Gq Gq' d d' w Gq d))
    (hB : F.ObsBound ε (F.mixExp p ρ N M i l Gq Gq' d d' w Gq' d')) :
    M (fun q => F.Mom p ρ (Gq q) (Gq' q) (i :: l) d d' (w q)) ≤
      (1 - ρ) ^ p * M (fun q => F.Mom p ρ (Gq q) (Gq' q) l d d' (w q))
      + C * ρ ^ p
        * M (fun q => F.Mom p ρ (insert i (Gq q)) (insert i (Gq' q)) l d d' (w q))
      + (2 * p * ρ * ε + 2 * C / Real.sqrt N) := by
  have hBm := isMean_Bexp hρ0 hρ1 l.length
  have hI := isMean_Iexp hBm N
  have hA' : |M (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
      F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq q) d ξ))| ≤ ε := hA
  have hB' : |M (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
      F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq' q) d' ξ))| ≤ ε := hB
  have h1 := hM.mono _ _ (fun q => F.mom_step_fixed hp1 hp2 hρ0 hρ1 hC hsd hN i l
    (Gq q) (Gq' q) d d' (w q) (hw0 q) (hw1 q))
  have e : (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
        F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq' q) d' ξ
          - F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq q) d ξ))
      = fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
            F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq' q) d' ξ)
          - Iexp (Bexp ρ l.length) N (fun ξ =>
            F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq q) d ξ) :=
    funext fun q => hI.sub _ _
  rw [hM.add, hM.add, hM.add, hM.smul, hM.smul, hM.smul, hM.const, e, hM.sub] at h1
  have h2 := abs_le.mp hA'
  have h3 := abs_le.mp hB'
  have hpρ : 0 ≤ p * ρ := mul_nonneg (by linarith) hρ0
  have h4 := mul_le_mul_of_nonneg_left
    (show M (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
          F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq' q) d' ξ))
        - M (fun q => Iexp (Bexp ρ l.length) N (fun ξ =>
          F.sideCorr p ρ i l (Gq q) (Gq' q) d d' (w q) (Gq q) d ξ)) ≤ 2 * ε by
      linarith [h2.1, h3.2]) hpρ
  linarith

end Fallback

/-! ### The recursion over the labels -/

/-- The bound of the sampled recursion after `m` labels:
`a^m + c (1 + a + ... + a^(m-1))`. -/
noncomputable def Sbound (a c : ℝ) (m : ℕ) : ℝ := a ^ m + c * ∑ j ∈ range m, a ^ j

theorem Sbound_zero (a c : ℝ) : Sbound a c 0 = 1 := by simp [Sbound]

theorem Sbound_succ (a c : ℝ) (m : ℕ) : Sbound a c (m + 1) = a * Sbound a c m + c := by
  simp only [Sbound, geom_sum_succ, pow_succ]
  ring

theorem Sbound_pos {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (m : ℕ) : 0 < Sbound a c m := by
  unfold Sbound
  have h1 : 0 < a ^ m := pow_pos ha m
  have h2 : 0 ≤ ∑ j ∈ range m, a ^ j := Finset.sum_nonneg fun j _ => (pow_pos ha j).le
  have h3 := mul_nonneg hc h2
  linarith

/-- The closed form of the bound: `Sbound a c m ≤ a^m + c/(1-a)` for `0 ≤ a < 1`. -/
theorem Sbound_le {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : 0 ≤ c) (m : ℕ) :
    Sbound a c m ≤ a ^ m + c / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith
  have hgeom : ∑ j ∈ range m, a ^ j ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ h1a]
    have h := geom_sum_mul_neg a m
    have hpow : 0 ≤ a ^ m := pow_nonneg ha0 m
    linarith
  unfold Sbound
  have h2 := mul_le_mul_of_nonneg_left hgeom hc
  have h3 : c * (1 / (1 - a)) = c / (1 - a) := by ring
  linarith

/-- The law of the root coins together with a prefix of `n` membership bits, each `true`
with probability `θ`. -/
noncomputable def preLaw {K : Type} (A₀ : (K → ℝ) → ℝ) (θ : ℝ) (n : ℕ) :
    (K × List Bool → ℝ) → ℝ :=
  fun f => A₀ (fun κ => Bexp θ n (fun c => f (κ, c)))

theorem isMean_preLaw {K : Type} {A₀ : (K → ℝ) → ℝ} (hA₀ : IsMean A₀) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) : IsMean (preLaw A₀ θ n) :=
  hA₀.comp fun _ => isMean_Bexp hθ0 hθ1 n

namespace Fallback

variable (F : Fallback ι T)

/-- **The experiment of the mixed term at one depth.**  The labels are split as
`rpre.reverse ++ i :: l`.  Membership of the labels of `rpre` is decided by prefix bits of
probability `θ` (the head of `rpre` is the label decided last), `i` is the honest label,
and the labels of `l` are sampled with probability `ρ`: `N` times for the estimate of the
excluded child and once for the included child.  `Gs` and `ds` select the side. -/
noncomputable def splitExp (p ρ θ : ℝ) (N : ℕ) {K : Type} (A₀ : (K → ℝ) → ℝ)
    (G G' : Finset ι) (d d' : ℕ) (w : K → ℕ → (∀ i, T i) → ℝ) (rpre : List ι) (i : ι)
    (l : List ι) (Gs : Finset ι) (ds : ℕ) : Experiment ι T :=
  F.mixExp p ρ N (preLaw A₀ θ rpre.length) i l (fun x => sel G rpre x.2)
    (fun x => sel G' rpre x.2) d d' (fun x => w x.1) (fun x => sel Gs rpre x.2) ds

variable [∀ i, Nonempty (T i)]

/-- The recursion at depth `rpre.length`, by induction on the remaining labels. -/
theorem sampled_moment_aux {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 ≤ a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) {K : Type} {A₀ : (K → ℝ) → ℝ} (hA₀ : IsMean A₀) (G G' : Finset ι)
    (L : List ι) (d d' : ℕ) (w : K → ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ κ s ω, 0 ≤ w κ s ω)
    (hw1 : ∀ κ ω, ∑ s ∈ range F.r, w κ s ω ≤ 1) {ε : ℝ}
    (hobs : ∀ rpre i l, rpre.reverse ++ i :: l = L →
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G d) ∧
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G' d')) :
    ∀ (l rpre : List ι), rpre.reverse ++ l = L →
      preLaw A₀ θ rpre.length
          (fun x => F.Mom p ρ (sel G rpre x.2) (sel G' rpre x.2) l d d' (w x.1))
        ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) l.length := by
  intro l
  induction l with
  | nil =>
    intro rpre _
    rw [List.length_nil, Sbound_zero]
    exact (isMean_preLaw hA₀ hθ0 hθ1 _).le_const fun x =>
      F.Mom_le_one (by linarith) hρ0 hρ1 _ _ _ d d' _ (hw0 x.1) (hw1 x.1)
  | cons i l ih =>
    intro rpre hL
    have hM := isMean_preLaw hA₀ hθ0 hθ1 rpre.length
    obtain ⟨hA, hB⟩ := hobs rpre i l hL
    have hstep := F.mom_step hp1 hp2 hρ0 hρ1 hC hsd hN hM i l (fun x => sel G rpre x.2)
      (fun x => sel G' rpre x.2) d d' (fun x => w x.1) (fun x => hw0 x.1)
      (fun x => hw1 x.1) hA hB
    have hL' : (i :: rpre).reverse ++ l = L := by
      rw [List.reverse_cons, List.append_assoc]
      exact hL
    have hih := ih (i :: rpre) hL'
    -- the new prefix bit splits the law
    have e : preLaw A₀ θ (i :: rpre).length (fun x =>
          F.Mom p ρ (sel G (i :: rpre) x.2) (sel G' (i :: rpre) x.2) l d d' (w x.1))
        = (1 - θ) * preLaw A₀ θ rpre.length (fun x =>
              F.Mom p ρ (sel G rpre x.2) (sel G' rpre x.2) l d d' (w x.1))
          + θ * preLaw A₀ θ rpre.length (fun x =>
              F.Mom p ρ (insert i (sel G rpre x.2)) (insert i (sel G' rpre x.2)) l d d'
                (w x.1)) := by
      show A₀ (fun κ =>
          (1 - θ) * Bexp θ rpre.length (fun c =>
              F.Mom p ρ (sel G rpre c) (sel G' rpre c) l d d' (w κ))
          + θ * Bexp θ rpre.length (fun c =>
              F.Mom p ρ (insert i (sel G rpre c)) (insert i (sel G' rpre c)) l d d' (w κ)))
        = _
      rw [hA₀.add, hA₀.smul, hA₀.smul]
      rfl
    rw [e] at hih
    have hU0 : 0 ≤ preLaw A₀ θ rpre.length (fun x =>
        F.Mom p ρ (sel G rpre x.2) (sel G' rpre x.2) l d d' (w x.1)) :=
      hM.nonneg fun x => F.Mom_nonneg _ _ _ _ _ _ _ _ (hw0 x.1)
    have hU1 : 0 ≤ preLaw A₀ θ rpre.length (fun x =>
        F.Mom p ρ (insert i (sel G rpre x.2)) (insert i (sel G' rpre x.2)) l d d'
          (w x.1)) :=
      hM.nonneg fun x => F.Mom_nonneg _ _ _ _ _ _ _ _ (hw0 x.1)
    rw [List.length_cons, Sbound_succ]
    have h2 := mul_le_mul_of_nonneg_right h0 hU0
    have h3 := mul_le_mul_of_nonneg_right h1 hU1
    have h4 := mul_le_mul_of_nonneg_left hih ha
    linarith

/-- **The sampled fractional moment bound.**  Let the displaced scalar inequality hold with
constant `C`, and let `a`, `θ` satisfy `(1-ρ)^p ≤ a(1-θ)` and `C ρ^p ≤ aθ`.  If Lemma
`observable` holds with error `ε` for the two experiments `splitExp` at every depth of the
label list `L`, then the weighted `p`-th moment of the exact stopped difference, averaged
over the coins of the stop, is at most `a^m + (2pρε + 2C/√N)(1 + a + ... + a^(m-1))`.  The
stop weights may depend on the coins. -/
theorem sampled_moment {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 ≤ a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) {K : Type} {A₀ : (K → ℝ) → ℝ} (hA₀ : IsMean A₀) (G G' : Finset ι)
    (L : List ι) (d d' : ℕ) (w : K → ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ κ s ω, 0 ≤ w κ s ω)
    (hw1 : ∀ κ ω, ∑ s ∈ range F.r, w κ s ω ≤ 1) {ε : ℝ}
    (hobs : ∀ rpre i l, rpre.reverse ++ i :: l = L →
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G d) ∧
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G' d')) :
    A₀ (fun κ => F.Mom p ρ G G' L d d' (w κ))
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) L.length :=
  F.sampled_moment_aux hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN hA₀ G G' L d d' w hw0
    hw1 hobs L [] rfl

/-- First-moment form of the sampled moment bound. -/
theorem sampled_moment_abs {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) {K : Type} {A₀ : (K → ℝ) → ℝ} (hA₀ : IsMean A₀) (G G' : Finset ι)
    (L : List ι) (d d' : ℕ) (w : K → ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ κ s ω, 0 ≤ w κ s ω)
    (hw1 : ∀ κ ω, ∑ s ∈ range F.r, w κ s ω ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hobs : ∀ rpre i l, rpre.reverse ++ i :: l = L →
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G d) ∧
      F.ObsBound ε (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l G' d')) :
    A₀ (fun κ => E (fun ω => ∑ s ∈ range F.r, w κ s ω * |F.Zd ρ G G' L d d' s ω|))
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) L.length ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hM : IsMean (fun f : K × (∀ i, T i) → ℝ => A₀ (fun κ => E (fun ω => f (κ, ω)))) :=
    hA₀.comp fun _ => isMean_E
  have hc : 0 ≤ 2 * p * ρ * ε + 2 * C / Real.sqrt N := add_nonneg (by positivity) (by positivity)
  exact hM.weighted_rpow_mean hp1 F.r (fun s x => w x.1 s x.2)
    (fun s x => F.Zd ρ G G' L d d' s x.2) (fun s x => hw0 x.1 s x.2)
    (fun x => hw1 x.1 x.2) (Sbound_pos ha hc L.length)
    (F.sampled_moment hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha.le h0 h1 hN hA₀ G G' L d d' w hw0
      hw1 hobs)

end Fallback

end Coin13.Sampling
