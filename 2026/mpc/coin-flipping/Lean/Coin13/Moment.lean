module
public import Coin13.Prob
public import Coin13.Scalar

@[expose] public section

/-!
# Fallback systems and the fractional moment bound

An abstract `System` records what the probabilistic argument uses about a protocol:
the tapes form a finite product space, the fallback outputs `D S t` are local to the
tapes of `S` and the public prefix through round `t`, and tests that the coalition
of everybody except `i` can compute have small correlation with `b - D S t`
(Lemma `observable` of the paper).  `Coin13.Protocol` constructs such a system from
a concrete broadcast protocol.

This file proves the fractional moment bound (Lemma `moment` of the paper).
-/

namespace Coin13

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-- Two tape assignments that the coalition of everybody except `i` cannot tell apart after
`s` rounds: they agree outside `i` and have the same public prefix through round `s`. -/
def Indist (same : ℕ → (∀ i, T i) → (∀ i, T i) → Prop) (i : ι) (s : ℕ)
    (ω ω' : ∀ i, T i) : Prop :=
  (∀ j, j ≠ i → ω j = ω' j) ∧ same s ω ω'

/-- A real quantity that the coalition of everybody except `i` can compute after `s`
rounds. -/
def Obs (same : ℕ → (∀ i, T i) → (∀ i, T i) → Prop) (i : ι) (s : ℕ)
    (f : (∀ i, T i) → ℝ) : Prop :=
  ∀ ω ω', Indist same i s ω ω' → f ω = f ω'

/-- The data and properties of the fallback outputs used by the probabilistic argument.
Index `s < r` stands for a stop in round `s + 1`; the offset `d ∈ {0,1}` selects the
cutoff `s + 1 - d`. -/
structure System (ι : Type*) [DecidableEq ι] [Fintype ι] (T : ι → Type*)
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
  /-- the error `ε` of the observable-deviation lemma -/
  eps : ℝ
  /-- the disagreement bound `δ` -/
  delta : ℝ
  bias : |E b - 1 / 2| ≤ eps
  obs : ∀ (i : ι) (S : Finset ι), i ∈ S → ∀ d : ℕ, d ≤ 1 → ∀ g : ℕ → (∀ i, T i) → ℝ,
    (∀ s, s < r → Obs same i (s + 1) (g s)) → (∀ ω, ∑ s ∈ range r, |g s ω| ≤ 1) →
    |E (fun ω => ∑ s ∈ range r, (b ω - D S (s + 1 - d) ω) * g s ω)| ≤ eps
  terminal : ∀ S : Finset ι, S.Nonempty → E (fun ω => |b ω - D S r ω|) ≤ delta

/-- The average `Z_t(G, B)` of the fallback outputs over a random superset of `G`: each
label of the list `B` is added independently with probability `ρ`. -/
noncomputable def Zavg (D : Finset ι → ℕ → (∀ i, T i) → ℝ) (ρ : ℝ) :
    Finset ι → List ι → ℕ → (∀ i, T i) → ℝ
  | G, [], t, ω => D G t ω
  | G, i :: l, t, ω => (1 - ρ) * Zavg D ρ G l t ω + ρ * Zavg D ρ (insert i G) l t ω

/-- The contraction factor `a = (1-ρ)^p + C ρ^p`. -/
noncomputable def contr (p ρ C : ℝ) : ℝ := (1 - ρ) ^ p + C * ρ ^ p

/-- The moment bound after `m` optional labels: `a^m + 2pρε (1 + a + ... + a^(m-1))`. -/
noncomputable def Wbound (p ρ C ε : ℝ) (m : ℕ) : ℝ :=
  contr p ρ C ^ m + 2 * p * ρ * ε * ∑ j ∈ range m, contr p ρ C ^ j

namespace System

variable (Sys : System ι T)

theorem eps_nonneg : 0 ≤ Sys.eps := (abs_nonneg _).trans Sys.bias

theorem Zavg_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (l : List ι) (G : Finset ι) (t : ℕ) (ω : ∀ i, T i),
      0 ≤ Zavg Sys.D ρ G l t ω ∧ Zavg Sys.D ρ G l t ω ≤ 1 := by
  intro l
  induction l with
  | nil => intro G t ω; exact ⟨Sys.D_nonneg G t ω, Sys.D_le_one G t ω⟩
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
      (∀ j ∈ G, ω j = ω' j) → (∀ j ∈ l, ω j = ω' j) → Sys.same t ω ω' →
      Zavg Sys.D ρ G l t ω = Zavg Sys.D ρ G l t ω' := by
  intro l
  induction l with
  | nil => intro G t ω ω' hG _ hs; exact Sys.D_local G t ω ω' hG hs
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

/-- A fallback average that does not involve party `i` is computable by the coalition of
everybody except `i` once its cutoff has passed. -/
theorem Zavg_obs {ρ : ℝ} {i : ι} {G : Finset ι} {l : List ι} (hG : i ∉ G) (hl : i ∉ l)
    {t s : ℕ} (hts : t ≤ s) {ω ω' : ∀ i, T i} (h : Indist Sys.same i s ω ω') :
    Zavg Sys.D ρ G l t ω = Zavg Sys.D ρ G l t ω' := by
  refine Sys.Zavg_local l G t ω ω' ?_ ?_ (Sys.same_mono hts h.2)
  · intro j hj
    exact h.1 j (fun hji => hG (hji ▸ hj))
  · intro j hj
    exact h.1 j (fun hji => hl (hji ▸ hj))

/-- Lemma `observable` passes from single fallback outputs to their averages, provided the
honest party `i` belongs to every set in the average. -/
theorem avg_obs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ι) (d : ℕ) (hd : d ≤ 1)
    (g : ℕ → (∀ i, T i) → ℝ) (hg : ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (g s))
    (hsum : ∀ ω, ∑ s ∈ range Sys.r, |g s ω| ≤ 1) :
    ∀ (l : List ι) (G : Finset ι), i ∈ G →
      |E (fun ω => ∑ s ∈ range Sys.r,
          (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - d) ω) * g s ω)| ≤ Sys.eps := by
  intro l
  induction l with
  | nil => intro G hG; exact Sys.obs i G hG d hd g hg hsum
  | cons j l ih =>
    intro G hG
    have h1 := ih G hG
    have h2 := ih (insert j G) (Finset.mem_insert_of_mem hG)
    have e : (fun ω => ∑ s ∈ range Sys.r,
          (Sys.b ω - Zavg Sys.D ρ G (j :: l) (s + 1 - d) ω) * g s ω)
        = fun ω => (1 - ρ) * (∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - d) ω) * g s ω)
            + ρ * (∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ (insert j G) l (s + 1 - d) ω) * g s ω) := by
      funext ω
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Zavg]
      ring
    rw [e, E_add, E_const_mul, E_const_mul]
    have hρ' : 0 ≤ 1 - ρ := by linarith
    calc |(1 - ρ) * E (fun ω => ∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - d) ω) * g s ω)
            + ρ * E (fun ω => ∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ (insert j G) l (s + 1 - d) ω) * g s ω)|
        ≤ |(1 - ρ) * E (fun ω => ∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ G l (s + 1 - d) ω) * g s ω)|
            + |ρ * E (fun ω => ∑ s ∈ range Sys.r,
              (Sys.b ω - Zavg Sys.D ρ (insert j G) l (s + 1 - d) ω) * g s ω)| :=
          abs_add_le _ _
      _ ≤ (1 - ρ) * Sys.eps + ρ * Sys.eps := by
          rw [abs_mul, abs_mul, abs_of_nonneg hρ', abs_of_nonneg hρ0]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hρ')
            (mul_le_mul_of_nonneg_left h2 hρ0)
      _ = Sys.eps := by ring

/-- The stopped difference of two fallback averages: stop index `s` (round `s + 1`),
offsets `d` and `d'`. -/
noncomputable def Zdiff (ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ) (s : ℕ)
    (ω : ∀ i, T i) : ℝ :=
  Zavg Sys.D ρ G l (s + 1 - d) ω - Zavg Sys.D ρ G' l (s + 1 - d') ω

theorem Zdiff_cons (ρ : ℝ) (G G' : Finset ι) (i : ι) (l : List ι) (d d' s : ℕ)
    (ω : ∀ i, T i) :
    Sys.Zdiff ρ G G' (i :: l) d d' s ω =
      (1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω
        + ρ * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω := by
  simp only [Zdiff, Zavg]
  ring

theorem abs_Zdiff_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι) (l : List ι)
    (d d' s : ℕ) (ω : ∀ i, T i) : |Sys.Zdiff ρ G G' l d d' s ω| ≤ 1 := by
  obtain ⟨h1, h2⟩ := Sys.Zavg_mem hρ0 hρ1 l G (s + 1 - d) ω
  obtain ⟨h3, h4⟩ := Sys.Zavg_mem hρ0 hρ1 l G' (s + 1 - d') ω
  unfold Zdiff
  rw [abs_le]
  constructor <;> linarith

/-- The weighted `p`-th moment of a stopped difference. The weights `w s` play the role of
the conditional law of a randomized stop. -/
noncomputable def Mom (p ρ : ℝ) (G G' : Finset ι) (l : List ι) (d d' : ℕ)
    (w : ℕ → (∀ i, T i) → ℝ) : ℝ :=
  E (fun ω => ∑ s ∈ range Sys.r, w s ω * |Sys.Zdiff ρ G G' l d d' s ω| ^ p)

variable [∀ i, Nonempty (T i)]

theorem Mom_le_one {p ρ : ℝ} (hp : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G G' : Finset ι)
    (l : List ι) (d d' : ℕ) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range Sys.r, w s ω ≤ 1) : Sys.Mom p ρ G G' l d d' w ≤ 1 := by
  refine E_le_of_le fun ω => ?_
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (hw1 ω)
  exact mul_le_of_le_one_right (hw0 s ω)
    (Real.rpow_le_one (abs_nonneg _) (Sys.abs_Zdiff_le_one hρ0 hρ1 G G' l d d' s ω) hp)

/-- **Fractional moment bound** (Lemma `moment` of the paper).  For optional labels `l`
disjoint from `G` and `G'`, and stopping weights that every coalition missing one label of
`l` can compute, the weighted `p`-th moment of the stopped difference of the two averages is
at most `a^m + 2pρε(1 + a + ... + a^(m-1))`. -/
theorem moment {p ρ C : ℝ} (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C)
    (hsc : ScalarIneq p C) :
    ∀ (l : List ι) (G G' : Finset ι), l.Nodup → (∀ j ∈ l, j ∉ G ∧ j ∉ G') →
    ∀ (d d' : ℕ), d ≤ 1 → d' ≤ 1 → ∀ w : ℕ → (∀ i, T i) → ℝ,
      (∀ s ω, 0 ≤ w s ω) → (∀ ω, ∑ s ∈ range Sys.r, w s ω ≤ 1) →
      (∀ i ∈ l, ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (w s)) →
      Sys.Mom p ρ G G' l d d' w ≤ Wbound p ρ C Sys.eps l.length := by
  have hp0 : 0 < p := lt_trans one_pos hp
  intro l
  induction l with
  | nil =>
    intro G G' _ _ d d' _ _ w hw0 hw1 _
    have hW : Wbound p ρ C Sys.eps ([] : List ι).length = 1 := by simp [Wbound]
    rw [hW]
    exact Sys.Mom_le_one hp0.le hρ0 hρ1 G G' [] d d' w hw0 hw1
  | cons i l ih =>
    intro G G' hnd hG d d' hd hd' w hw0 hw1 hwobs
    have hil : i ∉ l := (List.nodup_cons.mp hnd).1
    have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
    have hiG : i ∉ G := (hG i List.mem_cons_self).1
    have hiG' : i ∉ G' := (hG i List.mem_cons_self).2
    have hρ' : 0 ≤ 1 - ρ := by linarith
    -- the test used for the mixed term
    let g : ℕ → (∀ i, T i) → ℝ :=
      fun s ω => w s ω * phi p ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω)
    have hg_abs : ∀ s ω, |g s ω| ≤ w s ω := by
      intro s ω
      have h1 : |(1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hρ']
        calc (1 - ρ) * |Sys.Zdiff ρ G G' l d d' s ω| ≤ 1 * 1 :=
              mul_le_mul (by linarith) (Sys.abs_Zdiff_le_one hρ0 hρ1 G G' l d d' s ω)
                (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      show |w s ω * phi p ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω)| ≤ w s ω
      rw [abs_mul, abs_of_nonneg (hw0 s ω)]
      exact mul_le_of_le_one_right (hw0 s ω) (abs_phi_le_one hp.le h1)
    have hg_sum : ∀ ω, ∑ s ∈ range Sys.r, |g s ω| ≤ 1 := fun ω =>
      (Finset.sum_le_sum fun s _ => hg_abs s ω).trans (hw1 ω)
    have hg_obs : ∀ s, s < Sys.r → Obs Sys.same i (s + 1) (g s) := by
      intro s hs ω ω' h
      show w s ω * phi p ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω)
        = w s ω' * phi p ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω')
      have e1 : w s ω = w s ω' := hwobs i List.mem_cons_self s hs ω ω' h
      have e2 : Sys.Zdiff ρ G G' l d d' s ω = Sys.Zdiff ρ G G' l d d' s ω' := by
        unfold Zdiff
        rw [Sys.Zavg_obs hiG hil (Nat.sub_le _ _) h, Sys.Zavg_obs hiG' hil (Nat.sub_le _ _) h]
      rw [e1, e2]
    -- the mixed term is controlled by the observable-deviation lemma
    have hmixed : |E (fun ω => ∑ s ∈ range Sys.r,
        g s ω * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)| ≤ 2 * Sys.eps := by
      have hA := Sys.avg_obs hρ0 hρ1 i d hd g hg_obs hg_sum l (insert i G)
        (Finset.mem_insert_self i G)
      have hB := Sys.avg_obs hρ0 hρ1 i d' hd' g hg_obs hg_sum l (insert i G')
        (Finset.mem_insert_self i G')
      have e : (fun ω => ∑ s ∈ range Sys.r,
            g s ω * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
          = fun ω => (∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)
              - (∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G) l (s + 1 - d) ω) * g s ω) := by
        funext ω
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold Zdiff
        ring
      rw [e, E_sub]
      calc |E (fun ω => ∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)
              - E (fun ω => ∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G) l (s + 1 - d) ω) * g s ω)|
          ≤ |E (fun ω => ∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G') l (s + 1 - d') ω) * g s ω)|
              + |E (fun ω => ∑ s ∈ range Sys.r,
                (Sys.b ω - Zavg Sys.D ρ (insert i G) l (s + 1 - d) ω) * g s ω)| :=
            abs_sub _ _
        _ ≤ Sys.eps + Sys.eps := add_le_add hB hA
        _ = 2 * Sys.eps := by ring
    -- the two children
    have hl' : ∀ j ∈ l, j ∉ G ∧ j ∉ G' := fun j hj => hG j (List.mem_cons_of_mem _ hj)
    have hl'' : ∀ j ∈ l, j ∉ insert i G ∧ j ∉ insert i G' := by
      intro j hj
      have hji : j ≠ i := fun h => hil (h ▸ hj)
      exact ⟨fun h => (Finset.mem_insert.mp h).elim hji (hl' j hj).1,
        fun h => (Finset.mem_insert.mp h).elim hji (hl' j hj).2⟩
    have hwobs' : ∀ j ∈ l, ∀ s, s < Sys.r → Obs Sys.same j (s + 1) (w s) :=
      fun j hj => hwobs j (List.mem_cons_of_mem _ hj)
    have h0 := ih G G' hndl hl' d d' hd hd' w hw0 hw1 hwobs'
    have h1 := ih (insert i G) (insert i G') hndl hl'' d d' hd hd' w hw0 hw1 hwobs'
    -- pointwise scalar inequality
    have hpt : ∀ ω, ∑ s ∈ range Sys.r, w s ω * |Sys.Zdiff ρ G G' (i :: l) d d' s ω| ^ p ≤
        (1 - ρ) ^ p * (∑ s ∈ range Sys.r, w s ω * |Sys.Zdiff ρ G G' l d d' s ω| ^ p)
        + p * ρ * (∑ s ∈ range Sys.r,
            g s ω * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
        + C * ρ ^ p * (∑ s ∈ range Sys.r,
            w s ω * |Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p) := by
      intro ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have h := hsc ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω)
        (ρ * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
      have e1 : |(1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω| ^ p
          = (1 - ρ) ^ p * |Sys.Zdiff ρ G G' l d d' s ω| ^ p := by
        rw [abs_mul, abs_of_nonneg hρ', Real.mul_rpow hρ' (abs_nonneg _)]
      have e2 : |ρ * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p
          = ρ ^ p * |Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p := by
        rw [abs_mul, abs_of_nonneg hρ0, Real.mul_rpow hρ0 (abs_nonneg _)]
      rw [e1, e2] at h
      rw [Sys.Zdiff_cons]
      have := mul_le_mul_of_nonneg_left h (hw0 s ω)
      show w s ω * |(1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω
            + ρ * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p
          ≤ (1 - ρ) ^ p * (w s ω * |Sys.Zdiff ρ G G' l d d' s ω| ^ p)
            + p * ρ * (w s ω * phi p ((1 - ρ) * Sys.Zdiff ρ G G' l d d' s ω)
              * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
            + C * ρ ^ p * (w s ω * |Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω| ^ p)
      linarith
    have hE : Sys.Mom p ρ G G' (i :: l) d d' w ≤
        (1 - ρ) ^ p * Sys.Mom p ρ G G' l d d' w
        + p * ρ * E (fun ω => ∑ s ∈ range Sys.r,
            g s ω * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω)
        + C * ρ ^ p * Sys.Mom p ρ (insert i G) (insert i G') l d d' w := by
      unfold Mom
      refine (E_mono hpt).trans_eq ?_
      rw [E_add, E_add, E_const_mul, E_const_mul, E_const_mul]
    have hpρ : 0 ≤ p * ρ := mul_nonneg hp0.le hρ0
    have ha1 : 0 ≤ (1 - ρ) ^ p := Real.rpow_nonneg hρ' p
    have ha2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    have hmix' : p * ρ * E (fun ω => ∑ s ∈ range Sys.r,
        g s ω * Sys.Zdiff ρ (insert i G) (insert i G') l d d' s ω) ≤ p * ρ * (2 * Sys.eps) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmixed) hpρ
    have hW : Wbound p ρ C Sys.eps (i :: l).length
        = contr p ρ C * Wbound p ρ C Sys.eps l.length + 2 * p * ρ * Sys.eps := by
      simp only [Wbound, List.length_cons, geom_sum_succ, pow_succ]
      ring
    rw [hW]
    have := mul_le_mul_of_nonneg_left h0 ha1
    have := mul_le_mul_of_nonneg_left h1 ha2
    unfold contr
    nlinarith

end System

end Coin13
