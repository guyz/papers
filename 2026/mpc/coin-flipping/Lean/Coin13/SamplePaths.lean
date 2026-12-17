module
public import Coin13.Paths
public import Coin13.SampleMoment

@[expose] public section

/-!
# The sampled capped product inequality

The analogue of `System.capped_product` when the adversary samples the fallback averages.

Each block `{u} ∪ B` gets `N` independent random supersets of `{u}`, drawn once and kept
for the whole execution.  The empirical path `Fallback.epath` is the mean of the `N`
sampled fallback outputs.  The stopping rule and the two tests read the empirical paths
only.  The exact paths `Fallback.xpath` appear in the analysis.

* `Fallback.Family` lists every experiment that the argument uses.
* `Fallback.sampled_capped_product` proves
  `1/4 ≤ 5ε + δ + 2H(ε + W^(1/p) + 1/√N) + 2r(W^(1/p) + 1/√N)/H`
  from Lemma `observable` for the experiments of the family alone.
-/

namespace Coin13

open Finset

/-! ### Laws and empirical means -/

theorem IsMean.lin5 {α : Type*} {A : (α → ℝ) → ℝ} (h : IsMean A) (c₁ c₂ c₄ c₅ : ℝ)
    (f₁ f₂ f₃ f₄ f₅ : α → ℝ) :
    A (fun x => c₁ * f₁ x + c₂ * f₂ x + f₃ x + c₄ * f₄ x + c₅ * f₅ x)
      = c₁ * A f₁ + c₂ * A f₂ + A f₃ + c₄ * A f₄ + c₅ * A f₅ := by
  rw [h.add, h.add, h.add, h.add, h.smul, h.smul, h.smul, h.smul]

/-- If `f` and `g` differ by at most `M + R` pointwise, their iterated expectations differ
by at most the expectations of `M` and `R`. -/
theorem IsMean.abs_le_of_approx {α β : Type*} {A : (α → ℝ) → ℝ} {B : (β → ℝ) → ℝ}
    (hA : IsMean A) (hB : IsMean B) (f g : α → β → ℝ) (M : α → ℝ) (R : α → β → ℝ)
    (hD : ∀ x y, |f x y - g x y| ≤ M x + R x y) :
    |A (fun x => B (fun y => f x y))|
      ≤ |A (fun x => B (fun y => g x y))| + A M + A (fun x => B (fun y => R x y)) := by
  have h1 : A (fun x => B (fun y => f x y)) - A (fun x => B (fun y => g x y))
      = A (fun x => B (fun y => f x y - g x y)) := by
    rw [← hA.sub]
    congr 1
    funext x
    exact (hB.sub _ _).symm
  have h2 : |A (fun x => B (fun y => f x y - g x y))|
      ≤ A (fun x => M x + B (fun y => R x y)) := by
    refine (hA.abs_le _).trans (hA.mono _ _ fun x => ?_)
    refine (hB.abs_le _).trans ?_
    refine (hB.mono _ _ (hD x)).trans_eq ?_
    rw [hB.add, hB.const]
  rw [hA.add] at h2
  have h3 := abs_sub_abs_le_abs_sub (A (fun x => B (fun y => f x y)))
    (A (fun x => B (fun y => g x y)))
  rw [h1] at h3
  linarith

theorem abs_sub_emp_le {α : Type*} {N : ℕ} (hN : 0 < N) (b : ℝ) (h : α → ℝ)
    (ξ : Fin N → α) : |b - emp h ξ| ≤ emp (fun x => |b - h x|) ξ := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e : b - emp h ξ = (∑ j, (b - h (ξ j))) / N := by
    unfold emp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ b hNr.ne']
  rw [e, abs_div, abs_of_pos hNr]
  show _ ≤ (∑ j, |b - h (ξ j)|) / (N : ℝ)
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNr.le

end Coin13

namespace Coin13.Sampling
open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

/-- The weight of the deterministic stop in round `s + 1`. -/
noncomputable def detW (s : ℕ) : Unit → ℕ → (∀ i, T i) → ℝ :=
  fun _ j _ => if j = s then 1 else 0

/-- The experiment for the mean of the block `{u} ∪ B` at time zero.  The coalition without
`u` samples a superset of `{u}`, silences everybody else from the first round, and uses the
constant test. -/
noncomputable def zeroMeanExp (ρ : ℝ) (u : ι) (B : List ι) : Experiment ι T where
  K := List Bool
  A := Bexp ρ B.length
  i := u
  S := fun c => sel {u} B c
  d := 1
  g := fun _ s _ => if s = 0 then 1 else 0

namespace Fallback

variable (F : Fallback ι T)

/-! ### Exact and empirical paths -/

/-- The exact path `t ↦ Z_t({u}, B)` of a block. -/
noncomputable def xpath (ρ : ℝ) (u : ι) (B : List ι) (ω : ∀ i, T i) : ℕ → ℝ :=
  fun t => Zavg F.D ρ {u} B t ω

/-- The empirical path of a block: the mean of the fallback outputs of the `N` sampled
supersets `ξ` of `{u}`. -/
noncomputable def epath {N : ℕ} (u : ι) (B : List ι) (ξ : Fin N → List Bool)
    (ω : ∀ i, T i) : ℕ → ℝ :=
  fun t => emp (fun c => F.D (sel {u} B c) t ω) ξ

theorem epath_mem {N : ℕ} (u : ι) (B : List ι) (ξ : Fin N → List Bool) (ω : ∀ i, T i)
    (t : ℕ) : 0 ≤ F.epath u B ξ ω t ∧ F.epath u B ξ ω t ≤ 1 :=
  ⟨emp_nonneg (fun _ => F.D_nonneg _ _ _) ξ, emp_le_one (fun _ => F.D_le_one _ _ _) ξ⟩

theorem xpath_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (u : ι) (B : List ι) (ω : ∀ i, T i)
    (t : ℕ) : 0 ≤ F.xpath ρ u B ω t ∧ F.xpath ρ u B ω t ≤ 1 :=
  F.Zavg_mem hρ0 hρ1 {u} B t ω

theorem xpath_eq_Bexp (ρ : ℝ) (u : ι) (B : List ι) (ω : ∀ i, T i) (t : ℕ) :
    F.xpath ρ u B ω t = Bexp ρ B.length (fun c => F.D (sel {u} B c) t ω) :=
  Zavg_eq_Bexp F.D ρ t ω B {u}

/-- The empirical path is unbiased at every fixed time. -/
theorem Iexp_epath {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (hN : 0 < N) (u : ι)
    (B : List ι) (ω : ∀ i, T i) (t : ℕ) :
    Iexp (Bexp ρ B.length) N (fun ξ => F.epath u B ξ ω t) = F.xpath ρ u B ω t := by
  rw [F.xpath_eq_Bexp]
  exact Iexp_emp (isMean_Bexp hρ0 hρ1 B.length) _ hN

/-- At every fixed time the empirical path is within `1/√N` of the exact path in expected
absolute value. -/
theorem Iexp_abs_epath_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (hN : 0 < N)
    (u : ι) (B : List ι) (ω : ∀ i, T i) (t : ℕ) :
    Iexp (Bexp ρ B.length) N (fun ξ => |F.epath u B ξ ω t - F.xpath ρ u B ω t|)
      ≤ 1 / Real.sqrt N := by
  rw [F.xpath_eq_Bexp]
  refine Iexp_abs_emp_sub_le (isMean_Bexp hρ0 hρ1 B.length)
    (h := fun c => F.D (sel {u} B c) t ω) ?_ hN
  intro c
  rw [abs_le]
  constructor <;> linarith [F.D_nonneg (sel {u} B c) t ω, F.D_le_one (sel {u} B c) t ω]

/-- The coalition of everybody except `i` can compute the empirical path of a block that
does not contain `i`, once the cutoff has passed. -/
theorem epath_obs {N : ℕ} {i u : ι} {B : List ι} (hiu : i ≠ u) (hiB : i ∉ B)
    (ξ : Fin N → List Bool) {s : ℕ} {ω ω' : ∀ i, T i} (h : Indist F.same i s ω ω') :
    ∀ j, j ≤ s → F.epath u B ξ ω j = F.epath u B ξ ω' j := by
  intro j hj
  show emp (fun c => F.D (sel {u} B c) j ω) ξ = emp (fun c => F.D (sel {u} B c) j ω') ξ
  have e : (fun c => F.D (sel {u} B c) j ω) = fun c => F.D (sel {u} B c) j ω' :=
    funext fun c => F.D_sel_obs (by simpa using hiu) hiB c hj h
  rw [e]

/-- An increment of the empirical path is the empirical mean of the sampled increments. -/
theorem epath_incr {N : ℕ} (u : ι) (B : List ι) (ξ : Fin N → List Bool) (ω : ∀ i, T i)
    (s : ℕ) :
    F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s = emp (F.smp {u} {u} B 0 1 s ω) ξ := by
  show emp (fun c => F.D (sel {u} B c) (s + 1) ω) ξ - emp (fun c => F.D (sel {u} B c) s ω) ξ
    = _
  rw [← emp_sub]
  rfl

theorem Zavg_local (ρ : ℝ) (G : Finset ι) (l : List ι) (t : ℕ) (ω ω' : ∀ i, T i)
    (hG : ∀ j ∈ G, ω j = ω' j) (hl : ∀ j ∈ l, ω j = ω' j) (hs : F.same t ω ω') :
    Zavg F.D ρ G l t ω = Zavg F.D ρ G l t ω' := by
  rw [Zavg_eq_Bexp, Zavg_eq_Bexp]
  congr 1
  funext c
  refine F.D_local _ t ω ω' ?_ hs
  intro j hj
  rcases mem_sel l c hj with h1 | h1
  · exact hG j h1
  · exact hl j h1

/-! ### Correlations with sampled sets -/

/-- A test that is supported on the first stop index, at offset one, reads cutoff zero. -/
theorem corr_zero (hr : 1 ≤ F.r) (S : Finset ι) (f : (∀ i, T i) → ℝ) :
    F.corr S 1 (fun s ω => if s = 0 then f ω else 0)
      = E (fun ω => (F.b ω - F.D S 0 ω) * f ω) := by
  have h0 : 0 ∈ range F.r := Finset.mem_range.mpr (by omega)
  unfold corr
  refine E_congr fun ω => ?_
  rw [Finset.sum_eq_single 0]
  · show (F.b ω - F.D S (0 + 1 - 1) ω) * (if (0 : ℕ) = 0 then f ω else 0) = _
    rw [ite_eq_left rfl]
  · intro s _ hs
    show (F.b ω - F.D S (s + 1 - 1) ω) * (if s = 0 then f ω else 0) = 0
    rw [ite_eq_right hs, mul_zero]
  · intro h
    exact absurd h0 h

/-- Averaging the correlation over a fresh sampled superset gives the correlation with the
exact average. -/
theorem Bexp_corr {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G : Finset ι) (l : List ι) (d : ℕ)
    (g : ℕ → (∀ i, T i) → ℝ) :
    Bexp ρ l.length (fun c => F.corr (sel G l c) d g)
      = E (fun ω => ∑ s ∈ range F.r, (F.b ω - Zavg F.D ρ G l (s + 1 - d) ω) * g s ω) := by
  have hB := isMean_Bexp hρ0 hρ1 l.length
  unfold corr
  rw [hB.E_comm]
  refine E_congr fun ω => ?_
  rw [hB.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hB.mul_const, hB.sub, hB.const, Zavg_eq_Bexp]

/-- The experiment for the correlation of the block `{u} ∪ B` with the designated output at
time zero.  The honest party `z` survives alone and the test is one sampled fallback output
of the block. -/
noncomputable def zeroCorrExp (ρ : ℝ) (z u : ι) (B : List ι) : Experiment ι T where
  K := List Bool
  A := Bexp ρ B.length
  i := z
  S := fun _ => {z}
  d := 1
  g := fun c s ω => if s = 0 then F.D (sel {u} B c) 0 ω - 1 / 2 else 0

theorem zero_mean {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (u : ι) (B : List ι)
    {ε : ℝ} (h : F.ObsBound ε (zeroMeanExp ρ u B)) :
    |E (fun ω => F.b ω - F.xpath ρ u B ω 0)| ≤ ε := by
  have hB := isMean_Bexp hρ0 hρ1 B.length
  have h' : |Bexp ρ B.length (fun c =>
      F.corr (sel {u} B c) 1 (fun s _ => if s = 0 then 1 else 0))| ≤ ε := h
  have e : (fun c : List Bool => F.corr (sel {u} B c) 1 (fun s _ => if s = 0 then 1 else 0))
      = fun c => E (fun ω => (F.b ω - F.D (sel {u} B c) 0 ω) * 1) :=
    funext fun c => F.corr_zero hr _ (fun _ => 1)
  rw [e, hB.E_comm] at h'
  have e2 : (fun ω => Bexp ρ B.length (fun c => (F.b ω - F.D (sel {u} B c) 0 ω) * 1))
      = fun ω => F.b ω - F.xpath ρ u B ω 0 := by
    funext ω
    rw [hB.mul_const, hB.sub, hB.const, mul_one, F.xpath_eq_Bexp]
  rwa [e2] at h'

theorem zero_corr {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (z u : ι)
    (B : List ι) {ε : ℝ} (h : F.ObsBound ε (F.zeroCorrExp ρ z u B)) :
    |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.xpath ρ u B ω 0 - 1 / 2))| ≤ ε := by
  have hB := isMean_Bexp hρ0 hρ1 B.length
  have h' : |Bexp ρ B.length (fun c => F.corr {z} 1
      (fun s ω => if s = 0 then F.D (sel {u} B c) 0 ω - 1 / 2 else 0))| ≤ ε := h
  have e : (fun c : List Bool => F.corr {z} 1
        (fun s ω => if s = 0 then F.D (sel {u} B c) 0 ω - 1 / 2 else 0))
      = fun c => E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.D (sel {u} B c) 0 ω - 1 / 2)) :=
    funext fun c => F.corr_zero hr _ _
  rw [e, hB.E_comm] at h'
  have e2 : (fun ω => Bexp ρ B.length (fun c =>
        (F.b ω - F.D {z} 0 ω) * (F.D (sel {u} B c) 0 ω - 1 / 2)))
      = fun ω => (F.b ω - F.D {z} 0 ω) * (F.xpath ρ u B ω 0 - 1 / 2) := by
    funext ω
    rw [hB.smul, hB.sub, hB.const, F.xpath_eq_Bexp]
  rwa [e2] at h'

/-- Sampled terminal agreement passes to the empirical path. -/
theorem terminal_sampled {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (hN : 0 < N) (u : ι)
    (B : List ι) {δ : ℝ}
    (hterm : Bexp ρ B.length (fun c => E (fun ω => |F.b ω - F.D (sel {u} B c) F.r ω|)) ≤ δ) :
    Iexp (Bexp ρ B.length) N (fun ξ => E (fun ω => |F.b ω - F.epath u B ξ ω F.r|)) ≤ δ := by
  have hB := isMean_Bexp hρ0 hρ1 B.length
  have hI := isMean_Iexp hB N
  have h1 : Iexp (Bexp ρ B.length) N (fun ξ => E (fun ω => |F.b ω - F.epath u B ξ ω F.r|))
      ≤ Iexp (Bexp ρ B.length) N (fun ξ =>
          E (fun ω => emp (fun c => |F.b ω - F.D (sel {u} B c) F.r ω|) ξ)) :=
    hI.mono _ _ fun ξ => E_mono fun ω => abs_sub_emp_le hN (F.b ω) _ ξ
  have e : Iexp (Bexp ρ B.length) N (fun ξ =>
        E (fun ω => emp (fun c => |F.b ω - F.D (sel {u} B c) F.r ω|) ξ))
      = Bexp ρ B.length (fun c => E (fun ω => |F.b ω - F.D (sel {u} B c) F.r ω|)) := by
    rw [hI.E_comm, hB.E_comm]
    refine E_congr fun ω => ?_
    exact Iexp_emp hB _ hN
  linarith

/-! ### Stop weights, tests and experiments -/

/-- The stop weights read off the empirical path of the block `{u} ∪ B`. -/
noncomputable def capWeight (H : ℝ) {N : ℕ} (u : ι) (B : List ι) :
    (Fin N → List Bool) → ℕ → (∀ i, T i) → ℝ :=
  fun ξ s ω => capw H (F.epath u B ξ ω) s / H

theorem capWeight_nonneg {H : ℝ} (hH : 0 < H) {N : ℕ} (u : ι) (B : List ι)
    (ξ : Fin N → List Bool) (s : ℕ) (ω : ∀ i, T i) : 0 ≤ F.capWeight H u B ξ s ω :=
  div_nonneg (capw_nonneg _ _ _) hH.le

theorem sum_capWeight_le {H : ℝ} (hH : 0 < H) {N : ℕ} (u : ι) (B : List ι)
    (ξ : Fin N → List Bool) (ω : ∀ i, T i) :
    ∑ s ∈ range F.r, F.capWeight H u B ξ s ω ≤ 1 := by
  show ∑ s ∈ range F.r, capw H (F.epath u B ξ ω) s / H ≤ 1
  rw [← Finset.sum_div, div_le_one hH]
  exact sum_capw_le hH.le _ _

/-- The test of a cross term: the capped increment of the empirical path of the block
`{u} ∪ BU`, where the cap reads the empirical paths of both blocks. -/
noncomputable def crossTest (H : ℝ) {N : ℕ} (u v : ι) (BU BV : List ι)
    (ξU ξV : Fin N → List Bool) : ℕ → (∀ i, T i) → ℝ :=
  fun s ω => cap H (F.epath u BU ξU ω) (F.epath v BV ξV ω) (s + 1)
    * (F.epath u BU ξU ω (s + 1) - F.epath u BU ξU ω s) / H

theorem abs_crossTest_le {H : ℝ} (hH : 0 < H) {N : ℕ} (u v : ι) (BU BV : List ι)
    (ξU ξV : Fin N → List Bool) (s : ℕ) (ω : ∀ i, T i) :
    |F.crossTest H u v BU BV ξU ξV s ω| ≤ F.capWeight H u BU ξU s ω := by
  show |cap H (F.epath u BU ξU ω) (F.epath v BV ξV ω) (s + 1)
      * (F.epath u BU ξU ω (s + 1) - F.epath u BU ξU ω s) / H|
    ≤ capw H (F.epath u BU ξU ω) s / H
  rw [abs_div, abs_of_pos hH]
  exact div_le_div_of_nonneg_right (abs_cap_mul_le _ _ _ _) hH.le

/-- The experiment of a cross term.  The coins are the two lists of sampled supersets and a
fresh superset `c` of `{z, v}`.  The honest party is `z`. -/
noncomputable def crossExp (ρ H : ℝ) (N : ℕ) (z u v : ι) (BU BV : List ι) (d : ℕ) :
    Experiment ι T where
  K := (Fin N → List Bool) × (Fin N → List Bool) × List Bool
  A := fun f => Iexp (Bexp ρ BU.length) N (fun ξU => Iexp (Bexp ρ BV.length) N (fun ξV =>
    Bexp ρ BV.length (fun c => f (ξU, ξV, c))))
  i := z
  S := fun κ => sel (insert z {v}) BV κ.2.2
  d := d
  g := fun κ => F.crossTest H u v BU BV κ.1 κ.2.1

/-- The experiment of the increment bound of the block `{u} ∪ B` in round `s + 1`, at one
depth of the recursion.  The stop is deterministic. -/
noncomputable def incrExp (p ρ θ : ℝ) (N : ℕ) (u : ι) (s : ℕ) (rpre : List ι) (i : ι)
    (l : List ι) (ds : ℕ) : Experiment ι T :=
  F.splitExp p ρ θ N (fun f : Unit → ℝ => f ()) {u} {u} 0 1 (detW s) rpre i l {u} ds

/-- The experiment of the moment bound inside a cross term, at one depth of the recursion.
The stop weights come from the empirical path of the block `{u} ∪ BU`.  The recursion runs
over the labels of the other block and compares `{z, v}` with `{v}`. -/
noncomputable def crossMomExp (p ρ θ H : ℝ) (N : ℕ) (z u v : ι) (BU : List ι) (d : ℕ)
    (rpre : List ι) (i : ι) (l : List ι) (Gs : Finset ι) : Experiment ι T :=
  F.splitExp p ρ θ N (Iexp (Bexp ρ BU.length) N) (insert z {v}) {v} d d
    (F.capWeight H u BU) rpre i l Gs d

/-- **The experiments of the sampled lower bound** for the blocks `{x} ∪ BX`, `{y} ∪ BY`
and the further party `z`.  With `m` labels per block and `r` rounds there are
`4rm + 4m + 6` of them. -/
inductive Family (p ρ θ H : ℝ) (N : ℕ) (x y z : ι) (BX BY : List ι) :
    Experiment ι T → Prop
  | meanX : Family p ρ θ H N x y z BX BY (zeroMeanExp ρ x BX)
  | meanY : Family p ρ θ H N x y z BX BY (zeroMeanExp ρ y BY)
  | corrX : Family p ρ θ H N x y z BX BY (F.zeroCorrExp ρ z x BX)
  | corrY : Family p ρ θ H N x y z BX BY (F.zeroCorrExp ρ z y BY)
  | incrX (s : ℕ) (hs : s < F.r) (rpre : List ι) (i : ι) (l : List ι)
      (h : rpre.reverse ++ i :: l = BX) (ds : ℕ) (hds : ds ≤ 1) :
      Family p ρ θ H N x y z BX BY (F.incrExp p ρ θ N x s rpre i l ds)
  | incrY (s : ℕ) (hs : s < F.r) (rpre : List ι) (i : ι) (l : List ι)
      (h : rpre.reverse ++ i :: l = BY) (ds : ℕ) (hds : ds ≤ 1) :
      Family p ρ θ H N x y z BX BY (F.incrExp p ρ θ N y s rpre i l ds)
  | momYin (rpre : List ι) (i : ι) (l : List ι) (h : rpre.reverse ++ i :: l = BY) :
      Family p ρ θ H N x y z BX BY
        (F.crossMomExp p ρ θ H N z x y BX 1 rpre i l (insert z {y}))
  | momYout (rpre : List ι) (i : ι) (l : List ι) (h : rpre.reverse ++ i :: l = BY) :
      Family p ρ θ H N x y z BX BY (F.crossMomExp p ρ θ H N z x y BX 1 rpre i l {y})
  | momXin (rpre : List ι) (i : ι) (l : List ι) (h : rpre.reverse ++ i :: l = BX) :
      Family p ρ θ H N x y z BX BY
        (F.crossMomExp p ρ θ H N z y x BY 0 rpre i l (insert z {x}))
  | momXout (rpre : List ι) (i : ι) (l : List ι) (h : rpre.reverse ++ i :: l = BX) :
      Family p ρ θ H N x y z BX BY (F.crossMomExp p ρ θ H N z y x BY 0 rpre i l {x})
  | crossX : Family p ρ θ H N x y z BX BY (F.crossExp ρ H N z x y BX BY 1)
  | crossY : Family p ρ θ H N x y z BX BY (F.crossExp ρ H N z y x BY BX 0)

variable [∀ i, Nonempty (T i)]

/-! ### Time zero -/

/-- The mean of a block at time zero is close to `1/2`, and the block is nearly
uncorrelated with the designated output.  Uses two sampled experiments. -/
theorem block_zero_sampled {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (u z : ι)
    (B : List ι) (huz : u ≠ z) (hzB : z ∉ B) {ε : ℝ} (hbias : |E F.b - 1 / 2| ≤ ε)
    (hm : F.ObsBound ε (zeroMeanExp ρ u B)) (hc : F.ObsBound ε (F.zeroCorrExp ρ z u B)) :
    |E (fun ω => F.xpath ρ u B ω 0 - 1 / 2)| ≤ 2 * ε ∧
    |E (fun ω => (F.b ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))| ≤ 2 * ε := by
  have hmem : ∀ ω, |F.xpath ρ u B ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := F.xpath_mem hρ0 hρ1 u B ω 0
    rw [abs_le]
    constructor <;> linarith
  have hb := F.zero_mean hρ0 hρ1 hr u B hm
  have hmean : |E (fun ω => F.xpath ρ u B ω 0 - 1 / 2)| ≤ 2 * ε := by
    have e : (fun ω => F.xpath ρ u B ω 0 - 1 / 2)
        = fun ω => (F.b ω - 1 / 2) - (F.b ω - F.xpath ρ u B ω 0) := by
      funext ω
      ring
    rw [e, E_sub, E_sub, E_const]
    calc |E F.b - 1 / 2 - E (fun ω => F.b ω - F.xpath ρ u B ω 0)|
        ≤ |E F.b - 1 / 2| + |E (fun ω => F.b ω - F.xpath ρ u B ω 0)| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hbias hb
      _ = 2 * ε := by ring
  refine ⟨hmean, ?_⟩
  have h1 := F.zero_corr hρ0 hρ1 hr z u B hc
  have hDz : ∀ ω, |F.D {z} 0 ω - 1 / 2| ≤ 1 / 2 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [F.D_nonneg {z} 0 ω, F.D_le_one {z} 0 ω]
  have hind : E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))
      = E (fun ω => F.D {z} 0 ω - 1 / 2) * E (fun ω => F.xpath ρ u B ω 0 - 1 / 2) := by
    refine E_mul_of_indep {z} _ _ ?_ ?_
    · intro ω ω' h
      rw [F.D_local {z} 0 ω ω' h (F.same_zero ω ω')]
    · intro ω ω' h
      have : F.xpath ρ u B ω 0 = F.xpath ρ u B ω' 0 := by
        refine F.Zavg_local ρ {u} B 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simpa [hj] using huz)
        · intro j hj
          exact h j (by simpa using fun h' : j = z => hzB (h' ▸ hj))
      rw [this]
  have h2 : |E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))| ≤ ε := by
    rw [hind, abs_mul]
    calc |E (fun ω => F.D {z} 0 ω - 1 / 2)| * |E (fun ω => F.xpath ρ u B ω 0 - 1 / 2)|
        ≤ 1 / 2 * (2 * ε) :=
          mul_le_mul (abs_E_le_of_abs_le hDz) hmean (abs_nonneg _) (by norm_num)
      _ = ε := by ring
  have e : (fun ω => (F.b ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))
      = fun ω => (F.b ω - F.D {z} 0 ω) * (F.xpath ρ u B ω 0 - 1 / 2)
          + (F.D {z} 0 ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2) := by
    funext ω
    ring
  rw [e, E_add]
  calc |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.xpath ρ u B ω 0 - 1 / 2))
          + E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))|
      ≤ |E (fun ω => (F.b ω - F.D {z} 0 ω) * (F.xpath ρ u B ω 0 - 1 / 2))|
          + |E (fun ω => (F.D {z} 0 ω - 1 / 2) * (F.xpath ρ u B ω 0 - 1 / 2))| :=
        abs_add_le _ _
    _ ≤ ε + ε := add_le_add h1 h2
    _ = 2 * ε := by ring

/-- The expected product of the two exact errors at time zero is close to `1/4`.  Uses four
sampled experiments and the independence of the two blocks. -/
theorem E_P0_sampled {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ F.r) (x y z : ι)
    (BX BY : List ι) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hzX : z ∉ BX)
    (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY) {ε : ℝ}
    (hbias : |E F.b - 1 / 2| ≤ ε)
    (hmX : F.ObsBound ε (zeroMeanExp ρ x BX)) (hmY : F.ObsBound ε (zeroMeanExp ρ y BY))
    (hcX : F.ObsBound ε (F.zeroCorrExp ρ z x BX))
    (hcY : F.ObsBound ε (F.zeroCorrExp ρ z y BY)) :
    1 / 4 - 5 * ε ≤
      E (fun ω => (F.b ω - F.xpath ρ x BX ω 0) * (F.b ω - F.xpath ρ y BY ω 0)) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  obtain ⟨hmX', hbX⟩ := F.block_zero_sampled hρ0 hρ1 hr x z BX hxz hzX hbias hmX hcX
  obtain ⟨-, hbY⟩ := F.block_zero_sampled hρ0 hρ1 hr y z BY hyz hzY hbias hmY hcY
  have hmemY : ∀ ω, |F.xpath ρ y BY ω 0 - 1 / 2| ≤ 1 / 2 := by
    intro ω
    obtain ⟨h1, h2⟩ := F.xpath_mem hρ0 hρ1 y BY ω 0
    rw [abs_le]
    constructor <;> linarith
  have hind : E (fun ω => (F.xpath ρ x BX ω 0 - 1 / 2) * (F.xpath ρ y BY ω 0 - 1 / 2))
      = E (fun ω => F.xpath ρ x BX ω 0 - 1 / 2)
        * E (fun ω => F.xpath ρ y BY ω 0 - 1 / 2) := by
    refine E_mul_of_indep (insert x BX.toFinset) _ _ ?_ ?_
    · intro ω ω' h
      have : F.xpath ρ x BX ω 0 = F.xpath ρ x BX ω' 0 := by
        refine F.Zavg_local ρ {x} BX 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          exact h j (by simp [hj])
        · intro j hj
          exact h j (by simp [hj])
      rw [this]
    · intro ω ω' h
      have : F.xpath ρ y BY ω 0 = F.xpath ρ y BY ω' 0 := by
        refine F.Zavg_local ρ {y} BY 0 ω ω' ?_ ?_ (F.same_zero ω ω')
        · intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact h j (by simp [Ne.symm hxy, hyX])
        · intro j hj
          have hjx : j ≠ x := fun h' => hxY (h' ▸ hj)
          have hjX : j ∉ BX := fun h' => hXY j h' hj
          exact h j (by simp [hjx, hjX])
      rw [this]
  have hXY' : |E (fun ω => (F.xpath ρ x BX ω 0 - 1 / 2) * (F.xpath ρ y BY ω 0 - 1 / 2))|
      ≤ ε := by
    rw [hind, abs_mul]
    calc |E (fun ω => F.xpath ρ x BX ω 0 - 1 / 2)|
          * |E (fun ω => F.xpath ρ y BY ω 0 - 1 / 2)|
        ≤ 2 * ε * (1 / 2) :=
          mul_le_mul hmX' (abs_E_le_of_abs_le hmemY) (abs_nonneg _) (by linarith)
      _ = ε := by ring
  have e : (fun ω => (F.b ω - F.xpath ρ x BX ω 0) * (F.b ω - F.xpath ρ y BY ω 0))
      = fun ω => 1 / 4 - (F.b ω - 1 / 2) * (F.xpath ρ y BY ω 0 - 1 / 2)
          - (F.b ω - 1 / 2) * (F.xpath ρ x BX ω 0 - 1 / 2)
          + (F.xpath ρ x BX ω 0 - 1 / 2) * (F.xpath ρ y BY ω 0 - 1 / 2) := by
    funext ω
    rcases F.b_bit ω with h | h <;> rw [h] <;> ring
  rw [e, E_add, E_sub, E_sub, E_const]
  have h1 := abs_le.mp hbX
  have h2 := abs_le.mp hbY
  have h3 := abs_le.mp hXY'
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Increments -/

/-- Expected absolute increment of an exact path at a deterministic round, from the sampled
moment bound with the deterministic stop. -/
theorem incr_sampled {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) (u : ι) (B : List ι) (s : ℕ) (hs : s < F.r) {ε : ℝ} (hε : 0 ≤ ε)
    (hobs : ∀ rpre i l, rpre.reverse ++ i :: l = B → ∀ ds, ds ≤ 1 →
      F.ObsBound ε (F.incrExp p ρ θ N u s rpre i l ds)) :
    E (fun ω => |F.xpath ρ u B ω (s + 1) - F.xpath ρ u B ω s|)
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p) := by
  have hw0 : ∀ (κ : Unit) (j : ℕ) (ω : ∀ i, T i), 0 ≤ detW s κ j ω := by
    intro κ j ω
    show (0 : ℝ) ≤ if j = s then 1 else 0
    split_ifs <;> norm_num
  have hsr : s ∈ range F.r := Finset.mem_range.mpr hs
  have hw1 : ∀ (κ : Unit) (ω : ∀ i, T i), ∑ j ∈ range F.r, detW s κ j ω ≤ 1 := by
    intro κ ω
    rw [Finset.sum_eq_single s]
    · show (if s = s then (1 : ℝ) else 0) ≤ 1
      rw [ite_eq_left rfl]
    · intro j _ hj
      show (if j = s then (1 : ℝ) else 0) = 0
      rw [ite_eq_right hj]
    · intro h
      exact absurd hsr h
  have key : E (fun ω => ∑ j ∈ range F.r, detW s () j ω * |F.Zd ρ {u} {u} B 0 1 j ω|)
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p) :=
    F.sampled_moment_abs hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN (isMean_eval ())
      {u} {u} B 0 1 (detW s) hw0 hw1 hε
      (fun rpre i l h => ⟨hobs rpre i l h 0 (Nat.zero_le 1), hobs rpre i l h 1 le_rfl⟩)
  have e : (fun ω => ∑ j ∈ range F.r, detW s () j ω * |F.Zd ρ {u} {u} B 0 1 j ω|)
      = fun ω => |F.xpath ρ u B ω (s + 1) - F.xpath ρ u B ω s| := by
    funext ω
    rw [Finset.sum_eq_single s]
    · show (if s = s then (1 : ℝ) else 0) * |F.Zd ρ {u} {u} B 0 1 s ω| = _
      rw [ite_eq_left rfl, one_mul]
      rfl
    · intro j _ hj
      show (if j = s then (1 : ℝ) else 0) * |F.Zd ρ {u} {u} B 0 1 j ω| = 0
      rw [ite_eq_right hj, zero_mul]
    · intro h
      exact absurd hsr h
  rwa [e] at key

/-- Expected absolute increment of the empirical path at a deterministic round. -/
theorem epath_incr_le {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) (u : ι) (B : List ι) (s : ℕ) (hs : s < F.r) {ε : ℝ} (hε : 0 ≤ ε)
    (hobs : ∀ rpre i l, rpre.reverse ++ i :: l = B → ∀ ds, ds ≤ 1 →
      F.ObsBound ε (F.incrExp p ρ θ N u s rpre i l ds)) :
    Iexp (Bexp ρ B.length) N (fun ξ =>
        E (fun ω => |F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s|))
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p)
        + 1 / Real.sqrt N := by
  have hB := isMean_Bexp hρ0 hρ1 B.length
  have hI := isMean_Iexp hB N
  have hinc := F.incr_sampled hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN u B s hs hε hobs
  have hpt : ∀ (ξ : Fin N → List Bool) (ω : ∀ i, T i),
      |F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s| ≤
        |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|
          + |F.xpath ρ u B ω (s + 1) - F.xpath ρ u B ω s| := by
    intro ξ ω
    rw [F.epath_incr]
    have h := abs_add_le (emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω)
      (F.Zd ρ {u} {u} B 0 1 s ω)
    rw [sub_add_cancel] at h
    exact h
  have e1 : Iexp (Bexp ρ B.length) N (fun ξ =>
        E (fun ω => |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|))
      = E (fun ω => Iexp (Bexp ρ B.length) N (fun ξ =>
          |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|)) := hI.E_comm _
  have h2 : E (fun ω => Iexp (Bexp ρ B.length) N (fun ξ =>
      |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|)) ≤ 1 / Real.sqrt N := by
    refine E_le_of_le fun ω => ?_
    have h := Iexp_abs_emp_sub_le hB (h := F.smp {u} {u} B 0 1 s ω)
      (F.abs_smp_le_one {u} {u} B 0 1 s ω) hN
    rwa [F.Bexp_smp hρ0 hρ1] at h
  calc Iexp (Bexp ρ B.length) N (fun ξ =>
          E (fun ω => |F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s|))
      ≤ Iexp (Bexp ρ B.length) N (fun ξ =>
          E (fun ω => |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|)
            + E (fun ω => |F.xpath ρ u B ω (s + 1) - F.xpath ρ u B ω s|)) :=
        hI.mono _ _ fun ξ => (E_mono (hpt ξ)).trans_eq (E_add _ _)
    _ = E (fun ω => Iexp (Bexp ρ B.length) N (fun ξ =>
            |emp (F.smp {u} {u} B 0 1 s ω) ξ - F.Zd ρ {u} {u} B 0 1 s ω|))
          + E (fun ω => |F.xpath ρ u B ω (s + 1) - F.xpath ρ u B ω s|) := by
        rw [hI.add, hI.const, e1]
    _ ≤ 1 / Real.sqrt N
          + Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p) :=
        add_le_add h2 hinc
    _ = Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p)
          + 1 / Real.sqrt N := add_comm _ _

/-- Expected total variation of the empirical path of a block. -/
theorem vari_epath_le {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {N : ℕ}
    (hN : 0 < N) (u : ι) (B : List ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hobs : ∀ s, s < F.r → ∀ rpre i l, rpre.reverse ++ i :: l = B → ∀ ds, ds ≤ 1 →
      F.ObsBound ε (F.incrExp p ρ θ N u s rpre i l ds)) :
    Iexp (Bexp ρ B.length) N (fun ξ => E (fun ω => vari (F.epath u B ξ ω) F.r))
      ≤ F.r * (Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p)
          + 1 / Real.sqrt N) := by
  have hI := isMean_Iexp (isMean_Bexp hρ0 hρ1 B.length) N
  have e : (fun ξ : Fin N → List Bool => E (fun ω => vari (F.epath u B ξ ω) F.r))
      = fun ξ => ∑ s ∈ range F.r,
          E (fun ω => |F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s|) := by
    funext ξ
    unfold vari
    rw [E_sum]
  rw [e, hI.sum]
  calc ∑ s ∈ range F.r, Iexp (Bexp ρ B.length) N (fun ξ =>
          E (fun ω => |F.epath u B ξ ω (s + 1) - F.epath u B ξ ω s|))
      ≤ ∑ _s ∈ range F.r,
          (Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p)
            + 1 / Real.sqrt N) :=
        Finset.sum_le_sum fun s hs =>
          F.epath_incr_le hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN u B s
            (Finset.mem_range.mp hs) hε (hobs s (Finset.mem_range.mp hs))
    _ = F.r * (Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) B.length ^ (1 / p)
          + 1 / Real.sqrt N) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The cross term -/

/-- **The sampled cross term.**  The test is the capped increment of the empirical path of
the block `{u} ∪ BU`.  It multiplies the error of the empirical path of the other block.
Replace that empirical path by the exact path (cost `1/√N`, because the stop weights do not
read the samples of the other block), add `z` to the block (cost `W^(1/p)` by the sampled
moment bound), and apply Lemma `observable` on a fresh sampled superset of `{z, v}`. -/
theorem cross_sampled {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) {H : ℝ}
    (hH : 0 < H) {N : ℕ} (hN : 0 < N) (z u v : ι) (BU BV : List ι) (d : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hmom : ∀ rpre i l, rpre.reverse ++ i :: l = BV →
      F.ObsBound ε (F.crossMomExp p ρ θ H N z u v BU d rpre i l (insert z {v})) ∧
      F.ObsBound ε (F.crossMomExp p ρ θ H N z u v BU d rpre i l {v}))
    (hcross : F.ObsBound ε (F.crossExp ρ H N z u v BU BV d)) :
    |Iexp (Bexp ρ BU.length) N (fun ξU => Iexp (Bexp ρ BV.length) N (fun ξV =>
        E (fun ω => ∑ s ∈ range F.r,
          (F.b ω - F.epath v BV ξV ω (s + 1 - d)) * F.crossTest H u v BU BV ξU ξV s ω)))|
      ≤ ε + Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) BV.length ^ (1 / p)
        + 1 / Real.sqrt N := by
  have hLU := isMean_Iexp (isMean_Bexp hρ0 hρ1 BU.length) N
  have hLV := isMean_Iexp (isMean_Bexp hρ0 hρ1 BV.length) N
  have hν : (0 : ℝ) ≤ 1 / Real.sqrt N := by positivity
  -- the moment bound with the stop weights of the block `u`
  have hM : Iexp (Bexp ρ BU.length) N (fun ξU => E (fun ω => ∑ s ∈ range F.r,
        F.capWeight H u BU ξU s ω * |F.Zd ρ (insert z {v}) {v} BV d d s ω|))
      ≤ Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) BV.length ^ (1 / p) :=
    F.sampled_moment_abs hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN hLU (insert z {v}) {v}
      BV d d (F.capWeight H u BU) (fun ξ s ω => F.capWeight_nonneg hH u BU ξ s ω)
      (fun ξ ω => F.sum_capWeight_le hH u BU ξ ω) hε hmom
  -- the difference from the experiment, on fixed samples
  have hD : ∀ ξU ξV : Fin N → List Bool,
      |E (fun ω => ∑ s ∈ range F.r,
          (F.b ω - F.epath v BV ξV ω (s + 1 - d)) * F.crossTest H u v BU BV ξU ξV s ω)
        - Bexp ρ BV.length (fun c =>
            F.corr (sel (insert z {v}) BV c) d (F.crossTest H u v BU BV ξU ξV))|
      ≤ E (fun ω => ∑ s ∈ range F.r,
            F.capWeight H u BU ξU s ω * |F.Zd ρ (insert z {v}) {v} BV d d s ω|)
        + E (fun ω => ∑ s ∈ range F.r, F.capWeight H u BU ξU s ω
            * |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)|) := by
    intro ξU ξV
    rw [F.Bexp_corr hρ0 hρ1, ← E_sub, ← E_add]
    refine (abs_E_le _).trans (E_mono fun ω => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hg := F.abs_crossTest_le hH u v BU BV ξU ξV s ω
    have e : (F.b ω - F.epath v BV ξV ω (s + 1 - d)) * F.crossTest H u v BU BV ξU ξV s ω
        - (F.b ω - Zavg F.D ρ (insert z {v}) BV (s + 1 - d) ω)
          * F.crossTest H u v BU BV ξU ξV s ω
        = (F.Zd ρ (insert z {v}) {v} BV d d s ω
            - (F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)))
          * F.crossTest H u v BU BV ξU ξV s ω := by
      simp only [Zd, xpath]
      ring
    rw [e, abs_mul]
    have h3 : |F.Zd ρ (insert z {v}) {v} BV d d s ω
          - (F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d))|
        ≤ |F.Zd ρ (insert z {v}) {v} BV d d s ω|
          + |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)| := abs_sub _ _
    calc |F.Zd ρ (insert z {v}) {v} BV d d s ω
            - (F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d))|
          * |F.crossTest H u v BU BV ξU ξV s ω|
        ≤ (|F.Zd ρ (insert z {v}) {v} BV d d s ω|
            + |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)|)
          * F.capWeight H u BU ξU s ω :=
          mul_le_mul h3 hg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = F.capWeight H u BU ξU s ω * |F.Zd ρ (insert z {v}) {v} BV d d s ω|
          + F.capWeight H u BU ξU s ω
            * |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)| := by ring
  -- the error of the empirical path at the stop
  have hR : ∀ ξU : Fin N → List Bool,
      Iexp (Bexp ρ BV.length) N (fun ξV => E (fun ω => ∑ s ∈ range F.r,
        F.capWeight H u BU ξU s ω
          * |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)|))
      ≤ 1 / Real.sqrt N := by
    intro ξU
    rw [hLV.E_comm]
    refine E_le_of_le fun ω => ?_
    rw [hLV.sum]
    calc ∑ s ∈ range F.r, Iexp (Bexp ρ BV.length) N (fun ξV =>
            F.capWeight H u BU ξU s ω
              * |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)|)
        ≤ ∑ s ∈ range F.r, F.capWeight H u BU ξU s ω * (1 / Real.sqrt N) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [hLV.smul]
          exact mul_le_mul_of_nonneg_left
            (F.Iexp_abs_epath_sub_le hρ0 hρ1 hN v BV ω (s + 1 - d))
            (F.capWeight_nonneg hH u BU ξU s ω)
      _ = (∑ s ∈ range F.r, F.capWeight H u BU ξU s ω) * (1 / Real.sqrt N) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (1 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_right (F.sum_capWeight_le hH u BU ξU ω) hν
      _ = 1 / Real.sqrt N := one_mul _
  have hX : |Iexp (Bexp ρ BU.length) N (fun ξU => Iexp (Bexp ρ BV.length) N (fun ξV =>
      Bexp ρ BV.length (fun c =>
        F.corr (sel (insert z {v}) BV c) d (F.crossTest H u v BU BV ξU ξV))))| ≤ ε := hcross
  have hmain := hLU.abs_le_of_approx hLV
    (fun ξU ξV => E (fun ω => ∑ s ∈ range F.r,
      (F.b ω - F.epath v BV ξV ω (s + 1 - d)) * F.crossTest H u v BU BV ξU ξV s ω))
    (fun ξU ξV => Bexp ρ BV.length (fun c =>
      F.corr (sel (insert z {v}) BV c) d (F.crossTest H u v BU BV ξU ξV)))
    (fun ξU => E (fun ω => ∑ s ∈ range F.r,
      F.capWeight H u BU ξU s ω * |F.Zd ρ (insert z {v}) {v} BV d d s ω|))
    (fun ξU ξV => E (fun ω => ∑ s ∈ range F.r, F.capWeight H u BU ξU s ω
      * |F.epath v BV ξV ω (s + 1 - d) - F.xpath ρ v BV ω (s + 1 - d)|))
    hD
  have hR' := hLU.le_const hR
  linarith [hmain, hX, hM, hR']

/-! ### The capped product -/

/-- **The sampled capped product inequality.**  Let Lemma `observable` hold with error `ε`
for the experiments of `Family`, let the designated output have bias at most `ε`, and let
a sampled superset of `{x}` agree with the designated output at the terminal time up to
`δ`.  Then for every cap `H > 0`,
`1/4 ≤ 5ε + δ + 2H(ε + W^(1/p) + 1/√N) + 2r(W^(1/p) + 1/√N)/H`,
where `W = a^m + (2pρε + 2C/√N)(1 + a + ... + a^(m-1))`. -/
theorem sampled_capped_product {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) (hr : 1 ≤ F.r)
    {H : ℝ} (hH : 0 < H) {N : ℕ} (hN : 0 < N) (x y z : ι) (BX BY : List ι) (m : ℕ)
    (hlX : BX.length = m) (hlY : BY.length = m) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y)
    (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    {ε δ : ℝ} (hbias : |E F.b - 1 / 2| ≤ ε)
    (hterm : Bexp ρ BX.length (fun c =>
      E (fun ω => |F.b ω - F.D (sel {x} BX c) F.r ω|)) ≤ δ)
    (hobs : ∀ X, F.Family p ρ θ H N x y z BX BY X → F.ObsBound ε X) :
    1 / 4 ≤ 5 * ε + δ
      + 2 * H * (ε + Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) m ^ (1 / p)
          + 1 / Real.sqrt N)
      + 2 * F.r * (Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) m ^ (1 / p)
          + 1 / Real.sqrt N) / H := by
  subst hlX
  have hε : 0 ≤ ε := (abs_nonneg _).trans hbias
  have hHne : H ≠ 0 := hH.ne'
  have hLX := isMean_Iexp (isMean_Bexp hρ0 hρ1 BX.length) N
  have hLY := isMean_Iexp (isMean_Bexp hρ0 hρ1 BY.length) N
  have eW : Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) BY.length
      = Sbound a (2 * p * ρ * ε + 2 * C / Real.sqrt N) BX.length := by rw [hlY]
  -- time zero
  have hP0 := F.E_P0_sampled hρ0 hρ1 hr x y z BX BY hxz hyz hxy hzX hzY hyX hxY hXY hbias
    (hobs _ Family.meanX) (hobs _ Family.meanY) (hobs _ Family.corrX) (hobs _ Family.corrY)
  -- the two cross terms
  have hT1 := F.cross_sampled hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hH hN z x y BX BY 1
    hε (fun rpre i l h =>
      ⟨hobs _ (Family.momYin rpre i l h), hobs _ (Family.momYout rpre i l h)⟩)
    (hobs _ Family.crossX)
  have hT2 := F.cross_sampled hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hH hN z y x BY BX 0
    hε (fun rpre i l h =>
      ⟨hobs _ (Family.momXin rpre i l h), hobs _ (Family.momXout rpre i l h)⟩)
    (hobs _ Family.crossY)
  rw [eW] at hT1
  -- variation
  have hVX := F.vari_epath_le hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN x BX hε
    (fun s hs rpre i l h ds hds => hobs _ (Family.incrX s hs rpre i l h ds hds))
  have hVY := F.vari_epath_le hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hN y BY hε
    (fun s hs rpre i l h ds hds => hobs _ (Family.incrY s hs rpre i l h ds hds))
  rw [eW] at hVY
  -- the terminal time
  have hTm := F.terminal_sampled hρ0 hρ1 hN x BX hterm
  -- bounds on the empirical paths
  have hbu : ∀ (u : ι) (B : List ι) (ξ : Fin N → List Bool) (ω : ∀ i, T i) (t : ℕ),
      |F.b ω - F.epath u B ξ ω t| ≤ 1 := by
    intro u B ξ ω t
    obtain ⟨h1, h2⟩ := F.epath_mem u B ξ ω t
    rw [abs_le]
    rcases F.b_bit ω with h | h <;> rw [h] <;> constructor <;> linarith
  -- the pathwise inequality for the empirical paths
  have hpath : ∀ (ξX ξY : Fin N → List Bool) (ω : ∀ i, T i),
      (F.b ω - F.epath x BX ξX ω 0) * (F.b ω - F.epath y BY ξY ω 0) ≤
        H * (∑ s ∈ range F.r,
            (F.b ω - F.epath y BY ξY ω (s + 1 - 1)) * F.crossTest H x y BX BY ξX ξY s ω)
        + H * (∑ s ∈ range F.r,
            (F.b ω - F.epath x BX ξX ω (s + 1 - 0)) * F.crossTest H y x BY BX ξY ξX s ω)
        + |F.b ω - F.epath x BX ξX ω F.r|
        + H⁻¹ * vari (F.epath x BX ξX ω) F.r + H⁻¹ * vari (F.epath y BY ξY ω) F.r := by
    intro ξX ξY ω
    have hP : ∀ s, |(F.b ω - F.epath x BX ξX ω s) * (F.b ω - F.epath y BY ξY ω s)| ≤ 1 := by
      intro s
      rw [abs_mul]
      calc |F.b ω - F.epath x BX ξX ω s| * |F.b ω - F.epath y BY ξY ω s| ≤ 1 * 1 :=
            mul_le_mul (hbu x BX ξX ω s) (hbu y BY ξY ω s) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h := capped_path (F.b ω) (F.epath x BX ξX ω) (F.epath y BY ξY ω) hH hP F.r
    have e : ∑ s ∈ range F.r, cap H (F.epath x BX ξX ω) (F.epath y BY ξY ω) (s + 1) *
          ((F.b ω - F.epath y BY ξY ω s) * (F.epath x BX ξX ω (s + 1) - F.epath x BX ξX ω s)
            + (F.b ω - F.epath x BX ξX ω (s + 1))
              * (F.epath y BY ξY ω (s + 1) - F.epath y BY ξY ω s))
        = H * (∑ s ∈ range F.r,
            (F.b ω - F.epath y BY ξY ω (s + 1 - 1)) * F.crossTest H x y BX BY ξX ξY s ω)
          + H * (∑ s ∈ range F.r,
            (F.b ω - F.epath x BX ξX ω (s + 1 - 0))
              * F.crossTest H y x BY BX ξY ξX s ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      show cap H (F.epath x BX ξX ω) (F.epath y BY ξY ω) (s + 1) *
          ((F.b ω - F.epath y BY ξY ω s) * (F.epath x BX ξX ω (s + 1) - F.epath x BX ξX ω s)
            + (F.b ω - F.epath x BX ξX ω (s + 1))
              * (F.epath y BY ξY ω (s + 1) - F.epath y BY ξY ω s))
        = H * ((F.b ω - F.epath y BY ξY ω s)
              * (cap H (F.epath x BX ξX ω) (F.epath y BY ξY ω) (s + 1)
                * (F.epath x BX ξX ω (s + 1) - F.epath x BX ξX ω s) / H))
          + H * ((F.b ω - F.epath x BX ξX ω (s + 1))
              * (cap H (F.epath y BY ξY ω) (F.epath x BX ξX ω) (s + 1)
                * (F.epath y BY ξY ω (s + 1) - F.epath y BY ξY ω s) / H))
      rw [cap_comm H (F.epath y BY ξY ω) (F.epath x BX ξX ω)]
      field_simp
    have h3 : |(F.b ω - F.epath x BX ξX ω F.r) * (F.b ω - F.epath y BY ξY ω F.r)|
        ≤ |F.b ω - F.epath x BX ξX ω F.r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbu y BY ξY ω F.r)
    rw [e] at h
    linarith
  -- expectation over the tapes and the two lists of samples
  have hE := fun (ξX ξY : Fin N → List Bool) =>
    (E_mono (hpath ξX ξY)).trans_eq
      ((isMean_E (Ω := ∀ i, T i)).lin5 H H H⁻¹ H⁻¹ _ _ _ _ _)
  have hY := fun ξX : Fin N → List Bool =>
    (hLY.mono _ _ (hE ξX)).trans_eq (hLY.lin5 H H H⁻¹ H⁻¹ _ _ _ _ _)
  have hall := (hLX.mono _ _ hY).trans_eq (hLX.lin5 H H H⁻¹ H⁻¹ _ _ _ _ _)
  -- the left side is the exact product at time zero
  have eL : Iexp (Bexp ρ BX.length) N (fun ξX => Iexp (Bexp ρ BY.length) N (fun ξY =>
        E (fun ω => (F.b ω - F.epath x BX ξX ω 0) * (F.b ω - F.epath y BY ξY ω 0))))
      = E (fun ω => (F.b ω - F.xpath ρ x BX ω 0) * (F.b ω - F.xpath ρ y BY ω 0)) := by
    have e1 : ∀ ξX : Fin N → List Bool, Iexp (Bexp ρ BY.length) N (fun ξY =>
          E (fun ω => (F.b ω - F.epath x BX ξX ω 0) * (F.b ω - F.epath y BY ξY ω 0)))
        = E (fun ω => (F.b ω - F.epath x BX ξX ω 0) * (F.b ω - F.xpath ρ y BY ω 0)) := by
      intro ξX
      rw [hLY.E_comm]
      refine E_congr fun ω => ?_
      rw [hLY.smul, hLY.sub, hLY.const, F.Iexp_epath hρ0 hρ1 hN]
    rw [funext e1, hLX.E_comm]
    refine E_congr fun ω => ?_
    rw [hLX.mul_const, hLX.sub, hLX.const, F.Iexp_epath hρ0 hρ1 hN]
  -- the second cross term, with the two lists exchanged
  have e2 : Iexp (Bexp ρ BX.length) N (fun ξX => Iexp (Bexp ρ BY.length) N (fun ξY =>
        E (fun ω => ∑ s ∈ range F.r,
          (F.b ω - F.epath x BX ξX ω (s + 1 - 0)) * F.crossTest H y x BY BX ξY ξX s ω)))
      = Iexp (Bexp ρ BY.length) N (fun ξY => Iexp (Bexp ρ BX.length) N (fun ξX =>
        E (fun ω => ∑ s ∈ range F.r,
          (F.b ω - F.epath x BX ξX ω (s + 1 - 0)) * F.crossTest H y x BY BX ξY ξX s ω))) :=
    Iexp_exch (fun f => Bexp_exch ρ hLX BY.length f) N _
  have e3 : Iexp (Bexp ρ BX.length) N (fun ξX => Iexp (Bexp ρ BY.length) N (fun _ =>
        E (fun ω => |F.b ω - F.epath x BX ξX ω F.r|)))
      = Iexp (Bexp ρ BX.length) N (fun ξX =>
        E (fun ω => |F.b ω - F.epath x BX ξX ω F.r|)) := by
    congr 1
    funext ξX
    exact hLY.const _
  have e4 : Iexp (Bexp ρ BX.length) N (fun ξX => Iexp (Bexp ρ BY.length) N (fun _ =>
        E (fun ω => vari (F.epath x BX ξX ω) F.r)))
      = Iexp (Bexp ρ BX.length) N (fun ξX => E (fun ω => vari (F.epath x BX ξX ω) F.r)) := by
    congr 1
    funext ξX
    exact hLY.const _
  have e5 : Iexp (Bexp ρ BX.length) N (fun _ => Iexp (Bexp ρ BY.length) N (fun ξY =>
        E (fun ω => vari (F.epath y BY ξY ω) F.r)))
      = Iexp (Bexp ρ BY.length) N (fun ξY => E (fun ω => vari (F.epath y BY ξY ω) F.r)) :=
    hLX.const _
  rw [eL, e2, e3, e4, e5] at hall
  -- collect the terms
  have hi : 0 < H⁻¹ := inv_pos.mpr hH
  have hA := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hT1) hH.le
  have hB := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hT2) hH.le
  have hCX := mul_le_mul_of_nonneg_left hVX hi.le
  have hCY := mul_le_mul_of_nonneg_left hVY hi.le
  have e6 : ∀ V : ℝ, 2 * (F.r : ℝ) * V / H = H⁻¹ * (F.r * V) + H⁻¹ * (F.r * V) := by
    intro V
    rw [div_eq_mul_inv]
    ring
  rw [e6]
  linarith

end Fallback

end Coin13.Sampling
