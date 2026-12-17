module
public import Coin13.SamplePaths

@[expose] public section

/-!
# The sampled experiments are legitimate deviations

Every experiment of `Fallback.Family` is a deviation that the coalition of everybody except
the honest party can run (`Fallback.Legit`): the honest party survives on all coins, and on
all coins the test only reads the other tapes and the public prefix, with total absolute
mass at most one.

Consequently the unrestricted hypothesis of `System` implies the sampled hypotheses, and
`System.sampled_capped` recovers the sampled inequality for every `System`.
-/

namespace Coin13.Sampling

open Finset

theorem sum_abs_ite_le (r s₀ : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    ∑ s ∈ range r, |if s = s₀ then c else 0| ≤ 1 := by
  have e : ∀ s ∈ range r, |if s = s₀ then c else 0| = if s = s₀ then |c| else 0 := by
    intro s _
    split_ifs
    · rfl
    · exact abs_zero
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs
  · exact hc
  · exact zero_le_one

theorem mem_of_split {α : Type*} {rpre : List α} {i : α} {l B : List α}
    (h : rpre.reverse ++ i :: l = B) : i ∈ B := by
  rw [← h]
  exact List.mem_append_right _ List.mem_cons_self

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]

omit [DecidableEq ι] [Fintype ι] [∀ i, Fintype (T i)] in
theorem detW_nonneg (s : ℕ) (κ : Unit) (j : ℕ) (ω : ∀ i, T i) : 0 ≤ detW s κ j ω := by
  show (0 : ℝ) ≤ if j = s then 1 else 0
  split_ifs <;> norm_num

omit [DecidableEq ι] [Fintype ι] [∀ i, Fintype (T i)] in
theorem sum_detW_le (r s : ℕ) (κ : Unit) (ω : ∀ i, T i) :
    ∑ j ∈ range r, detW s κ j ω ≤ 1 := by
  show ∑ j ∈ range r, (if j = s then (1 : ℝ) else 0) ≤ 1
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

namespace Fallback

variable (F : Fallback ι T)

theorem legit_zeroMean {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (u : ι) (B : List ι) :
    F.Legit (zeroMeanExp ρ u B) where
  mean := isMean_Bexp hρ0 hρ1 B.length
  mem := fun c => subset_sel {u} B c (Finset.mem_singleton_self u)
  d_le := le_rfl
  obs := fun _ _ _ _ _ _ => rfl
  sum_le := fun _ _ => sum_abs_ite_le F.r 0 (by norm_num)

theorem legit_zeroCorr {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z u : ι) (B : List ι)
    (hzu : z ≠ u) (hzB : z ∉ B) : F.Legit (F.zeroCorrExp ρ z u B) where
  mean := isMean_Bexp hρ0 hρ1 B.length
  mem := fun _ => Finset.mem_singleton_self z
  d_le := le_rfl
  obs := by
    intro c s _ ω ω' h
    show (if s = 0 then F.D (sel {u} B c) 0 ω - 1 / 2 else 0)
      = if s = 0 then F.D (sel {u} B c) 0 ω' - 1 / 2 else 0
    rw [F.D_sel_obs (by simpa using hzu) hzB c (Nat.zero_le _) h]
  sum_le := by
    intro c ω
    refine sum_abs_ite_le F.r 0 ?_
    rw [abs_le]
    constructor <;>
      linarith [F.D_nonneg (sel {u} B c) 0 ω, F.D_le_one (sel {u} B c) 0 ω]

/-- The experiment of the mixed term is legitimate when the honest label is outside both
roots and the remaining labels, and can compute the stop weights. -/
theorem legit_mixExp {p ρ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} {Q : Type}
    {M : (Q → ℝ) → ℝ} (hM : IsMean M) (i : ι) (l : List ι) (Gq Gq' : Q → Finset ι)
    (d d' : ℕ) (w : Q → ℕ → (∀ i, T i) → ℝ) (Gs : Q → Finset ι) (ds : ℕ) (hds : ds ≤ 1)
    (hil : i ∉ l) (hiG : ∀ q, i ∉ Gq q) (hiG' : ∀ q, i ∉ Gq' q)
    (hw0 : ∀ q s ω, 0 ≤ w q s ω) (hw1 : ∀ q ω, ∑ s ∈ range F.r, w q s ω ≤ 1)
    (hwobs : ∀ q s, s < F.r → Obs F.same i (s + 1) (w q s)) :
    F.Legit (F.mixExp p ρ N M i l Gq Gq' d d' w Gs ds) where
  mean := hM.comp fun _ =>
    (isMean_Iexp (isMean_Bexp hρ0 hρ1 l.length) N).comp fun _ => isMean_Bexp hρ0 hρ1 l.length
  mem := fun κ => subset_sel _ l κ.2.2 (Finset.mem_insert_self i _)
  d_le := hds
  obs := by
    intro κ s hs ω ω' h
    show w κ.1 s ω * phi p ((1 - ρ) * emp (F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω) κ.2.1)
      = w κ.1 s ω' * phi p ((1 - ρ) * emp (F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω') κ.2.1)
    have e1 : w κ.1 s ω = w κ.1 s ω' := hwobs κ.1 s hs ω ω' h
    have e2 : F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω = F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω' := by
      funext c
      unfold smp
      rw [F.D_sel_obs (hiG κ.1) hil c (Nat.sub_le _ _) h,
        F.D_sel_obs (hiG' κ.1) hil c (Nat.sub_le _ _) h]
    rw [e1, e2]
  sum_le := by
    intro κ ω
    refine (Finset.sum_le_sum fun s _ => ?_).trans (hw1 κ.1 ω)
    show |w κ.1 s ω * phi p ((1 - ρ) * emp (F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω) κ.2.1)|
      ≤ w κ.1 s ω
    have hρ' : (0 : ℝ) ≤ 1 - ρ := by linarith
    have h1 : |(1 - ρ) * emp (F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω) κ.2.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hρ']
      calc (1 - ρ) * |emp (F.smp (Gq κ.1) (Gq' κ.1) l d d' s ω) κ.2.1| ≤ 1 * 1 :=
            mul_le_mul (by linarith)
              (abs_emp_le (F.abs_smp_le_one (Gq κ.1) (Gq' κ.1) l d d' s ω) κ.2.1)
              (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [abs_mul, abs_of_nonneg (hw0 κ.1 s ω)]
    exact mul_le_of_le_one_right (hw0 κ.1 s ω) (abs_phi_le_one hp h1)

theorem legit_splitExp {p ρ θ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {N : ℕ} {K : Type} {A₀ : (K → ℝ) → ℝ} (hA₀ : IsMean A₀) (G G' : Finset ι)
    (d d' : ℕ) (w : K → ℕ → (∀ i, T i) → ℝ) (rpre : List ι) (i : ι) (l : List ι)
    (Gs : Finset ι) (ds : ℕ) (hds : ds ≤ 1) (hnd : (rpre.reverse ++ i :: l).Nodup)
    (hiG : i ∉ G) (hiG' : i ∉ G') (hw0 : ∀ κ s ω, 0 ≤ w κ s ω)
    (hw1 : ∀ κ ω, ∑ s ∈ range F.r, w κ s ω ≤ 1)
    (hwobs : ∀ κ s, s < F.r → Obs F.same i (s + 1) (w κ s)) :
    F.Legit (F.splitExp p ρ θ N A₀ G G' d d' w rpre i l Gs ds) := by
  have hil : i ∉ l :=
    (List.nodup_cons.mp (hnd.sublist (List.sublist_append_right _ _))).1
  have hir : i ∉ rpre := fun h =>
    List.disjoint_of_nodup_append hnd (List.mem_reverse.mpr h) List.mem_cons_self
  exact F.legit_mixExp hp hρ0 hρ1 (isMean_preLaw hA₀ hθ0 hθ1 rpre.length) i l _ _ d d' _ _
    ds hds hil (fun q hmem => (mem_sel rpre q.2 hmem).elim hiG hir)
    (fun q hmem => (mem_sel rpre q.2 hmem).elim hiG' hir) (fun q => hw0 q.1)
    (fun q => hw1 q.1) (fun q => hwobs q.1)

theorem legit_incrExp {p ρ θ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {N : ℕ} (u : ι) (B : List ι) (hB : B.Nodup) (huB : u ∉ B) (s : ℕ)
    (rpre : List ι) (i : ι) (l : List ι) (h : rpre.reverse ++ i :: l = B) (ds : ℕ)
    (hds : ds ≤ 1) : F.Legit (F.incrExp p ρ θ N u s rpre i l ds) := by
  have hiu : i ∉ ({u} : Finset ι) := by
    have : i ≠ u := fun e => huB (e ▸ mem_of_split h)
    simpa using this
  exact F.legit_splitExp hp hρ0 hρ1 hθ0 hθ1 (isMean_eval ()) {u} {u} 0 1 (detW s) rpre i l
    {u} ds hds (h ▸ hB) hiu hiu (detW_nonneg s) (sum_detW_le F.r s)
    (fun _ _ _ _ _ _ => rfl)

theorem legit_crossMomExp {p ρ θ H : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hH : 0 < H) {N : ℕ} (z u v : ι) (BU BV : List ι)
    (hBV : BV.Nodup) (hzBV : z ∉ BV) (hvBV : v ∉ BV) (huBV : u ∉ BV)
    (hdisj : ∀ j ∈ BV, j ∉ BU) (d : ℕ) (hd : d ≤ 1) (rpre : List ι) (i : ι) (l : List ι)
    (h : rpre.reverse ++ i :: l = BV) (Gs : Finset ι) :
    F.Legit (F.crossMomExp p ρ θ H N z u v BU d rpre i l Gs) := by
  have hi : i ∈ BV := mem_of_split h
  have hiz : i ≠ z := fun e => hzBV (e ▸ hi)
  have hiv : i ≠ v := fun e => hvBV (e ▸ hi)
  have hiu : i ≠ u := fun e => huBV (e ▸ hi)
  have hiG : i ∉ insert z ({v} : Finset ι) := by simp [hiz, hiv]
  have hiG' : i ∉ ({v} : Finset ι) := by simpa using hiv
  refine F.legit_splitExp hp hρ0 hρ1 hθ0 hθ1
    (isMean_Iexp (isMean_Bexp hρ0 hρ1 BU.length) N) (insert z {v}) {v} d d
    (F.capWeight H u BU) rpre i l Gs d hd (h ▸ hBV) hiG hiG'
    (fun ξ s ω => F.capWeight_nonneg hH u BU ξ s ω)
    (fun ξ ω => F.sum_capWeight_le hH u BU ξ ω) ?_
  intro ξ s _ ω ω' hind
  show capw H (F.epath u BU ξ ω) s / H = capw H (F.epath u BU ξ ω') s / H
  rw [capw_congr (F.epath_obs hiu (hdisj i hi) ξ hind)]

theorem legit_crossExp {ρ H : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hH : 0 < H) (N : ℕ)
    (z u v : ι) (BU BV : List ι) (hzu : z ≠ u) (hzv : z ≠ v) (hzBU : z ∉ BU)
    (hzBV : z ∉ BV) (d : ℕ) (hd : d ≤ 1) : F.Legit (F.crossExp ρ H N z u v BU BV d) where
  mean := (isMean_Iexp (isMean_Bexp hρ0 hρ1 BU.length) N).comp fun _ =>
    (isMean_Iexp (isMean_Bexp hρ0 hρ1 BV.length) N).comp fun _ =>
      isMean_Bexp hρ0 hρ1 BV.length
  mem := fun κ => subset_sel _ BV κ.2.2 (Finset.mem_insert_self z _)
  d_le := hd
  obs := by
    intro κ s _ ω ω' h
    have eU := F.epath_obs hzu hzBU κ.1 h
    have eV := F.epath_obs hzv hzBV κ.2.1 h
    show cap H (F.epath u BU κ.1 ω) (F.epath v BV κ.2.1 ω) (s + 1)
          * (F.epath u BU κ.1 ω (s + 1) - F.epath u BU κ.1 ω s) / H
        = cap H (F.epath u BU κ.1 ω') (F.epath v BV κ.2.1 ω') (s + 1)
          * (F.epath u BU κ.1 ω' (s + 1) - F.epath u BU κ.1 ω' s) / H
    rw [cap_congr eU eV, eU (s + 1) le_rfl, eU s (Nat.le_succ s)]
  sum_le := fun κ ω =>
    (Finset.sum_le_sum fun s _ => F.abs_crossTest_le hH u v BU BV κ.1 κ.2.1 s ω).trans
      (F.sum_capWeight_le hH u BU κ.1 ω)

/-- **Every experiment of the family is a legitimate deviation**, for two disjoint
duplicate-free blocks and a further party `z`. -/
theorem Family.legit {p ρ θ H : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hH : 0 < H) {N : ℕ} {x y z : ι} {BX BY : List ι} (hBX : BX.Nodup)
    (hBY : BY.Nodup) (hxz : x ≠ z) (hyz : y ≠ z) (hxX : x ∉ BX) (hyY : y ∉ BY)
    (hzX : z ∉ BX) (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY)
    {X : Experiment ι T} (hX : F.Family p ρ θ H N x y z BX BY X) : F.Legit X := by
  cases hX with
  | meanX => exact F.legit_zeroMean hρ0 hρ1 x BX
  | meanY => exact F.legit_zeroMean hρ0 hρ1 y BY
  | corrX => exact F.legit_zeroCorr hρ0 hρ1 z x BX (Ne.symm hxz) hzX
  | corrY => exact F.legit_zeroCorr hρ0 hρ1 z y BY (Ne.symm hyz) hzY
  | incrX s hs rpre i l h ds hds =>
    exact F.legit_incrExp hp hρ0 hρ1 hθ0 hθ1 x BX hBX hxX s rpre i l h ds hds
  | incrY s hs rpre i l h ds hds =>
    exact F.legit_incrExp hp hρ0 hρ1 hθ0 hθ1 y BY hBY hyY s rpre i l h ds hds
  | momYin rpre i l h =>
    exact F.legit_crossMomExp hp hρ0 hρ1 hθ0 hθ1 hH z x y BX BY hBY hzY hyY hxY
      (fun j hj hjX => hXY j hjX hj) 1 le_rfl rpre i l h _
  | momYout rpre i l h =>
    exact F.legit_crossMomExp hp hρ0 hρ1 hθ0 hθ1 hH z x y BX BY hBY hzY hyY hxY
      (fun j hj hjX => hXY j hjX hj) 1 le_rfl rpre i l h _
  | momXin rpre i l h =>
    exact F.legit_crossMomExp hp hρ0 hρ1 hθ0 hθ1 hH z y x BY BX hBX hzX hxX hyX hXY 0
      (Nat.zero_le 1) rpre i l h _
  | momXout rpre i l h =>
    exact F.legit_crossMomExp hp hρ0 hρ1 hθ0 hθ1 hH z y x BY BX hBX hzX hxX hyX hXY 0
      (Nat.zero_le 1) rpre i l h _
  | crossX =>
    exact F.legit_crossExp hρ0 hρ1 hH N z x y BX BY (Ne.symm hxz) (Ne.symm hyz) hzX hzY 1
      le_rfl
  | crossY =>
    exact F.legit_crossExp hρ0 hρ1 hH N z y x BY BX (Ne.symm hyz) (Ne.symm hxz) hzY hzX 0
      (Nat.zero_le 1)

end Fallback

/-! ### The unrestricted hypothesis implies the sampled ones -/

namespace System

variable (Sys : System ι T)

/-- Lemma `observable` of a `System` covers every legitimate sampled experiment. -/
theorem obsBound_of_legit {X : Experiment ι T} (hX : (System.toFallback Sys).Legit X) :
    (System.toFallback Sys).ObsBound Sys.eps X := by
  show |X.A (fun κ => (System.toFallback Sys).corr (X.S κ) X.d (X.g κ))| ≤ Sys.eps
  exact hX.mean.abs_le_const fun κ =>
    Sys.obs X.i (X.S κ) (hX.mem κ) X.d hX.d_le (X.g κ) (hX.obs κ) (hX.sum_le κ)

variable [∀ i, Nonempty (T i)]

/-- **Consistency with the unsampled model.**  Every `System` satisfies the hypotheses of
the sampled capped product inequality, with its own `ε` and `δ`. -/
theorem sampled_capped {p ρ θ a C : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hsd : DisplacedIneq p C)
    (ha : 0 < a) (h0 : (1 - ρ) ^ p ≤ a * (1 - θ)) (h1 : C * ρ ^ p ≤ a * θ) (hr : 1 ≤ Sys.r)
    {H : ℝ} (hH : 0 < H) {N : ℕ} (hN : 0 < N) (x y z : ι) (BX BY : List ι) (m : ℕ)
    (hlX : BX.length = m) (hlY : BY.length = m) (hBX : BX.Nodup) (hBY : BY.Nodup)
    (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hxX : x ∉ BX) (hyY : y ∉ BY) (hzX : z ∉ BX)
    (hzY : z ∉ BY) (hyX : y ∉ BX) (hxY : x ∉ BY) (hXY : ∀ j ∈ BX, j ∉ BY) :
    1 / 4 ≤ 5 * Sys.eps + Sys.delta
      + 2 * H * (Sys.eps
          + Sbound a (2 * p * ρ * Sys.eps + 2 * C / Real.sqrt N) m ^ (1 / p)
          + 1 / Real.sqrt N)
      + 2 * Sys.r * (Sbound a (2 * p * ρ * Sys.eps + 2 * C / Real.sqrt N) m ^ (1 / p)
          + 1 / Real.sqrt N) / H := by
  refine (System.toFallback Sys).sampled_capped_product hp1 hp2 hρ0 hρ1 hθ0 hθ1 hC hsd ha h0 h1 hr hH
    hN x y z BX BY m hlX hlY hxz hyz hxy hzX hzY hyX hxY hXY Sys.bias ?_ ?_
  · refine (isMean_Bexp hρ0 hρ1 BX.length).le_const fun c => ?_
    exact Sys.terminal _ ⟨x, subset_sel {x} BX c (Finset.mem_singleton_self x)⟩
  · intro X hX
    exact System.obsBound_of_legit Sys
      (Fallback.Family.legit _ hp1.le hρ0 hρ1 hθ0 hθ1 hH hBX hBY hxz hyz hxX hyY hzX hzY hyX
        hxY hXY hX)

end System

end Coin13.Sampling
