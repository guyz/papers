module
public import Coin13.EfficientFamily
public import Coin13.Adversary
public import Coin13.Family

@[expose] public section

/-!
# The lower bound from a finite list of threshold deviations

`Protocol.ThrSecure e δ N L` is security against the following finite family only.

* The honest execution: every output has bias at most `e`, and two outputs disagree with
  probability at most `δ`.
* For each experiment `x` of the list `L`, two randomized stopping deviations of the
  coalition of everybody except `x.i`.  The coalition draws `U` uniformly from
  `{0, ..., N - 1}`, accumulates the positive (or the negative) part of the test `x.g`
  round by round, and stops in the first round in which the sum reaches `(U + 1) / N`.
  From then on the parties outside `x.S` are silent.  The output of `x.i` has bias at most
  `e` (`Protocol.thrMean`).
* For each experiment of `L` and each fixed round, the crash of the parties outside `x.S`:
  the output of `x.i` disagrees with the output of another survivor with probability at
  most `δ`.

`ThrSecure.capped`, `ThrSecure.paths_bound` and `ThrSecure.explicitRate` derive the
capped-product inequality and the finite bounds of the paper from this hypothesis for the
list `Protocol.effExps`.  The correlation bound of Lemma `observable` is proved here
(`ThrSecure.corr_le`) from the finite threshold identity `thr_layer`.

`Secure.thrSecure` and `FailStopSecure.thrSecure` show that the new hypothesis follows from
the security notions of `Coin13.Protocol` and `Coin13.Adversary`, and
`Protocol.thrMean_eq_attack` writes each threshold deviation as executions against the
interactive strategy `FailStop.attack`.
-/

namespace Coin13

open Finset

section Parts

variable {Ω : Type*}

/-- Positive part of a signed test. -/
def posPart (g : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun s ω => max (g s ω) 0

/-- Negative part of a signed test. -/
def negPart (g : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun s ω => max (-g s ω) 0

theorem posPart_nonneg (g : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : 0 ≤ posPart g s ω :=
  le_max_right _ _

theorem negPart_nonneg (g : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : 0 ≤ negPart g s ω :=
  le_max_right _ _

theorem sum_posPart_le (g : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    ∑ s ∈ range r, posPart g s ω ≤ ∑ s ∈ range r, |g s ω| :=
  Finset.sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)

theorem sum_negPart_le (g : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    ∑ s ∈ range r, negPart g s ω ≤ ∑ s ∈ range r, |g s ω| :=
  Finset.sum_le_sum fun _ _ => max_le (neg_le_abs _) (abs_nonneg _)

theorem posPart_sub_negPart (g : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) :
    posPart g s ω - negPart g s ω = g s ω := by
  show max (g s ω) 0 - max (-g s ω) 0 = g s ω
  rcases le_total 0 (g s ω) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h0, max_eq_left (by linarith)]
    ring

end Parts

/-- The cap inequality with a cap between `√R` and `2 √R`, for the exponent `8/5`.  The
natural cap `⌊√R⌋ + 1` satisfies the hypothesis. -/
theorem fromCapNat {R ε δ W z Hc : ℝ} (hR : 1 ≤ R) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ z) (hW : 0 < W) (hw : W ≤ z) (hH1 : R ^ ((1 : ℝ) / 2) ≤ Hc)
    (hH2 : Hc ≤ 2 * R ^ ((1 : ℝ) / 2))
    (path : 1 / 4 ≤ 5 * ε + δ + 2 * Hc * (ε + W ^ (1 / ((8 : ℝ) / 5)))
      + 2 * R * W ^ (1 / ((8 : ℝ) / 5)) / Hc) :
    cStar * R ^ (-(4 : ℝ) / 5) ≤ z := by
  let H := R ^ ((1 : ℝ) / 2)
  have hr : 0 < R := by linarith
  have hz : 0 < z := hW.trans_le hw
  have hh : 1 ≤ H := Real.one_le_rpow hR (by norm_num)
  have hhp : 0 < H := by linarith
  have hH1' : H ≤ Hc := hH1
  have hH2' : Hc ≤ 2 * H := hH2
  have sq : H * H = R := by
    dsimp [H]
    rw [← Real.rpow_add hr]
    norm_num
  let v := z ^ ((5 : ℝ) / 8)
  have hv : 0 ≤ v := by
    dsimp [v]
    positivity
  have ht : 1 / 128 ≤ H * v := by
    by_cases h : z ≤ 1
    · have hv' : z ≤ v := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge hz h (show (5 : ℝ) / 8 ≤ 1 by norm_num))
      have hw' : W ^ (1 / ((8 : ℝ) / 5)) ≤ v := by
        rw [show 1 / ((8 : ℝ) / 5) = 5 / 8 by norm_num]
        exact Real.rpow_le_rpow hW.le hw (by norm_num)
      have hW0 : 0 ≤ W ^ (1 / ((8 : ℝ) / 5)) := Real.rpow_nonneg hW.le _
      have hHc : 0 < Hc := hhp.trans_le hH1'
      have hdiv : 2 * R * W ^ (1 / ((8 : ℝ) / 5)) / Hc ≤ 2 * H * W ^ (1 / ((8 : ℝ) / 5)) := by
        rw [div_le_iff₀ hHc, ← sq]
        nlinarith [mul_nonneg (mul_nonneg hhp.le hW0) (sub_nonneg.mpr hH1')]
      have hcap : 2 * Hc * (ε + W ^ (1 / ((8 : ℝ) / 5))) ≤ 2 * (2 * H) * (v + v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH2' (by norm_num))
          (add_le_add (hε.trans hv') hw') (add_nonneg hε0 hW0) (by positivity)
      have hvh := mul_le_mul_of_nonneg_right hh hv
      have hwe := mul_le_mul_of_nonneg_left hw' hhp.le
      linarith only [path, hδ, hε, hv', hvh, hwe, hdiv, hcap]
    · have h1 : 1 ≤ v := Real.one_le_rpow (le_of_not_ge h) (by norm_num)
      have h2 := one_le_mul_of_one_le_of_one_le hh h1
      linarith only [h2]
  have hpow : cStar ≤ R ^ ((4 : ℝ) / 5) * z := by
    have hp := Real.rpow_le_rpow (by norm_num) ht (show 0 ≤ (8 : ℝ) / 5 by norm_num)
    rw [Real.mul_rpow hhp.le hv] at hp
    dsimp [H, v] at hp
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hz.le,
      show (1 : ℝ) / 2 * (8 / 5) = 4 / 5 by norm_num,
      show (5 : ℝ) / 8 * (8 / 5) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  calc
    _ ≤ (R ^ ((4 : ℝ) / 5) * z) * R ^ (-(4 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = z := by
      rw [mul_comm _ z, mul_assoc, ← Real.rpow_add hr]
      norm_num

namespace Protocol

section Defs

variable {ι : Type*} [LinearOrder ι] {T : ι → Type*} {Msg : Type*} (P : Protocol ι T Msg)

theorem attackOut_eq (i : ι) (S : Finset ι) (d : ℕ) (A : ℕ → (∀ i, T i) → Prop)
    [∀ s ω, Decidable (A s ω)] :
    P.attackOut i S d A = fun ω => P.outH i ω + ∑ s ∈ range P.r,
      if A s ω then P.outS i S (s + 1 - d) ω - P.outH i ω else 0 := by
  funext ω
  unfold attackOut
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr

omit [LinearOrder ι] in
/-- A threshold event of round `s + 1` is decided by the coalition when the weights are. -/
theorem thrEvent_indist {i : ι}
    {w : ℕ → (∀ i, T i) → ℝ} (hobs : ∀ s, Obs P.same i (s + 1) (w s)) (N U : ℕ) :
    ∀ s, s < P.r → ∀ ω ω', Indist P.same i (s + 1) ω ω' →
      (thrEvent w N U s ω ↔ thrEvent w N U s ω') := by
  intro s _ ω ω' hind
  exact thrEvent_congr fun j hj => hobs j ω ω' ⟨hind.1, P.same_mono (by omega) hind.2⟩

end Defs

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
  {Msg : Type*} (P : Protocol ι T Msg)

/-- The fallback outputs of a protocol with designated party `i₀`.  No security assumption
enters. -/
noncomputable def fallback (i₀ : ι) : Fallback ι T where
  r := P.r
  same := P.same
  same_mono := fun hst hsame => P.same_mono hst hsame
  same_zero := fun _ _ => rfl
  D := P.D
  D_bit := by
    intro S t ω
    unfold D
    split_ifs with hS
    · exact P.outS_bit (S.min' hS) S t ω
    · exact Or.inl rfl
  D_local := by
    intro S t ω ω' hS ht
    unfold D
    split_ifs with hne
    · exact P.outS_local (S.min' hne) (Finset.min'_mem S hne) hS ht
    · rfl
  b := P.outH i₀
  b_bit := P.outH_bit i₀

/-- Mean output of the honest party `i` under the randomized threshold deviation with the
stopping weights `w`.  The coalition of all other parties draws `U` uniformly from
`{0, ..., N - 1}` and stops in the first round in which the accumulated weight reaches
`(U + 1) / N`; from then on the parties outside `S` are silent, with offset `d` as in
`attackOut`. -/
noncomputable def thrMean (i : ι) (S : Finset ι) (d : ℕ) (w : ℕ → (∀ i, T i) → ℝ)
    (N : ℕ) : ℝ :=
  (∑ U ∈ range N, E (P.attackOut i S d (thrEvent w N U))) / N

/-- For weights on the grid `1 / N` the threshold deviation shifts the mean output by the
weighted sum of the output changes. -/
theorem thrMean_eq (i : ι) (S : Finset ι) (d : ℕ) {w : ℕ → (∀ i, T i) → ℝ} {N : ℕ}
    (hN : 0 < N) (hw0 : ∀ s ω, 0 ≤ w s ω) (hw1 : ∀ ω, ∑ s ∈ range P.r, w s ω ≤ 1)
    (hgrid : ∀ s ω, Grid N (w s ω)) :
    P.thrMean i S d w N = E (P.outH i)
      + E (fun ω => ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * w s ω) := by
  classical
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlayer := thr_layer P.r hN (fun s ω => P.outS i S (s + 1 - d) ω - P.outH i ω) w
    hw0 hw1 hgrid
  have hU : ∀ U ∈ range N, E (P.attackOut i S d (thrEvent w N U)) = E (P.outH i)
      + E (fun ω => ∑ s ∈ range P.r,
        if thrEvent w N U s ω then P.outS i S (s + 1 - d) ω - P.outH i ω else 0) := by
    intro U _
    rw [P.attackOut_eq i S d (thrEvent w N U), E_add]
  have hcancel : (N : ℝ) * E (P.outH i) / N = E (P.outH i) := by
    field_simp
  unfold thrMean
  rw [Finset.sum_congr rfl hU, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_div, hlayer, hcancel]

/-- Each threshold deviation is an average of executions against the interactive rushing
fail-stop strategy `FailStop.attack`. -/
theorem thrMean_eq_attack (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ) (hd : d ≤ 1)
    {w : ℕ → (∀ i, T i) → ℝ} (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hobs : ∀ s, Obs P.same i (s + 1) (w s)) (N : ℕ) :
    P.thrMean i S d w N
      = (∑ U ∈ range N, E ((FailStop.attack P i S d (thrEvent w N U)).outR P i)) / N := by
  unfold thrMean
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  refine E_congr fun ω => ?_
  exact (FailStop.attack_outR P i S hi d hd (thrEvent w N U) (P.thrEvent_indist hobs N U)
    (thrEvent_excl hw0 N U) ω).symm

/-- **Security against the listed threshold deviations.**  Bias `e` and disagreement `δ`
in the honest execution, bias `e` under the two threshold deviations of every experiment of
`L` with thresholds on the grid `1 / N`, and disagreement `δ` under the fixed-round crashes
of the experiments of `L`. -/
structure ThrSecure (e δ : ℝ) (N : ℕ) (L : List (Exp ι T)) : Prop where
  hon : ∀ i, |E (P.outH i) - 1 / 2| ≤ e
  agreeH : ∀ i j, E (fun ω => |P.outH i ω - P.outH j ω|) ≤ δ
  bias : ∀ x ∈ L, |P.thrMean x.i x.S x.d (posPart x.g) N - 1 / 2| ≤ e
    ∧ |P.thrMean x.i x.S x.d (negPart x.g) N - 1 / 2| ≤ e
  agree : ∀ x ∈ L, ∀ t, t ≤ P.r → ∀ j ∈ x.S,
    E (fun ω => |P.outS x.i x.S t ω - P.outS j x.S t ω|) ≤ δ

/-- The experiments of the efficient adversary for the blocks `b`: inclusion probability
`a / v`, cap `H` and rounded power `q`. -/
noncomputable def effExps {m : ℕ} (b : Blocks ι m) (q : ℝ → ℝ) (a v H : ℕ) :
    List (Exp ι T) :=
  (P.fallback b.x).pathExps q ((a : ℝ) / v) (H : ℝ) b.x b.y b.z b.X b.Y

variable {P} {e δ : ℝ}

/-! ### The new hypothesis follows from the earlier security notions -/

/-- The mean output under a threshold deviation with coalition-computable weights has bias
at most `e` for a protocol that is secure against all observable stop rules. -/
theorem Secure.thrMean_le (h : P.Secure e δ) {N : ℕ} (hN : 0 < N) (i : ι) (S : Finset ι)
    (hi : i ∈ S) (d : ℕ) (hd : d ≤ 1) {w : ℕ → (∀ i, T i) → ℝ} (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hobs : ∀ s, Obs P.same i (s + 1) (w s)) : |P.thrMean i S d w N - 1 / 2| ≤ e := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hU : ∀ U ∈ range N, |E (P.attackOut i S d (thrEvent w N U)) - 1 / 2| ≤ e :=
    fun U _ => h.bias i S hi d hd (thrEvent w N U) (P.thrEvent_indist hobs N U)
      (thrEvent_excl hw0 N U)
  have hcancel : (N : ℝ) * (1 / 2) / N = 1 / 2 := by
    field_simp
  have e1 : P.thrMean i S d w N - 1 / 2
      = (∑ U ∈ range N, (E (P.attackOut i S d (thrEvent w N U)) - 1 / 2)) / N := by
    unfold thrMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      hcancel]
  rw [e1, abs_div, abs_of_pos hN', div_le_iff₀ hN']
  calc |∑ U ∈ range N, (E (P.attackOut i S d (thrEvent w N U)) - 1 / 2)|
      ≤ ∑ U ∈ range N, |E (P.attackOut i S d (thrEvent w N U)) - 1 / 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ range N, e := Finset.sum_le_sum hU
    _ = e * N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Security against all observable stop rules implies security against the threshold
deviations of any list of sound experiments. -/
theorem Secure.thrSecure (h : P.Secure e δ) (i₀ : ι) {N : ℕ} (hN : 0 < N)
    {L : List (Exp ι T)} (hsound : ∀ x ∈ L, x.Sound (P.fallback i₀)) :
    P.ThrSecure e δ N L where
  hon := h.bias_hon
  agreeH := h.agree_hon
  bias := by
    intro x hx
    have hs := hsound x hx
    have hobs : ∀ s, Obs P.same x.i (s + 1) (x.g s) := fun s => hs.obs s
    refine ⟨h.thrMean_le hN x.i x.S hs.mem x.d hs.off (posPart_nonneg x.g) ?_,
      h.thrMean_le hN x.i x.S hs.mem x.d hs.off (negPart_nonneg x.g) ?_⟩
    · intro s ω ω' hind
      show max (x.g s ω) 0 = max (x.g s ω') 0
      rw [hobs s ω ω' hind]
    · intro s ω ω' hind
      show max (-x.g s ω) 0 = max (-x.g s ω') 0
      rw [hobs s ω ω' hind]
  agree := fun x hx t ht j hj => h.agree x.S t ht x.i (hsound x hx).mem j hj

/-- Security against all static rushing fail-stop adversaries implies security against the
threshold deviations of any list of sound experiments. -/
theorem FailStopSecure.thrSecure (h : P.FailStopSecure e δ) (i₀ : ι) {N : ℕ} (hN : 0 < N)
    {L : List (Exp ι T)} (hsound : ∀ x ∈ L, x.Sound (P.fallback i₀)) :
    P.ThrSecure e δ N L :=
  h.secure.thrSecure i₀ hN hsound

/-! ### The correlation bound from the listed deviations -/

/-- A signed test of the list changes the mean output of its honest party by at most
`4e`. -/
theorem ThrSecure.signed_le {N : ℕ} {L : List (Exp ι T)} (h : P.ThrSecure e δ N L)
    (hN : 0 < N) {x : Exp ι T} (hx : x ∈ L) (hwf : x.WF P.r N) :
    |E (fun ω => ∑ s ∈ range P.r,
        (P.outS x.i x.S (s + 1 - x.d) ω - P.outH x.i ω) * x.g s ω)| ≤ 4 * e := by
  obtain ⟨hp, hn⟩ := h.bias x hx
  have hh := abs_le.mp (h.hon x.i)
  rw [P.thrMean_eq x.i x.S x.d hN (posPart_nonneg x.g)
    (fun ω => (sum_posPart_le x.g P.r ω).trans (hwf.mass ω))
    (fun s ω => (hwf.grid s ω).pos_part)] at hp
  rw [P.thrMean_eq x.i x.S x.d hN (negPart_nonneg x.g)
    (fun ω => (sum_negPart_le x.g P.r ω).trans (hwf.mass ω))
    (fun s ω => (hwf.grid s ω).neg.pos_part)] at hn
  have hp' := abs_le.mp hp
  have hn' := abs_le.mp hn
  have e1 : (fun ω => ∑ s ∈ range P.r,
        (P.outS x.i x.S (s + 1 - x.d) ω - P.outH x.i ω) * x.g s ω)
      = fun ω => (∑ s ∈ range P.r,
            (P.outS x.i x.S (s + 1 - x.d) ω - P.outH x.i ω) * posPart x.g s ω)
          - ∑ s ∈ range P.r,
            (P.outS x.i x.S (s + 1 - x.d) ω - P.outH x.i ω) * negPart x.g s ω := by
    funext ω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub, posPart_sub_negPart]
  rw [e1, E_sub, abs_le]
  constructor <;> linarith [hp'.1, hp'.2, hn'.1, hn'.2, hh.1, hh.2]

/-- **Lemma `observable` for a listed experiment**, with `ε = 4e + (r + 1)δ`, from the
bias of its two threshold deviations and the listed agreement bounds. -/
theorem ThrSecure.corr_le {N : ℕ} {L : List (Exp ι T)} (h : P.ThrSecure e δ N L)
    (hN : 0 < N) (i₀ : ι) {x : Exp ι T} (hx : x ∈ L) (hwf : x.WF P.r N)
    (hmem : x.i ∈ x.S) : (P.fallback i₀).Good (4 * e + (P.r + 1) * δ) x := by
  have hne : x.S.Nonempty := ⟨x.i, hmem⟩
  have hsum := hwf.mass
  have hg1 : ∀ s ∈ range P.r, ∀ ω, |x.g s ω| ≤ 1 := fun s hs ω =>
    (Finset.single_le_sum (f := fun s => |x.g s ω|) (fun _ _ => abs_nonneg _) hs).trans
      (hsum ω)
  have hA := h.signed_le hN hx hwf
  have hB : |E (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.outH x.i ω) * x.g s ω)| ≤ δ := by
    refine (abs_E_le _).trans ((E_mono fun ω => ?_).trans (h.agreeH i₀ x.i))
    rw [← Finset.mul_sum, abs_mul]
    calc |P.outH i₀ ω - P.outH x.i ω| * |∑ s ∈ range P.r, x.g s ω|
        ≤ |P.outH i₀ ω - P.outH x.i ω| * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (hsum ω)) (abs_nonneg _)
      _ = |P.outH i₀ ω - P.outH x.i ω| := mul_one _
  have hC : |E (fun ω => ∑ s ∈ range P.r,
      (P.outS x.i x.S (s + 1 - x.d) ω - P.outS (x.S.min' hne) x.S (s + 1 - x.d) ω)
        * x.g s ω)| ≤ P.r * δ := by
    have hpt : ∀ ω, |∑ s ∈ range P.r,
        (P.outS x.i x.S (s + 1 - x.d) ω - P.outS (x.S.min' hne) x.S (s + 1 - x.d) ω)
          * x.g s ω|
        ≤ ∑ s ∈ range P.r,
          |P.outS x.i x.S (s + 1 - x.d) ω
            - P.outS (x.S.min' hne) x.S (s + 1 - x.d) ω| := by
      intro ω
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg1 s hs ω)
    refine (abs_E_le _).trans ((E_mono hpt).trans ?_)
    rw [E_sum]
    calc ∑ s ∈ range P.r, E (fun ω =>
          |P.outS x.i x.S (s + 1 - x.d) ω - P.outS (x.S.min' hne) x.S (s + 1 - x.d) ω|)
        ≤ ∑ _s ∈ range P.r, δ :=
          Finset.sum_le_sum fun s hs =>
            h.agree x hx (s + 1 - x.d) (by have := Finset.mem_range.mp hs; omega)
              (x.S.min' hne) (Finset.min'_mem x.S hne)
      _ = P.r * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.D x.S (s + 1 - x.d) ω) * x.g s ω)
      = fun ω => (∑ s ∈ range P.r, (P.outH i₀ ω - P.outH x.i ω) * x.g s ω)
          - (∑ s ∈ range P.r, (P.outS x.i x.S (s + 1 - x.d) ω - P.outH x.i ω) * x.g s ω)
          + ∑ s ∈ range P.r,
            (P.outS x.i x.S (s + 1 - x.d) ω - P.outS (x.S.min' hne) x.S (s + 1 - x.d) ω)
              * x.g s ω := by
    funext ω
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [P.D_eq hne]
    ring
  show |E (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.D x.S (s + 1 - x.d) ω) * x.g s ω)|
    ≤ 4 * e + (P.r + 1) * δ
  rw [e1, E_add, E_sub]
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hC' := abs_le.mp hC
  rw [abs_le]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]

theorem ThrSecure.e_nonneg {N : ℕ} {L : List (Exp ι T)} (h : P.ThrSecure e δ N L) (i : ι) :
    0 ≤ e :=
  (abs_nonneg _).trans (h.hon i)

theorem ThrSecure.delta_nonneg {N : ℕ} {L : List (Exp ι T)} (h : P.ThrSecure e δ N L)
    (i : ι) : 0 ≤ δ :=
  (E_nonneg fun _ => abs_nonneg _).trans (h.agreeH i i)

/-! ### The list of the efficient adversary -/

theorem effExps_sound {m : ℕ} (b : Blocks ι m) (q : ℝ → ℝ) (a v H : ℕ) :
    ∀ x ∈ P.effExps b q a v H, x.Sound (P.fallback b.x) :=
  (P.fallback b.x).pathExps_sound q ((a : ℝ) / v) (H : ℝ) b

theorem effExps_wf {m : ℕ} (b : Blocks ι m) {q : ℝ → ℝ} {a v H Nq : ℕ} (hv : 0 < v)
    (hav : a ≤ v) (hH : 0 < H) (hq1 : ∀ u : ℝ, |u| ≤ 1 → |q u| ≤ 1) (hNq : 0 < Nq)
    (hqg : ∀ u, Grid Nq (q u)) :
    ∀ x ∈ P.effExps b q a v H, x.WF P.r (effGrid m v H Nq) :=
  (P.fallback b.x).pathExps_wf a hv hav hH hq1 hNq hqg b.x b.y b.z b.X b.Y b.lenX b.lenY

/-- The list of the efficient adversary has `2 + 2 ^ (m + 1) * (2 + m * (r + 1))`
experiments. -/
theorem length_effExps {m : ℕ} (b : Blocks ι m) (q : ℝ → ℝ) (a v H : ℕ) :
    (P.effExps b q a v H).length = 2 + 2 ^ (m + 1) * (2 + m * (P.r + 1)) :=
  (P.fallback b.x).length_pathExps q ((a : ℝ) / v) (H : ℝ) b.x b.y b.z b.X b.Y b.lenX b.lenY

/-- The test of round `s + 1` reads at most `2 ^ (m + 1) * (s + 2)` continuation outputs. -/
theorem effExps_queries {m : ℕ} (b : Blocks ι m) (q : ℝ → ℝ) (a v H : ℕ) :
    ∀ x ∈ P.effExps b q a v H, ∀ s, (x.Q s).length ≤ 2 ^ (m + 1) * (s + 2) :=
  (P.fallback b.x).pathExps_queries q ((a : ℝ) / v) (H : ℝ) b.x b.y b.z b.X b.Y b.lenX b.lenY

/-- The tests of the list are computable by their coalitions. -/
theorem effExps_obs {m : ℕ} (b : Blocks ι m) (q : ℝ → ℝ) (a v H : ℕ) :
    ∀ x ∈ P.effExps b q a v H, ∀ s, Obs P.same x.i (s + 1) (x.g s) :=
  fun x hx s => (effExps_sound b q a v H x hx).obs s

/-- Security against all static rushing fail-stop adversaries implies security against the
list of the efficient adversary, for every grid. -/
theorem FailStopSecure.effSecure (h : P.FailStopSecure e δ) {m : ℕ} (b : Blocks ι m)
    (q : ℝ → ℝ) (a v H : ℕ) {N : ℕ} (hN : 0 < N) :
    P.ThrSecure e δ N (P.effExps b q a v H) :=
  h.thrSecure b.x hN (effExps_sound b q a v H)

variable [∀ i, Nonempty (T i)]

/-- **Capped-product inequality from the listed threshold deviations.**  With `ρ = a / v`,
a natural cap `H`, a rounded power `q` within `η` of `phi p` on the grid `1 / Nq`,
`ε = 4e + (r + 1)δ` and `W = Wbound p ρ C (ε + η / 2) m`,
`1/4 ≤ 5ε + δ + 2H(ε + W^(1/p)) + 2 r W^(1/p) / H`. -/
theorem ThrSecure.capped {m : ℕ} (b : Blocks ι m) {q : ℝ → ℝ} {a v H Nq : ℕ}
    (h : P.ThrSecure e δ (effGrid m v H Nq) (P.effExps b q a v H)) (hr : 1 ≤ P.r)
    {p C η : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hsc : ScalarIneq p C) (hv : 0 < v)
    (hav : a < v) (hH : 0 < H) (hNq : 0 < Nq) (hq : Approx p η q)
    (hqg : ∀ u, Grid Nq (q u)) :
    1 / 4 ≤ 5 * (4 * e + (P.r + 1) * δ) + δ
      + 2 * H * (4 * e + (P.r + 1) * δ
        + Wbound p ((a : ℝ) / v) C (4 * e + (P.r + 1) * δ + η / 2) m ^ (1 / p))
      + 2 * P.r * Wbound p ((a : ℝ) / v) C (4 * e + (P.r + 1) * δ + η / 2) m ^ (1 / p)
        / H := by
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hρ0 : 0 ≤ (a : ℝ) / v := div_nonneg (Nat.cast_nonneg a) hv'.le
  have hρ1 : (a : ℝ) / v < 1 := (div_lt_one hv').mpr (Nat.cast_lt.mpr hav)
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hN := effGrid_pos (m := m) hv hH hNq
  have he0 := h.e_nonneg b.x
  have hδ0 := h.delta_nonneg b.x
  have hrδ : (0 : ℝ) ≤ (P.r + 1) * δ := by positivity
  have hbias : |E (P.fallback b.x).b - 1 / 2| ≤ 4 * e + (P.r + 1) * δ := by
    have h1 : |E (P.outH b.x) - 1 / 2| ≤ e := h.hon b.x
    have h2 : |E (P.fallback b.x).b - 1 / 2| ≤ e := h1
    linarith
  have hterm : ∀ S ∈ cube {b.x} b.X,
      E (fun ω => |(P.fallback b.x).b ω - (P.fallback b.x).D S (P.fallback b.x).r ω|)
        ≤ δ := by
    intro S hS
    have hne : S.Nonempty := ⟨b.x, subset_of_mem_cube hS (Finset.mem_singleton_self b.x)⟩
    have e1 : (fun ω => |P.outH b.x ω - P.D S P.r ω|)
        = fun ω => |P.outH b.x ω - P.outH (S.min' hne) ω| := by
      funext ω
      rw [P.D_eq hne, P.outS_r]
    show E (fun ω => |P.outH b.x ω - P.D S P.r ω|) ≤ δ
    rw [e1]
    exact h.agreeH b.x (S.min' hne)
  have hexp : ∀ x ∈ (P.fallback b.x).pathExps q ((a : ℝ) / v) (H : ℝ) b.x b.y b.z b.X b.Y,
      (P.fallback b.x).Good (4 * e + (P.r + 1) * δ) x := fun x hx =>
    h.corr_le hN b.x hx (effExps_wf b hv hav.le hH hq.le_one hNq hqg x hx)
      (effExps_sound b q a v H x hx).mem
  exact (P.fallback b.x).capped_r hp hρ0 hρ1 hC hsc hq hr hH' b.x b.y b.z b.X b.Y m b.lenX
    b.lenY b.xz b.yz b.xy b.zx b.zy b.yx b.xy' b.disj hbias hterm hexp

/-- **Lemma `paths` from the listed threshold deviations**, with explicit constants.  The
cap is the natural number `⌊√r⌋ + 1`.  If the contraction factor is below one,
`(64 √r)^(-p) ≤ a^m + K (4e + (r + 1)δ + η / 2)` with `K = max 1 (2pρ/(1 - a))`. -/
theorem ThrSecure.paths_bound {m : ℕ} (b : Blocks ι m) {q : ℝ → ℝ} {a v Nq : ℕ}
    (h : P.ThrSecure e δ (effGrid m v (Nat.sqrt P.r + 1) Nq)
      (P.effExps b q a v (Nat.sqrt P.r + 1))) (hr : 1 ≤ P.r)
    {p C η : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hsc : ScalarIneq p C) (hv : 0 < v)
    (hav : a < v) (hNq : 0 < Nq) (hq : Approx p η q) (hqg : ∀ u, Grid Nq (q u))
    (ha1 : contr p ((a : ℝ) / v) C < 1) :
    (64 * Real.sqrt P.r) ^ (-p) ≤
      contr p ((a : ℝ) / v) C ^ m
        + max 1 (2 * p * ((a : ℝ) / v) / (1 - contr p ((a : ℝ) / v) C))
          * (4 * e + (P.r + 1) * δ + η / 2) := by
  have hp0 : 0 < p := lt_trans one_pos hp
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hρ0 : 0 ≤ (a : ℝ) / v := div_nonneg (Nat.cast_nonneg a) hv'.le
  have hρ1 : (a : ℝ) / v < 1 := (div_lt_one hv').mpr (Nat.cast_lt.mpr hav)
  have he0 := h.e_nonneg b.x
  have hδ0 := h.delta_nonneg b.x
  have hη : 0 ≤ η := (abs_nonneg _).trans (hq.close 0 (by norm_num))
  have hrδ : (0 : ℝ) ≤ P.r * δ := by positivity
  have key := h.capped b hr hp hC hsc hv hav (Nat.succ_pos _) hNq hq hqg
  have hcast : ((Nat.sqrt P.r + 1 : ℕ) : ℝ) = (Nat.sqrt P.r : ℝ) + 1 := Nat.cast_succ _
  rw [hcast] at key
  have hlo : Real.sqrt P.r < (Nat.sqrt P.r : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hhi : (Nat.sqrt P.r : ℝ) ≤ Real.sqrt P.r := Real.nat_sqrt_le_real_sqrt
  have hr1 : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  have hs1 : 1 ≤ Real.sqrt P.r := by
    rw [Real.one_le_sqrt]
    exact hr1
  have hss : (P.r : ℝ) = Real.sqrt P.r * Real.sqrt P.r :=
    (Real.mul_self_sqrt (by linarith)).symm
  generalize Real.sqrt P.r = s at hlo hhi hs1 hss ⊢
  have hH2 : (Nat.sqrt P.r : ℝ) + 1 ≤ 2 * s := by linarith
  generalize (Nat.sqrt P.r : ℝ) + 1 = Hc at key hlo hH2
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hsH : s ≤ Hc := hlo.le
  have hHc0 : 0 < Hc := lt_of_lt_of_le hs0 hsH
  have h64 : 0 < 64 * s := by positivity
  generalize hρ : (a : ℝ) / v = ρ at key hρ0 hρ1 ha1 ⊢
  have ha0 : 0 < contr p ρ C := by
    unfold contr
    have h1 : 0 < (1 - ρ) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have h2 : 0 ≤ C * ρ ^ p := mul_nonneg hC (Real.rpow_nonneg hρ0 p)
    linarith
  have hε : 0 ≤ 4 * e + (P.r + 1) * δ := by linarith
  have hδε : δ ≤ 4 * e + (P.r + 1) * δ := by linarith
  generalize hεdef : 4 * e + ((P.r : ℝ) + 1) * δ = ε at key hε hδε ⊢
  have hε' : 0 ≤ ε + η / 2 := by linarith
  have hεε' : ε ≤ ε + η / 2 := by linarith
  generalize hε'def : ε + η / 2 = ε' at key hε' hεε' ⊢
  have hK1 : 1 ≤ max 1 (2 * p * ρ / (1 - contr p ρ C)) := le_max_left _ _
  generalize hKdef : max 1 (2 * p * ρ / (1 - contr p ρ C)) = K at hK1 ⊢
  have hWpos : 0 < Wbound p ρ C ε' m := Wbound_pos hp0.le hρ0 hρ1 hC hε' m
  have hWle : Wbound p ρ C ε' m ≤ contr p ρ C ^ m + K * ε' := by
    rw [← hKdef]
    exact Wbound_le hp0.le hρ0 hε' ha0.le ha1 m
  have hε'W : ε' ≤ contr p ρ C ^ m + K * ε' := by
    have h1 : 0 < contr p ρ C ^ m := pow_pos ha0 m
    have h2 : ε' ≤ K * ε' := le_mul_of_one_le_left hε' hK1
    linarith
  generalize hWdef : Wbound p ρ C ε' m = W at key hWpos hWle
  generalize hWhatdef : contr p ρ C ^ m + K * ε' = What at hWle hε'W ⊢
  have hWhat0 : 0 < What := lt_of_lt_of_le hWpos hWle
  rcases le_or_gt What 1 with hle | hgt
  · have hV0 : 0 ≤ What ^ (1 / p) := Real.rpow_nonneg hWhat0.le _
    have hWV : W ^ (1 / p) ≤ What ^ (1 / p) :=
      Real.rpow_le_rpow hWpos.le hWle (by positivity)
    have hWhatV : What ≤ What ^ (1 / p) := by
      have := Real.rpow_le_rpow_of_exponent_ge hWhat0 hle
        (show (1 : ℝ) / p ≤ 1 by rw [div_le_one hp0]; exact hp.le)
      rwa [Real.rpow_one] at this
    have hW'0 : 0 ≤ W ^ (1 / p) := Real.rpow_nonneg hWpos.le _
    have hVp : (What ^ (1 / p)) ^ p = What := by
      rw [← Real.rpow_mul hWhat0.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    generalize What ^ (1 / p) = V at hV0 hWV hWhatV hVp
    generalize W ^ (1 / p) = W' at key hWV hW'0
    have hεV : ε ≤ V := (hεε'.trans hε'W).trans hWhatV
    have hδV : δ ≤ V := hδε.trans hεV
    have e1 : 2 * (P.r : ℝ) * W' / Hc ≤ 2 * s * W' := by
      rw [div_le_iff₀ hHc0, hss]
      nlinarith [mul_nonneg (mul_nonneg hs0.le hW'0) (sub_nonneg.mpr hsH)]
    have a1 : 2 * Hc * (ε + W') ≤ 2 * (2 * s) * (V + V) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH2 (by norm_num)) (add_le_add hεV hWV)
        (add_nonneg hε hW'0) (by positivity)
    have a2 : 2 * s * W' ≤ 2 * s * V := mul_le_mul_of_nonneg_left hWV (by positivity)
    have a3 : V ≤ s * V := le_mul_of_one_le_left hV0 hs1
    have h16 : 1 / 4 ≤ 16 * (s * V) := by linarith
    have hlow : (64 * s)⁻¹ ≤ V := by
      rw [inv_le_iff_one_le_mul₀ h64]
      linarith
    calc (64 * s) ^ (-p) = ((64 * s)⁻¹) ^ p := by
          rw [Real.rpow_neg h64.le, Real.inv_rpow h64.le]
      _ ≤ V ^ p := Real.rpow_le_rpow (inv_nonneg.mpr h64.le) hlow hp0.le
      _ = What := hVp
  · have h1 : (64 * s) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    linarith

/-- **The explicit finite rate from the listed threshold deviations.**  Exponent `8/5`,
inclusion probability `2/5`, constant `31/25`, cap `⌊√r⌋ + 1`, and the power rounded down
to the grid `1 / Nq`. -/
theorem ThrSecure.explicitRate {m : ℕ} (b : Blocks ι m) {Nq : ℕ} (hNq : 0 < Nq)
    (h : P.ThrSecure e δ (effGrid m 5 (Nat.sqrt P.r + 1) Nq)
      (P.effExps b (qfloor (8 / 5) Nq) 2 5 (Nat.sqrt P.r + 1))) (hr : 1 ≤ P.r)
    (hd : δ ≤ 1 / 8) :
    cStar * (P.r : ℝ) ^ (-(4 : ℝ) / 5)
      ≤ aStar ^ m + 8 * (4 * e + (P.r + 1) * δ + 1 / (2 * Nq)) := by
  have hR : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  have he0 := h.e_nonneg b.x
  have hδ0 := h.delta_nonneg b.x
  have hNq' : (0 : ℝ) < Nq := Nat.cast_pos.mpr hNq
  have key := h.capped b hr (p := 8 / 5) (C := 31 / 25) (η := 1 / Nq) (by norm_num)
    (by norm_num) Roots.scalar (by norm_num) (by norm_num) (Nat.succ_pos _) hNq
    (approx_qfloor (by norm_num) hNq) (grid_qfloor _ _)
  have hρ : ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 / 5 := by norm_num
  have hη : (1 : ℝ) / Nq / 2 = 1 / (2 * Nq) := by
    rw [div_div, mul_comm]
  rw [hρ, hη] at key
  have hrδ : (0 : ℝ) ≤ P.r * δ := by positivity
  have hε : 0 ≤ 4 * e + ((P.r : ℝ) + 1) * δ := by linarith
  have hε' : 0 ≤ 4 * e + ((P.r : ℝ) + 1) * δ + 1 / (2 * Nq) := by positivity
  have hlo : Real.sqrt P.r < (Nat.sqrt P.r : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hhi : (Nat.sqrt P.r : ℝ) ≤ Real.sqrt P.r := Real.nat_sqrt_le_real_sqrt
  have hs1 : 1 ≤ Real.sqrt P.r := by
    rw [Real.one_le_sqrt]
    exact hR
  have hcast : ((Nat.sqrt P.r + 1 : ℕ) : ℝ) = (Nat.sqrt P.r : ℝ) + 1 := Nat.cast_succ _
  have hH1 : (P.r : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Nat.sqrt P.r + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow, hcast]
    exact hlo.le
  have hH2 : ((Nat.sqrt P.r + 1 : ℕ) : ℝ) ≤ 2 * (P.r : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, hcast]
    linarith
  have hgeo := geometric hε' m
  refine fromCapNat hR hd hε ?_ ?_ hgeo hH1 hH2 key
  · have h1 : 0 ≤ aStar ^ m := pow_nonneg contraction.1 m
    have h2 : (0 : ℝ) ≤ 1 / (2 * Nq) := by positivity
    linarith
  · exact Wbound_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε' m

end Protocol

/-- **The explicit finite rate for `n` parties from the listed threshold deviations**, with
the layout of `Coin13.Family`. -/
theorem effRate {n m : ℕ} (fits : 2 * m + 3 ≤ n) {T : Fin n → Type*} [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] {Msg : Type*} (P : Protocol (Fin n) T Msg) (hr : 1 ≤ P.r)
    {e δ : ℝ} {Nq : ℕ} (hNq : 0 < Nq)
    (secure : P.ThrSecure e δ (effGrid m 5 (Nat.sqrt P.r + 1) Nq)
      (P.effExps (layout fits) (qfloor (8 / 5) Nq) 2 5 (Nat.sqrt P.r + 1)))
    (hd : δ ≤ 1 / 8) :
    cStar * (P.r : ℝ) ^ (-(4 : ℝ) / 5)
      ≤ aStar ^ m + 8 * (4 * e + ((P.r : ℝ) + 1) * δ + 1 / (2 * Nq)) :=
  secure.explicitRate (layout fits) hNq hr hd

end Coin13
