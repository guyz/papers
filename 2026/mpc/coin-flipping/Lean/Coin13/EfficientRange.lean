module
public import Coin13.EfficientProtocol
public import Coin13.Operational

@[expose] public section

/-!
# Asymptotic ranges from the listed threshold deviations

The two asymptotic consequences of the paper, with security against all stop rules replaced
by `Protocol.ThrSecure` for the explicit list `Protocol.effExps`.

* `Efficient.logarithmic`: for every `α > 2` there are a rational exponent `p ∈ (1, 2)`, a
  gain `η > 0` and a constant `c > 0` such that every `n`-party protocol with `r^α ≤ 2^n`
  rounds satisfies `c r^(-1 + η) ≤ 4e + (r + 1)δ + 1 / (2 Nq)`.  The list uses inclusion
  probability `1/2`, the cap `⌊√r⌋ + 1` and the power `phi p` rounded down to the grid
  `1 / Nq`.  The exponent is rational (`choose_rat`), so `qfloor_ratExp` evaluates the
  rounded power by integer comparisons.
* `Efficient.exponential`: on the round sequence of the paper, a protocol family with bias
  `F n / r + η n` against the listed deviations forces `F n ≥ (cStar / 128) 2^(2n/35)`,
  provided `r (4η + (r + 1)δ + 1 / (2 Nq)) → 0`.

`Efficient.hasProtocol_of_failStop` shows that the hypothesis of `Efficient.exponential` is
implied by the hypothesis of `Operational.exponential`.
-/

namespace Coin13.Efficient
open Filter Topology Prefactor

/-- Two blocks of `(n - 3) / 2` optional parties and three fixed parties fit in `n ≥ 3`. -/
theorem half_fits {n : ℕ} (hn : 3 ≤ n) : 2 * ((n - 3) / 2) + 3 ≤ n := by omega

/-- The exponent of the logarithmic range can be taken rational. -/
theorem choose_rat {α : ℝ} (hα : 2 < α) :
    ∃ p : ℚ, 1 < (p : ℝ) ∧ (p : ℝ) < 2 ∧ LogRange.a p < (2 : ℝ) ^ (-2 / α) := by
  obtain ⟨p, hp, hp', ha⟩ := LogRange.choose hα
  have hc : Continuous LogRange.a := by
    unfold LogRange.a contr
    apply Continuous.add
    · exact Real.continuous_const_rpow (by norm_num)
    · exact ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
        (continuous_const.sub continuous_id)).mul
        (Real.continuous_const_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0))
  have ho : IsOpen {x : ℝ | 1 < x ∧ x < 2 ∧ LogRange.a x < (2 : ℝ) ^ (-2 / α)} :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt hc continuous_const))
  exact Rat.denseRange_cast.exists_mem_open ho ⟨p, hp, hp', ha⟩

/-- The logarithmic range for a fixed exponent `p ∈ (1, 2)` whose contraction factor at
inclusion probability `1/2` is below `2^(-2/α)`. -/
theorem logarithmic_of_exponent {α p : ℝ} (hα : 2 < α) (hp : 1 < p) (hp' : p < 2)
    (ha : LogRange.a p < (2 : ℝ) ^ (-2 / α)) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (n : ℕ) (hn : 3 ≤ n), R ^ α ≤ (2 : ℝ) ^ n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r : ℝ) = R →
        ∀ (e δ : ℝ) (Nq : ℕ), 0 < Nq →
          P.ThrSecure e δ (effGrid ((n - 3) / 2) 2 (Nat.sqrt P.r + 1) Nq)
            (P.effExps (layout (half_fits hn)) (qfloor p Nq) 1 2 (Nat.sqrt P.r + 1)) →
          c * R ^ (-1 + η) ≤ 4 * e + (R + 1) * δ + 1 / (2 * Nq) := by
  have hα0 : 0 < α := by linarith
  have ha0 : 0 ≤ LogRange.a p := by
    unfold LogRange.a contr
    have : 0 < 1 - (1 : ℝ) / 2 := by norm_num
    positivity
  have ha1 : LogRange.a p < 1 := ha.trans
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hα0))
  let K := max 1 (2 * p * (1 / 2) / (1 - LogRange.a p))
  let H := (64 : ℝ) ^ (-p)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hH : 0 < H := by dsimp [H]; positivity
  have hη : 0 < 1 - p / 2 := by linarith
  refine ⟨1 - p / 2, H / (2 * K), hη, by positivity, ?_⟩
  have hb := (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (8 / H))
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with R hbig hR
  intro n hn hnr T inst ne Msg P hr e δ Nq hNq hs
  have hR0 : 0 < R := by linarith
  have hpR : 1 ≤ P.r := by exact_mod_cast (hR.trans_eq hr.symm)
  have hρ : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hNqe : (1 : ℝ) / Nq / 2 = 1 / (2 * Nq) := by rw [div_div, mul_comm]
  have h := hs.paths_bound (layout (half_fits hn)) hpR hp (C := (2 : ℝ) ^ (2 - p))
    (η := 1 / Nq) (by positivity) (scalarIneq_two_rpow hp hp'.le) (by norm_num) (by norm_num)
    hNq (approx_qfloor hp.le hNq) (grid_qfloor _ _) (by rw [hρ]; exact ha1)
  rw [hρ, hNqe] at h
  change (64 * Real.sqrt P.r) ^ (-p) ≤ LogRange.a p ^ ((n - 3) / 2)
    + K * (4 * e + ((P.r : ℝ) + 1) * δ + 1 / (2 * Nq)) at h
  rw [hr, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hR0.le, show 1 / (2 : ℝ) * -p = -1 + (1 - p / 2) by ring] at h
  have h1 : R * LogRange.a p ^ ((n - 3) / 2) ≤ 4 := LogRange.residual hα hR0 ha0 ha.le hnr
  have h2 : 8 ≤ R ^ (1 - p / 2) * H := (div_le_iff₀ hH).mp hbig
  have h3 : R * R ^ (-1 + (1 - p / 2)) = R ^ (1 - p / 2) := by
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h4 : 2 * LogRange.a p ^ ((n - 3) / 2) ≤ H * R ^ (-1 + (1 - p / 2)) := by
    apply le_of_mul_le_mul_left _ hR0
    rw [mul_left_comm R H, h3]
    linarith only [h1, h2]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2 * K by positivity)).mpr
  change H * R ^ (-1 + (1 - p / 2)) ≤ LogRange.a p ^ ((n - 3) / 2)
    + K * (4 * e + (R + 1) * δ + 1 / (2 * Nq)) at h
  linarith only [h, h4]

/-- **The logarithmic range from the listed threshold deviations.**  Above every threshold
`α > 2` there are a rational exponent `p ∈ (1, 2)`, a gain `η > 0` and a constant `c > 0`.
A protocol with `R` rounds and `n` parties, `R^α ≤ 2^n`, that resists the two threshold
deviations of each experiment of `effExps` with bias `e` and disagreement `δ` satisfies
`c R^(-1 + η) ≤ 4e + (R + 1)δ + 1 / (2 Nq)`.  The list uses inclusion probability `1/2`,
the cap `⌊√R⌋ + 1` and the power `phi p` rounded down to the grid `1 / Nq`. -/
theorem logarithmic {α : ℝ} (hα : 2 < α) :
    ∃ (p : ℚ) (η c : ℝ), 1 < p ∧ p < 2 ∧ 0 < η ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (n : ℕ) (hn : 3 ≤ n), R ^ α ≤ (2 : ℝ) ^ n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r : ℝ) = R →
        ∀ (e δ : ℝ) (Nq : ℕ), 0 < Nq →
          P.ThrSecure e δ (effGrid ((n - 3) / 2) 2 (Nat.sqrt P.r + 1) Nq)
            (P.effExps (layout (half_fits hn)) (qfloor (p : ℝ) Nq) 1 2
              (Nat.sqrt P.r + 1)) →
          c * R ^ (-1 + η) ≤ 4 * e + (R + 1) * δ + 1 / (2 * Nq) := by
  obtain ⟨p, hp, hp', ha⟩ := choose_rat hα
  obtain ⟨η, c, hη, hc, h⟩ := logarithmic_of_exponent hα hp hp' ha
  exact ⟨p, η, c, by exact_mod_cast hp, by exact_mod_cast hp', hη, hc, h⟩

/-- A protocol for `n` parties on the round sequence of the paper that resists, with bias `e`
and disagreement `δ`, the threshold deviations of the explicit list: exponent `8/5`,
inclusion probability `2/5`, cap `⌊√r⌋ + 1` and rounding denominator `Nq`. -/
def hasProtocol (n : ℕ) (e δ : ℝ) (Nq : ℕ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), (P.r : ℝ) = rounds n ∧
      ∀ fits : 2 * labels n + 3 ≤ n,
        P.ThrSecure e δ (effGrid (labels n) 5 (Nat.sqrt P.r + 1) Nq)
          (P.effExps (layout fits) (qfloor (8 / 5) Nq) 2 5 (Nat.sqrt P.r + 1))

/-- A protocol that is secure against every static rushing fail-stop adversary resists the
listed threshold deviations, for every rounding denominator. -/
theorem hasProtocol_of_failStop {n : ℕ} {e δ : ℝ} {Nq : ℕ} (hNq : 0 < Nq)
    (h : Operational.existsProtocol n e δ) : hasProtocol n e δ Nq := by
  obtain ⟨T, Msg, ft, ne, P, hr, hs⟩ := h
  exact ⟨T, Msg, ft, ne, P, hr, fun fits =>
    hs.effSecure (layout fits) _ 2 5 _ (effGrid_pos (by norm_num) (Nat.succ_pos _) hNq)⟩

/-- **The exponential prefactor from the listed threshold deviations.**  If, on the round
sequence of the paper, protocols resist the explicit list with bias `F n / r + η n`, and the
slack `r (4η + (r + 1)δ + 1 / (2 Nq))` tends to zero, then `F n ≥ (cStar / 128) 2^(2n/35)`
for all large `n`. -/
theorem exponential (F η δ : ℕ → ℝ) (Nq : ℕ → ℕ)
    (hNq : ∀ᶠ n in atTop, 0 < Nq n)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hd : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ 1 / 8)
    (small : Tendsto (fun n => rounds n *
      (4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ)))) atTop (𝓝 0))
    (protocols : ∀ᶠ n in atTop, hasProtocol n (F n / rounds n + η n) (δ n) (Nq n)) :
    ∀ᶠ n : ℕ in atTop, cStar / 128 * (2 : ℝ) ^ (2 * (n : ℝ) / 35) ≤ F n := by
  have paths : ∀ᶠ n in atTop, cStar / 8 * rounds n ^ (-(4 : ℝ) / 5) ≤
      (4 * F n / rounds n + (4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ))))
        + 1 / 8 * (aStar ^ labels n
          + (4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ)))) := by
    filter_upwards [protocols, hNq, hη, hd, eventually_ge_atTop 5] with n hp hN he hδ hn
    obtain ⟨T, Msg, ft, ne, P, hr, hs⟩ := hp
    have h1 : (1 : ℝ) ≤ P.r := by rw [hr]; exact one_le_pow₀ (by norm_num)
    have hh := effRate (Prefactor.fits hn) P (by exact_mod_cast h1) hN
      (hs (Prefactor.fits hn)) hδ.2
    rw [hr] at hh
    have hr0 : 0 < rounds n := by unfold rounds; positivity
    have hnoise : 0 ≤ 4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ)) := by
      have := hδ.1
      positivity
    have e1 : 4 * (F n / rounds n + η n) = 4 * F n / rounds n + 4 * η n := by ring
    linarith only [hh, hnoise, e1]
  have h := necessary (fun n => 4 * F n)
    (fun n => 4 * F n / rounds n + (4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ))))
    (fun n => 4 * η n + (rounds n + 1) * δ n + 1 / (2 * (Nq n : ℝ)))
    (C := 1 / 8) (show 0 < cStar / 8 from div_pos cStar_pos (by norm_num))
    contraction.1 contraction.2.1 contraction.2.2 small paths
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [h] with n h1
  linarith only [h1]

end Coin13.Efficient
