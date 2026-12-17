module
public import Coin13.EfficientProtocol
public import Coin13.Budget
public import Coin13.Floor

@[expose] public section

/-! Asymptotic consequences for the finite threshold lists, with the
grid precision and the price of disagreement visible in the statements. -/
namespace Coin13.Threshold
open Filter Topology Budget LogRange Operational Prefactor
noncomputable section

def secureAt {n m : ℕ} (fits : 2*m+3 ≤ n) (p : ℝ) (a v L : ℕ)
    {T : Fin n → Type*} [∀ i, Fintype (T i)] {Msg : Type*}
    (P : Protocol (Fin n) T Msg) (e δ : ℝ) : Prop :=
  P.ThrSecure e δ (effGrid m v (Nat.sqrt P.r+1) L)
    (P.effExps (layout fits) (qfloor p L) a v (Nat.sqrt P.r+1))

theorem explicit :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 7 * Nat.log 2 r + 10 ≤ 2*n →
    ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
      (P : Protocol (Fin n) T Msg), P.r = r → ∀ e δ : ℝ, δ ≤ 1/8 →
      ∀ L : ℕ, 0 < L →
      ∀ fit : 2 * labels (anchor r) + 3 ≤ n, secureAt fit (8/5) 2 5 L P e δ →
      cStar/16 * (r:ℝ)^(-(4:ℝ)/5) ≤ 4*e+((r:ℝ)+1)*δ+1/(2*L) := by
  filter_upwards [eventually_ge_atTop 1,
    explicit_decay.eventually_lt_const (show 0 < cStar / 2 by exact half_pos cStar_pos)]
    with r hr ht
  intro n _ T ft ne Msg P hP e δ hd L hL fit sec
  have h := effRate fit P (by omega) hL sec hd
  rw [hP] at h
  have hr0 : 0 < (r:ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right ht.le
    (show 0 ≤ (r:ℝ)^(-(4:ℝ)/5) by positivity)
  have he : (r:ℝ)^((4:ℝ)/5) * aStar^labels (anchor r) * (r:ℝ)^(-(4:ℝ)/5)
      = aStar^labels (anchor r) := by
    rw [mul_comm _ (aStar^_),mul_assoc,← Real.rpow_add hr0]
    ring_nf
    simp
  rw [he] at h1
  linarith only [h1,h]

/-- The tuple (j,b) is independent of the protocol and of r. -/
theorem logarithmic {α : ℝ} (hα : 2 < α) :
    ∃ j b : ℕ, 1 < ord j ∧ ord j < 2 ∧ 3 ≤ b ∧ α ≤ b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 3 ≤ n →
      R ^ α ≤ (2:ℝ)^n →
      ∀ (T : Fin n → Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i)) (Msg : Type)
        (P : Protocol (Fin n) T Msg), (P.r:ℝ) = R →
        ∀ L : ℕ, 0 < L → ∀ e δ : ℝ, ∀ fit : 2 * size n P.r b + 3 ≤ n,
        secureAt fit (ord j) 1 2 L P e δ →
        c * R ^ (-1 + (1-ord j/2)) ≤ 4 * e + (R + 1) * δ + (1/L)/2 := by
  obtain ⟨j,hp,hp',ha⟩ := rational hα
  let p := ord j
  obtain ⟨b,hb⟩ := exists_nat_gt (max α 3)
  have hαb := (le_max_left α 3).trans hb.le
  have hb' : 3 ≤ b := by exact_mod_cast (le_max_right α 3).trans hb.le
  have hα0 : 0 < α := by linarith
  have ha0 : 0 ≤ a p := by
    unfold a contr
    have : 0 < 1 - (1:ℝ)/2 := by norm_num
    positivity
  have ha1 : a p < 1 := ha.trans
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hα0))
  let K := max 1 (2 * p * (1/2) / (1 - a p))
  let H := (64:ℝ)^(-p)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hH : 0 < H := by dsimp [H]; positivity
  have hη : 0 < 1 - p/2 := by unfold p; linarith
  refine ⟨j,b,hp,hp',hb',hαb,H / (2*K),by positivity,?_⟩
  have hb := (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (8/H))
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with R hbig hR
  intro n hn hnr T inst ne Msg P hr L hL e δ fit hs
  have hR0 : 0 < R := by linarith
  have hpR : 1 ≤ P.r := by exact_mod_cast (hR.trans_eq hr.symm)
  let m := size n P.r b
  have he : ((1:ℕ):ℝ)/((2:ℕ):ℝ) = 1/2 := by norm_num
  unfold secureAt at hs
  have h := hs.paths_bound (layout fit) hpR hp (C:=(2:ℝ)^(2-p)) (by positivity)
    (scalarIneq_two_rpow hp hp'.le) (by decide) (by decide) hL (approx_qfloor hp.le hL)
    (grid_qfloor _ _) (by rw [he]; exact ha1)
  rw [he] at h
  change (64 * Real.sqrt P.r)^(-p) ≤ a p ^ m + K * (4 * e + ((P.r:ℝ)+1)*δ + (1/L)/2) at h
  rw [hr, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hR0.le, show 1/(2:ℝ)* -p = -1+(1-p/2) by ring] at h
  have h1 : R * a p ^ m ≤ 4 := LogRange.residual hα hR0 ha0 ha.le (by rw [← hr]; exact covers hpR hαb (by rwa [hr]))
  have h2 : 8 ≤ R ^ (1-p/2) * H := (div_le_iff₀ hH).mp hbig
  have h3 : R * R ^ (-1+(1-p/2)) = R ^ (1-p/2) := by
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h4 : 2 * a p ^ m ≤ H * R ^ (-1+(1-p/2)) := by
    apply le_of_mul_le_mul_left _ hR0
    rw [mul_left_comm R H, h3]
    linarith only [h1, h2]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2*K by positivity)).mpr
  change H * R ^ (-1+(1-p/2)) ≤ a p ^ m + K * (4 * e + (R+1)*δ + (1/L)/2) at h
  linarith only [h, h4]

end
end Coin13.Threshold
