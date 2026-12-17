module
public import Coin13.Paths
public import Coin13.Explicit
public import Coin13.Prefactor

@[expose] public section

/-! Joining the finite probabilistic bound to the explicit exponential prefactor. -/
namespace Coin13
open Filter Topology
noncomputable section

def aStar : ℝ := contr (8/5) (2/5) (31/25)
def cStar : ℝ := ((1:ℝ)/128) ^ ((8:ℝ)/5)

theorem cStar_pos : 0 < cStar := by unfold cStar; positivity

theorem contraction : 0 ≤ aStar ∧ aStar ≤ 1 ∧ 2^16*aStar^35 < 1 :=
  Roots.factor

theorem geometric {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    Wbound (8/5) (2/5) (31/25) ε m ≤ aStar ^ m + 8 * ε := by
  have ha := contraction.1
  have ha' : aStar ≤ 3/4 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) h.le 35
    linarith only [contraction.2.2, h1]
  set S := ∑ i ∈ Finset.range m, aStar ^ i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => pow_nonneg ha i
  have hS' : S ≤ 4 := by
    have h1 : S * (1 - aStar) = 1 - aStar ^ m := geom_sum_mul_neg aStar m
    have h2 := mul_le_mul_of_nonneg_left ha' hS
    linarith only [h1, h2, pow_nonneg ha m]
  change aStar ^ m + 2 * (8/5) * (2/5) * ε * S ≤ _
  linarith only [mul_le_mul_of_nonneg_left hS' hε, hε]

/-- The two terms arising from the cap coincide when its height is the square root
of the number of rounds. We use a loose numerical constant to include disagreement. -/
theorem fromCap {R ε δ W z : ℝ}
    (hR : 1 ≤ R) (hδ : δ ≤ 1/8) (hε : ε ≤ z) (hW : 0 < W) (hw : W ≤ z)
    (path : 1/4 ≤ 5*ε + δ + 2 * R ^ ((1:ℝ)/2) * (ε + W ^ (1 / ((8:ℝ)/5)))
      + 2 * R * W ^ (1 / ((8:ℝ)/5)) / R ^ ((1:ℝ)/2)) :
    cStar * R ^ (-(4:ℝ)/5) ≤ z := by
  let H := R ^ ((1:ℝ)/2)
  have hr : 0 < R := by linarith
  have hz : 0 < z := hW.trans_le hw
  have hh : 1 ≤ H := Real.one_le_rpow hR (by norm_num)
  have hhp : 0 < H := by linarith
  have sq : H * H = R := by
    dsimp [H]
    rw [← Real.rpow_add hr]; norm_num
  let v := z ^ ((5:ℝ)/8)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 1/128 ≤ H * v := by
    by_cases h : z ≤ 1
    · have hv' : z ≤ v := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge hz h (show (5:ℝ)/8 ≤ 1 by norm_num))
      have hw' : W ^ (1 / ((8:ℝ)/5)) ≤ v := by
        rw [show 1 / ((8:ℝ)/5) = 5/8 by norm_num]
        exact Real.rpow_le_rpow hW.le hw (by norm_num)
      have heq : 2*R*W ^ (1 / ((8:ℝ)/5)) / H = 2*H*W ^ (1 / ((8:ℝ)/5)) := by
        apply (div_eq_iff hhp.ne').2
        rw [← sq]; ring
      rw [heq] at path
      have hvh := mul_le_mul_of_nonneg_right hh hv
      have hwe := mul_le_mul_of_nonneg_left hw' hhp.le
      have hep := mul_le_mul_of_nonneg_left (hε.trans hv') hhp.le
      linarith only [path, hδ, hε, hv', hvh, hwe, hep]
    · have h1 : 1 ≤ v := Real.one_le_rpow (le_of_not_ge h) (by norm_num)
      have h2 := one_le_mul_of_one_le_of_one_le hh h1
      linarith only [h2]
  have hpow : cStar ≤ R ^ ((4:ℝ)/5) * z := by
    have hp := Real.rpow_le_rpow (by norm_num) ht (show 0 ≤ (8:ℝ)/5 by norm_num)
    rw [Real.mul_rpow hhp.le hv] at hp
    dsimp [H, v] at hp
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hz.le, show (1:ℝ)/2*(8/5) = 4/5 by norm_num,
      show (5:ℝ)/8*(8/5) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  calc
    _ ≤ (R ^ ((4:ℝ)/5) * z) * R ^ (-(4:ℝ)/5) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = z := by rw [mul_comm _ z, mul_assoc, ← Real.rpow_add hr]; norm_num

/-- Two disjoint blocks of m+1 parties, and one extra party. -/
structure Blocks (ι : Type*) (m : ℕ) where
  x : ι
  y : ι
  z : ι
  X : List ι
  Y : List ι
  lenX : X.length = m
  lenY : Y.length = m
  ndX : X.Nodup
  ndY : Y.Nodup
  xz : x ≠ z
  yz : y ≠ z
  xy : x ≠ y
  xx : x ∉ X
  yy : y ∉ Y
  zx : z ∉ X
  zy : z ∉ Y
  yx : y ∉ X
  xy' : x ∉ Y
  disj : ∀ j ∈ X, j ∉ Y

theorem System.explicitRate {ι : Type*} [DecidableEq ι] [Fintype ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (S : System ι T) (hr : 1 ≤ S.r)
    (hd : S.delta ≤ 1/8) {m : ℕ} (b : Blocks ι m) :
    cStar * (S.r:ℝ) ^ (-(4:ℝ)/5) ≤ aStar ^ m + 8 * S.eps := by
  have hR : (1:ℝ) ≤ S.r := by exact_mod_cast hr
  have hH : 0 < (S.r:ℝ) ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos (by linarith) _
  have path := S.capped_product (p:=8/5) (ρ:=2/5) (C:=31/25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Roots.scalar hr hH
    b.x b.y b.z b.X b.Y m b.lenX b.lenY b.ndX b.ndY b.xz b.yz b.xy
    b.xx b.yy b.zx b.zy b.yx b.xy' b.disj
  refine fromCap hR hd ?_ ?_ (geometric S.eps_nonneg m) path
  · linarith only [pow_nonneg contraction.1 m, S.eps_nonneg]
  · exact Wbound_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) S.eps_nonneg m

end
end Coin13
