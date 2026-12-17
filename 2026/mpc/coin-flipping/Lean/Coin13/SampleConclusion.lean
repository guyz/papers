module
public import Coin13.SampleLegit
public import Coin13.Pilot

@[expose] public section

/-! The sampled conclusions under two simulated choices of attack and
average fixed-cutoff disagreement. -/
namespace Coin13.Reduction
open Filter Growing Sampling Sampling.Cost
noncomputable section

def sampled (n r k L : ℕ) (e δ : ℝ) : Prop :=
  ∃ (T : Fin n → Type) (Msg : Type) (_ : ∀ i, Fintype (T i)) (_ : ∀ i, Nonempty (T i))
    (P : Protocol (Fin n) T Msg), P.r = r ∧
    ∀ fit : 2 * count 4 k (width P.r) + 3 ≤ n,
      Nonempty (Pilot (sampledTests P (layout fit) k L) e) ∧
      Fintype.card (SampleChecks (layout fit) P.r) *
        E (sampledDisagreements P (layout fit) k L) ≤ δ

theorem finite {n r k L : ℕ} {e δ : ℝ} (hr : 32768 ≤ r)
    (hk : 1 ≤ k) (hn : 2 * count 4 k (width r) + 3 ≤ n)
    (hL : 0 < L) (hs : sampled n r k L e δ) :
    1/524288 * (r:ℝ)^(-order k/2) ≤ e+((r:ℝ)+1)*δ+1/L := by
  obtain ⟨T,Msg,ft,ne,P,rfl,hP⟩ := hs
  let b := layout hn
  obtain ⟨⟨pilot⟩,ha⟩ := hP hn
  apply of_legit P hr hk hL b (sampledSecure P b pilot ha)
  intro X hX
  obtain ⟨hρ,hρ'⟩ := prob_bounds (by decide : 1 < 4) hk
  obtain ⟨_,_,_,ht,ht',_⟩ := setup hk
  exact Sampling.Fallback.Family.legit (data P b.x) (order_bounds hk).1.le hρ.le hρ'.le
    ht ht' (by unfold height; positivity : 0 < height P.r) b.ndX b.ndY b.xz b.yz
    b.xx b.yy b.zx b.zy b.yx b.xy' b.disj hX

theorem polynomial {α : ℝ} (hα : 0 < α) :
    ∃ q : ℕ, 0 < q ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop,
      ∀ n : ℕ, (r:ℝ)^α ≤ n → ∀ L : ℕ, 0 < L → ∀ e δ : ℝ, sampled n r (steps r q) L e δ →
        c * (r:ℝ)^(-(1:ℝ)/2) ≤ e+((r:ℝ)+1)*δ+1/L := by
  obtain ⟨q,hq,hfit⟩ := fit_power hα (by decide : 1 < 4)
  refine ⟨q,hq,1/524288 * ((2:ℝ)^q)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 32768,hfit] with r hr hf
  intro n hn L hL e δ ha
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (step_loss (by omega : 1 ≤ r) hq)
    (by norm_num : (0:ℝ) ≤ 1/524288))
      (finite hr (Nat.succ_pos _) (hf n hn) hL ha)

theorem superlogarithmic {η : ℝ} (hη : 0 < η) :
    ∃ k M : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 32768 ≤ r → ∀ n : ℕ, M * width r ≤ n →
    ∀ L : ℕ, 0 < L → ∀ e δ : ℝ, sampled n r k L e δ →
      1/524288 * (r:ℝ)^(-(1:ℝ)/2-η) ≤ e+((r:ℝ)+1)*δ+1/L := by
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hη
  let k := j + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have h1 : (k:ℝ)⁻¹ < η := by simpa [k,one_div] using hj
  refine ⟨k,8*4^k+3,hk,?_⟩
  intro r hr n hn L hL e δ ha
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  refine le_trans ?_ (finite hr hk (fit_fixed hn) hL ha)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by unfold order; linarith)

end
end Coin13.Reduction
