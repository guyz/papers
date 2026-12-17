module
public import Coin13.EfficientProtocol
public import Coin13.SamplePaths
public import Coin13.SampleRate

@[expose] public section

/-! Sampled bias against bounded threshold experiments with an integer cap. -/
namespace Coin13.Sampling.Cost
open Growing
noncomputable section

variable {n : ℕ} {T : Fin n → Type} [∀ i, Fintype (T i)] {Msg : Type}
    (P : Protocol (Fin n) T Msg)

def data (x : Fin n) : Fallback (Fin n) T where
  r := P.r
  same := P.same
  same_mono := fun h h' => P.same_mono h h'
  same_zero := fun _ _ => rfl
  D := P.D
  D_nonneg := by
    intro S t ω
    rcases (P.fallback x).D_bit S t ω with h|h <;> change P.D S t ω = _ at h <;> linarith
  D_le_one := by
    intro S t ω
    rcases (P.fallback x).D_bit S t ω with h|h <;> change P.D S t ω = _ at h <;> linarith
  D_local := (P.fallback x).D_local
  b := P.outH x
  b_bit := P.outH_bit x

def height (r : ℕ) : ℝ := (Nat.sqrt r:ℝ) + 1

def experiments (k L : ℕ) {m : ℕ} (b : Blocks (Fin n) m) :=
  (data P b.x).Family (order k) (prob 4 k) (theta k) (height P.r) (samples k L)
    b.x b.y b.z b.X b.Y

structure Secure (k L : ℕ) {m : ℕ} (b : Blocks (Fin n) m) (e δ : ℝ) : Prop where
  honest : |E (P.outH b.x) - 1/2| ≤ e
  agree : ∀ i, E (fun ω => |P.outH b.x ω - P.outH i ω|) ≤ δ
  listed : ∀ X, experiments P k L b X → Bridge.Entry P b.x e δ (P.r*L) X

variable [∀ i, Nonempty (T i)]

theorem of_legit {k L : ℕ} {e δ : ℝ} (hr : 32768 ≤ P.r) (hk : 1 ≤ k)
    (hL : 0 < L) (b : Blocks (Fin n) (count 4 k (width P.r)))
    (hs : Secure P k L b e δ)
    (legit : ∀ X, experiments P k L b X → (data P b.x).Legit X) :
    1/524288 * (P.r:ℝ)^(-order k/2) ≤ e+((P.r:ℝ)+1)*δ+1/L := by
  have hpos : 1 ≤ P.r := by omega
  have hpr : 1 ≤ (P.r:ℝ) := by exact_mod_cast hpos
  have hpr' : 0 < (P.r:ℝ) := by linarith
  have hl : 0 < (L:ℝ) := by positivity
  obtain ⟨hp,hp'⟩ := order_bounds hk
  obtain ⟨hρ,hρ'⟩ := prob_bounds (by decide : 1 < 4) hk
  obtain ⟨ha,_,_,ht,ht',h0,h1⟩ := setup hk
  have hN : 0 < samples k L := by unfold samples; positivity
  have he : 0 ≤ e := (abs_nonneg _).trans hs.honest
  have hd : 0 ≤ δ := le_trans (E_nonneg (fun _ => abs_nonneg _)) (hs.agree b.x)
  let ε := 2*e+((P.r:ℝ)+1)*δ+1/L
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hinv : 0 ≤ (1:ℝ)/L := by positivity
  have hprod : 0 ≤ (P.r:ℝ) * δ := by positivity
  have hεe : e ≤ ε := by unfold ε; linarith only [he,hd,hprod,hinv]
  have hεδ : δ ≤ ε := by unfold ε; linarith only [he,hd,hprod,hinv]
  let F := data P b.x
  have hobs : ∀ X, experiments P k L b X → F.ObsBound ε X := by
    intro X hX
    have h := Bridge.observable P (show 0 < P.r*L by positivity)
      (F:=F) rfl rfl rfl rfl (legit X hX) (hs.listed X hX)
    rw [Nat.cast_mul,show (P.r:ℝ) * (1/((P.r:ℝ)*L)) = 1/L by field_simp] at h
    exact h
  have hterm : Bexp (prob 4 k) b.X.length (fun c =>
      E (fun ω => |F.b ω - F.D (sel {b.x} b.X c) F.r ω|)) ≤ δ := by
    apply (isMean_Bexp hρ.le hρ'.le _).le_const
    intro c
    let S := sel {b.x} b.X c
    have hne : S.Nonempty := ⟨b.x, subset_sel {b.x} b.X c (Finset.mem_singleton_self b.x)⟩
    change E (fun ω => |P.outH b.x ω - P.D S P.r ω|) ≤ δ
    simp_rw [P.D_eq hne,P.outS_r]
    exact hs.agree _
  have hH : 0 < height P.r := by unfold height; positivity
  have hc := F.sampled_capped_product hp hp' hρ.le hρ'.le ht ht' (by norm_num : (0:ℝ) ≤ 2)
    (displacedIneq_two hp hp') ha h0.le h1.le hpos hH hN b.x b.y b.z b.X b.Y _
    b.lenX b.lenY b.xz b.yz b.xy b.zx b.zy b.yx b.xy' b.disj (hs.honest.trans hεe) hterm hobs
  rw [show (2:ℝ)*2 = 4 by norm_num] at hc
  let z := 1/(P.r:ℝ)^2 + 8*ε + 2*(1/L)
  have hεz : ε ≤ z := by
    unfold z
    linarith only [hε, hinv, show 0 ≤ 1/(P.r:ℝ)^2 by positivity]
  have hu : 1 / Real.sqrt (samples k L) ≤ z := by
    have h2 := empirical (k:=k) hL
    have h3 := mul_le_mul_of_nonneg_right hρ'.le (show 0 ≤ (1:ℝ)/L by positivity)
    have h4 : (1:ℝ)/L ≤ ε := by unfold ε; linarith only [he,hd,hprod,hinv]
    rw [one_mul] at h3
    exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 4)
      (Real.sqrt_nonneg _)).trans ((h2.le.trans h3).trans (h4.trans hεz))
  have hlo : Real.sqrt P.r ≤ height P.r := Real.real_sqrt_lt_nat_sqrt_succ.le
  have hhi : height P.r ≤ 2*Real.sqrt P.r := by
    unfold height
    linarith only [Real.one_le_sqrt.mpr hpr, show (Nat.sqrt P.r:ℝ) ≤ Real.sqrt P.r from
      Real.nat_sqrt_le_real_sqrt]
  have hp0 : 0 < order k := lt_trans zero_lt_one hp
  apply absorb (by exact_mod_cast hr : (32768:ℝ) ≤ P.r) hp' hd (by positivity)
  exact fromCap hpr hp hp' hlo hhi hu (Sbound_pos ha (by positivity) _).le
    (accumulated hk hL hpos hε) hεz (hεδ.trans hεz) hc

end
end Coin13.Sampling.Cost
