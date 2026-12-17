module
public import Coin13.EfficientGrid
public import Coin13.SampleMoment
public import Coin13.Adversary
public import Coin13.Uniform

@[expose] public section

/-! Bounded random thresholds for a sampled, real-valued signed test. -/
namespace Coin13.Sampling.Bridge
open Finset
noncomputable section

def cut (L : ℕ) (x : ℝ) : ℝ := (⌊max x 0 * L⌋₊:ℝ) / L

theorem properties {L : ℕ} (hL : 0 < L) (x : ℝ) :
    Grid L (cut L x) ∧ 0 ≤ cut L x ∧ cut L x ≤ max x 0 ∧ max x 0 ≤ cut L x + 1/L := by
  have hl : (0:ℝ) < L := by positivity
  unfold cut
  refine ⟨⟨(⌊max x 0 * L⌋₊:ℤ), by push_cast; rfl⟩, by positivity,
    (div_le_iff₀ hl).2 (Nat.floor_le (by positivity)), ?_⟩
  rw [← add_div, le_div_iff₀ hl]
  exact (Nat.lt_floor_add_one _).le

theorem difference {L : ℕ} (hL : 0 < L) (x : ℝ) :
    |x - (cut L x - cut L (-x))| ≤ 1/L := by
  obtain ⟨_,_,h1,h2⟩ := properties hL x
  obtain ⟨_,_,h3,h4⟩ := properties hL (-x)
  rw [abs_le]
  have h : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x), sub_neg_eq_add, zero_add]
  constructor <;> linarith

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] {Msg : Type*}
  (P : Protocol ι T Msg)

def run (i : ι) (S : Finset ι) (d L : ℕ) (g : ℕ → (∀ j, T j) → ℝ) : ℝ :=
  Uniform.average L (fun U =>
    E ((FailStop.attack P i S d (thrEvent (fun s ω => cut L (g s ω)) L U)).outR P i))

theorem realize {i : ι} {S : Finset ι} (hi : i ∈ S) {d L : ℕ} (hd : d ≤ 1)
    (hL : 0 < L) {g : ℕ → (∀ j, T j) → ℝ}
    (hobs : ∀ s, s < P.r → Obs P.same i (s+1) (g s))
    (hsum : ∀ ω, ∑ s ∈ range P.r, |g s ω| ≤ 1) :
    run P i S d L g = E (P.outH i) +
      E (fun ω => ∑ s ∈ range P.r, (P.outS i S (s+1-d) ω - P.outH i ω) * cut L (g s ω)) := by
  classical
  let w := fun s ω => cut L (g s ω)
  let X := fun s ω => P.outS i S (s+1-d) ω - P.outH i ω
  have hw0 : ∀ s ω, 0 ≤ w s ω := fun s ω => (properties hL _).2.1
  have hw1 : ∀ ω, ∑ s ∈ range P.r, w s ω ≤ 1 := fun ω =>
    le_trans (sum_le_sum fun s _ => (properties hL (g s ω)).2.2.1.trans
      (max_le (le_abs_self _) (abs_nonneg _))) (hsum ω)
  have eq (U : ℕ) : E ((FailStop.attack P i S d (thrEvent w L U)).outR P i) =
      E (P.outH i) + E (fun ω => ∑ s ∈ range P.r, if thrEvent w L U s ω then X s ω else 0) := by
    rw [← E_add]
    apply congrArg E
    funext ω
    have ho : ∀ s, s < P.r → ∀ ω ω', Indist P.same i (s+1) ω ω' →
        (thrEvent w L U s ω ↔ thrEvent w L U s ω') := by
      intro s hs ω₁ ω₂ h
      apply thrEvent_congr
      intro j hj
      exact congrArg (cut L) (hobs j (by omega) ω₁ ω₂
        ⟨h.1,P.same_mono (by omega) h.2⟩)
    rw [FailStop.attack_outR P i S hi d hd _ ho (thrEvent_excl hw0 L U)]
    exact rfl
  change Uniform.average L (fun U =>
      E ((FailStop.attack P i S d (thrEvent w L U)).outR P i)) = E _ +
      E (fun ω => ∑ s ∈ range P.r, X s ω * w s ω)
  unfold Uniform.average
  simp_rw [eq]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ (by positivity : (L:ℝ) ≠ 0)]
  exact congrArg (E (P.outH i) + ·)
    (thr_layer P.r hL X w hw0 hw1 (fun s ω => (properties hL _).1))

end
end Coin13.Sampling.Bridge
