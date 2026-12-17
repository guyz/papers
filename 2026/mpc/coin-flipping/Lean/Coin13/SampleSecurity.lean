module
public import Coin13.SampleTransfer

@[expose] public section

/-! No worst-case guarantee on the sampler coins is needed. -/
namespace Coin13.Sampling.Bridge
open Finset
noncomputable section

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] {Msg : Type*}
  (P : Protocol ι T Msg)

/-- The two signs use separate threshold deviations. -/
def attackMean (L : ℕ) (X : Experiment ι T) (neg : Bool) : ℝ :=
  X.A fun κ => run P X.i (X.S κ) X.d L
    (if neg then fun s ω => -X.g κ s ω else X.g κ)

/-- Security for a single entry of the finite list. -/
structure Entry (j : ι) (e δ : ℝ) (L : ℕ) (X : Experiment ι T) : Prop where
  bias : ∀ neg, |attackMean P L X neg - 1/2| ≤ e
  honest : E (fun ω => |P.outH j ω - P.outH X.i ω|) ≤ δ
  fixedCutoff : ∀ t, t ≤ P.r →
    X.A (fun κ => E (fun ω => |P.outS X.i (X.S κ) t ω - P.D (X.S κ) t ω|)) ≤ δ

variable [∀ i, Nonempty (T i)]

theorem observable {j : ι} {e δ : ℝ} {L : ℕ} (hL : 0 < L)
    {F : Fallback ι T} (hr : F.r = P.r) (hs : F.same = P.same)
    (hb : F.b = P.outH j) (hf : F.D = P.D)
    {X : Experiment ι T} (hx : F.Legit X) (sec : Entry P j e δ L X) :
    F.ObsBound (2*e + ((P.r:ℝ)+1)*δ + P.r*(1/L)) X := by
  let C := fun κ => F.corr (X.S κ) X.d (X.g κ)
  let A := fun κ => run P X.i (X.S κ) X.d L (fun s ω => -X.g κ s ω)
  let B := fun κ => run P X.i (X.S κ) X.d L (X.g κ)
  let d := fun s κ => E (fun ω =>
    |P.outS X.i (X.S κ) (s+1-X.d) ω - P.D (X.S κ) (s+1-X.d) ω|)
  let h := E (fun ω => |P.outH j ω - P.outH X.i ω|)
  have err : |X.A C - (X.A A - X.A B)| ≤ h + P.r*(δ+1/L) := by
    have hM := hx.mean
    rw [← hM.sub,← hM.sub]
    refine le_trans (hM.abs_le _) (le_trans
      (hM.mono _ (fun κ => h + ∑ s ∈ range P.r, (d s κ + 1/L)) ?_) ?_)
    · intro κ
      unfold C Fallback.corr
      rw [hr,hb,hf]
      have hobs := hx.obs κ
      have hsum := hx.sum_le κ
      rw [hr,hs] at hobs
      rw [hr] at hsum
      exact fixed P j (hx.mem κ) hx.d_le hL hobs hsum
    · rw [hM.add, hM.const,hM.sum]
      apply add_le_add_right
      have hi : ∀ s ∈ range P.r, X.A (fun κ => d s κ + 1/L) ≤ δ+1/L := by
        intro s hsi
        rw [hM.add,hM.const]
        exact add_le_add_left (sec.fixedCutoff _ (by have := mem_range.mp hsi; omega)) _
      simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hi
  have hb1 : |X.A A - 1/2| ≤ e := sec.bias true
  have hb2 : |X.A B - 1/2| ≤ e := sec.bias false
  have hh : h ≤ δ := sec.honest
  change |X.A C| ≤ _
  rw [abs_le] at err hb1 hb2 ⊢
  constructor <;> linarith only [err.1,err.2,hb1.1,hb1.2,hb2.1,hb2.2,hh]

end
end Coin13.Sampling.Bridge
