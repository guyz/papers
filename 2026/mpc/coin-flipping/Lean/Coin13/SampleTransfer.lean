module
public import Coin13.SampleBridge

@[expose] public section

/-! The loss from fixed-cutoff disagreement and rounding is charged
only after averaging over the coins of a sampled attack. -/
namespace Coin13.Sampling.Bridge
open Finset
noncomputable section

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] {Msg : Type*}
  (P : Protocol ι T Msg)

theorem fixed {i : ι} (j : ι) {S : Finset ι} (hi : i ∈ S) {d L : ℕ} (hd : d ≤ 1)
    (hL : 0 < L) {g : ℕ → (∀ u, T u) → ℝ}
    (hobs : ∀ s, s < P.r → Obs P.same i (s+1) (g s))
    (hsum : ∀ ω, ∑ s ∈ range P.r, |g s ω| ≤ 1) :
    |E (fun ω => ∑ s ∈ range P.r, (P.outH j ω - P.D S (s+1-d) ω) * g s ω)
      - (run P i S d L (fun s ω => -g s ω) - run P i S d L g)| ≤
      E (fun ω => |P.outH j ω - P.outH i ω|) +
      ∑ s ∈ range P.r, (E (fun ω => |P.outS i S (s+1-d) ω - P.D S (s+1-d) ω|) + 1/L) := by
  have hn : ∀ s, s < P.r → Obs P.same i (s+1) (fun ω => -g s ω) :=
    fun s hs ω ω' h => congrArg Neg.neg (hobs s hs ω ω' h)
  have hsn : ∀ ω, ∑ s ∈ range P.r, |-g s ω| ≤ 1 := by simpa using hsum
  rw [realize P hi hd hL hn hsn, realize P hi hd hL hobs hsum, add_sub_add_left_eq_sub,
    ← E_sub, ← E_sub]
  have eq : (∑ s ∈ range P.r,
      (E (fun ω => |P.outS i S (s+1-d) ω - P.D S (s+1-d) ω|) + 1/L)) =
      E (fun ω => ∑ s ∈ range P.r, (|P.outS i S (s+1-d) ω - P.D S (s+1-d) ω| + 1/L)) := by
    rw [E_sum]
    exact sum_congr rfl fun s _ => by rw [E_add, E_const]
  rw [eq, ← E_add]
  refine (abs_E_le _).trans (E_mono fun ω => ?_)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hh : (∑ s ∈ range P.r, |P.outH j ω - P.outH i ω| * |g s ω|) ≤
      |P.outH j ω - P.outH i ω| := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (hsum ω)
  refine le_trans ?_ (add_le_add_left hh _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hg : |g s ω| ≤ 1 :=
    le_trans (single_le_sum (f:=fun t => |g t ω|) (fun t _ => abs_nonneg _) hs) (hsum ω)
  have hv : |P.outS i S (s+1-d) ω - P.outH i ω| ≤ 1 := by
    rcases P.outS_bit i S (s+1-d) ω with hv|hv <;> rcases P.outH_bit i ω with ht|ht <;>
      rw [hv,ht] <;> norm_num
  let t := s+1-d
  have he : (P.outH j ω-P.D S t ω)*g s ω -
      ((P.outS i S t ω-P.outH i ω)*cut L (-g s ω) - (P.outS i S t ω-P.outH i ω)*cut L (g s ω)) =
      (P.outH j ω-P.outH i ω)*g s ω + ((P.outS i S t ω-P.D S t ω)*g s ω -
        (P.outS i S t ω-P.outH i ω)*(g s ω-(cut L (g s ω)-cut L (-g s ω)))) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ((abs_sub _ _).trans ?_))
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hg)
    ((mul_le_of_le_one_left (abs_nonneg _) hv).trans (difference hL _))

end
end Coin13.Sampling.Bridge
