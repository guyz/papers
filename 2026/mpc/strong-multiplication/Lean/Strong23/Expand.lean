module
public import Strong23.ExpandBlocks
public import Strong23.ExpandCones

/-! The explicit family of colored cubic graphs, with 64 L² edges per
color, bounded two-color components and no small balanced cuts. -/
@[expose] public section
namespace Strong23
namespace Expand
open Fintype
variable {L : ℕ} [NeZero L]

theorem siteCard (L : ℕ) [NeZero L] : card (Site L) = 128 * L^2 := by
  rw [card_prod, card_bool, edgeCard]
  ring

theorem sampleBoundary (s : Finset (Site L)) :
    baseBoundary (sample s) ≤ 8 * (matching L).graph.boundary s := by
  have h₀ : flux (sample s) shiftX ≤ 2 * (matching L).graph.boundary s := sampleFlux s 0
  have h₂ : flux (sample s) shiftY ≤ 2 * (matching L).graph.boundary s := sampleFlux s 2
  have h₄ : flux (sample s) shearX ≤ 2 * (matching L).graph.boundary s := sampleFlux s 4
  have h₆ : flux (sample s) shearY ≤ 2 * (matching L).graph.boundary s := sampleFlux s 6
  unfold baseBoundary
  omega

theorem connected (s : Finset (Site L)) (h : (matching L).graph.boundary s = 0)
    (hs : s.Nonempty) : s = Finset.univ := by
  have h₁ := sampleBoundary s
  have h₂ := sampleSize s
  have h₃ := baseConnected (sample s) (by omega)
  have h₄ := Finset.card_pos.mpr hs
  apply Finset.eq_univ_of_card
  rw [siteCard]
  omega

theorem balanced (s : Finset (Site L)) (h : (matching L).graph.boundary s < L^2 / 10000000) :
    4 * s.card < card (Site L) ∨ 3 * card (Site L) < 4 * s.card := by
  have h₁ := sampleBoundary s
  have h₂ := sampleSize s
  have h₃ := baseBalanced (sample s) (by omega)
  rw [siteCard]
  omega

theorem cuts (L : ℕ) [NeZero L] : (matching L).graph.Cuts (L^2 / 10000000) where
  size := by
    change 2 ≤ card (Site L)
    rw [siteCard]
    have h : 0 < L^2 := Nat.pow_pos (NeZero.pos L)
    omega
  cubic v := (cubic _ v).le
  connected := connected
  balanced := balanced

end Expand
end Strong23
