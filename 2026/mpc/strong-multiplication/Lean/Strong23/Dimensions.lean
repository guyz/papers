module
public import Strong23.Span
public import Strong23.Formula

/-! Explicit row and column bounds and surjectivity of the player labels. -/
@[expose] public section
noncomputable section
namespace Strong23
namespace Dimensions

open Matching Fintype
open scoped Classical
variable {H Q : Type} [Fintype H] [Fintype Q] [DecidableEq H] [DecidableEq Q]
    {g : Matching H} (d : g.Partitions) (r : Vertex H)

theorem columnCost :
    card (Option (d.formula (Q := Q) r).Coins) ≤
      7 + 6 * (card H + 1) * (card Q + 1)^64 := by
  have aux :
      (∑ l : Tag, ∑ c : Option H, card (d.Values l.2 c Q)) ≤
        6 * (card H + 1) * (card Q + 1)^64 := by
    refine le_trans (b := ∑ _ : Tag, ∑ _ : Option H, (card Q + 1)^64) ?_ ?_
    · exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun c _ => d.valuesBound l.2 c
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, tagCard, card_option, mul_assoc, le_refl]
  change card (Option (Tag ⊕ Σ l : Tag, Σ c : Option H, d.Values l.2 c Q)) ≤ _
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_sigma, tagCard]
  omega

theorem everyPlayer (p : Player r Q) :
    Nonempty ((d.formula r).Part p) := by
  suffices ∃ l : Tag, ∃ x : Input H Q, p ∈ g.survivor r (l,x) by
    obtain ⟨l,x,hx⟩ := this
    let c := d.branch l.2 p
    exact ⟨⟨⟨l,c,d.project l.2 c x⟩,(d.leaf_project l x c p).mpr ⟨rfl,hx⟩⟩⟩
  rcases p with ⟨b,u⟩|s
  · exact ⟨(b,.x),fun _ => u.val.2 .x, rfl,rfl⟩
  · obtain ⟨l,hl⟩ := s.property.1
    exact ⟨l,fun _ => ((none,none),(none,none)),hl⟩

include d in
theorem spanSize (K : Type) [Field K] :
    ∃ m : SpanProgram (Player r Q) K (fun E => ¬g.corrupt r E),
      m.size ≤ 6 * (card Q + 1)^64 * card (Player r Q) ∧
      card m.colIds ≤ 7 + 6 * (card H + 1) * (card Q + 1)^64 ∧
      ∀ p, Nonempty (m.rowIds p) := by
  let f := d.formula (Q := Q) r
  let l : f.L := (false, Wing.x)
  let a : ∀ l c, f.A l c := fun _ _ _ => ((none,none),(none,none))
  let o : Ordinary (Player r Q) K (fun E => ¬g.corrupt r E) := {
    I := f.Part, finI := f.partFin, Coins := f.Coins, finCoins := inferInstance
    give := f.encode l a K
    recon := fun E h => f.recovers l a K E ((d.correct r E).mpr h)
    privacy := fun E h => f.hides l a K E (fun hh => h ((d.correct r E).mp hh)) }
  exact ⟨o.msp, f.parts.trans_le (d.sizeBound r), columnCost d r, everyPlayer d r⟩

end Dimensions
end Strong23
