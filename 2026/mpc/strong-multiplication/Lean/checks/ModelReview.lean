import Strong23.Family
import Strong23.Expand
import Strong23.Result
import Strong23.Growth
import Strong23.Span
open Strong23 Fintype
#print axioms Strong23.Matching.finiteSeparation
#print axioms Strong23.Expand.partitions
#print axioms Strong23.Expand.cuts
#print axioms Strong23.growth
#print axioms Strong23.Ordinary.msp
#print axioms Strong23.Separates.ordinaryPMF

namespace ModelReview
variable {P : Type} [Fintype P] {A : Set P → Prop}

-- The polynomial input/output fields are independent and the output need
-- not use uniform coins or have linear sharing or reconstruction.
theorem changeField (C k : ℕ) :
    ∃ N, ∀ (P : Type) [Fintype P] (A : Set P → Prop), Separates P A → N ≤ card P →
      ∀ (K : Type) [Field K] [Fintype K],
        ∃ m : SpanProgram P K (fun E => ¬A E),
        m.size ≤ leafFactor * card P ∧
        ∀ (F : Type) [Field F] (I : P → Type) [∀ p, Fintype (I p)]
          (d : Distribution Unit F I), Private A d → Products A d →
          C * (m.size + 1)^k < ∑ p, card (I p) := by
  obtain ⟨N,hN⟩ := growth C k leafFactor rateDen rateDen_pos
  refine ⟨N, ?_⟩
  intro P _ A h hn K _ _
  obtain ⟨o,ho⟩ := h.ordinary K
  refine ⟨o.msp, by rw [o.msp_size]; exact ho, ?_⟩
  intro F _ I _ d hp hm
  rw [o.msp_size]
  apply lt_of_lt_of_le (hN (card P) hn o.size ho)
  simpa only [Fintype.card_unit, mul_one] using h.lower F Unit I d hp hm

-- The lower bound applies to distributions actually attained in the
-- replicated sharing theorem for every finite field and packing length.
theorem inhabited (h : Separates P A) (F : Type) [Field F] [Fintype F] (ℓ : ℕ) :
    ∃ (I : P → Type) (_ : ∀ p, Fintype (I p)) (d : Distribution (Fin ℓ) F I),
      Private A d ∧ Recovers A d ∧ Products A d ∧
      2^(card P / rateDen) * ℓ ≤ ∑ p, card (I p) := by
  obtain ⟨I,f,d,hp,hr,hm,_⟩ := h.replication F (Fin ℓ)
  exact ⟨I,f,d,hp,hr,hm,by simpa only [Fintype.card_fin] using h.lower F _ I d hp hm⟩

#print axioms changeField
#print axioms inhabited
end ModelReview
#print axioms exponentialSeparation
#print axioms Family.maximalCount
#print axioms Family.finiteLower
namespace ModelReview

theorem closed (C k m : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (A : Set P → Prop), m ≤ card P ∧ Downward A ∧ Q3 A ∧
      2^(card P / rateDen) ≤ Nat.card (MaximalSets A) ∧
      (∀ (K : Type) [Field K] [Fintype K],
        ∃ o : Ordinary P K (fun E => ¬A E),
          Private A o.dist ∧ Recovers A o.dist ∧ o.msp.size = o.size ∧
          o.msp.size ≤ leafFactor * card P ∧
          ∀ (F : Type) [Field F] (ℓ : ℕ), 0 < ℓ →
            ∀ (I : P → Type) [∀ p, Fintype (I p)] (d : Distribution (Fin ℓ) F I),
              Private A d → Products A d →
              C * (o.msp.size + 1)^k * ℓ < ∑ p, card (I p)) ∧
      ∀ (F : Type) [Field F] [Fintype F] (ℓ : ℕ),
        ∃ (I : P → Type) (_ : ∀ p, Fintype (I p)) (d : Distribution (Fin ℓ) F I),
          Private A d ∧ Recovers A d ∧ Products A d ∧
          2^(card P / rateDen) * ℓ ≤ ∑ p, card (I p) := by
  obtain ⟨N,hN⟩ := growth C k leafFactor rateDen rateDen_pos
  obtain ⟨P,_,A,hP,h⟩ := exponentialSeparation (max N m)
  refine ⟨P, inferInstance, A, (le_max_right N m).trans hP, h.downward, h.q3,
    h.maximal.1, ?_, inhabited h⟩
  intro K _ _
  obtain ⟨o,ho,hp,hr⟩ := h.ordinaryPMF K
  refine ⟨o,hp,hr,o.msp_size,by rw [o.msp_size]; exact ho,?_⟩
  intro F _ ℓ hℓ I _ d hd hprod
  rw [o.msp_size]
  have gt := hN (card P) ((le_max_left N m).trans hP) o.size ho
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gt hℓ)
  simpa only [Fintype.card_fin] using h.lower F (Fin ℓ) I d hd hprod

#print axioms closed
end ModelReview

namespace ModelReview
open Matching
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

#print axioms everyPlayer
#print axioms columnCost
end ModelReview
#print axioms Strong23.noPolynomialConversion
#print axioms Strong23.Dimensions.spanSize
#print axioms Strong23.Graph.Cuts.covarianceAll
