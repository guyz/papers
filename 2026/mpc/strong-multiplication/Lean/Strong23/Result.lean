module
public import Strong23.Formula
public import Strong23.Lower
public import Strong23.Replication

/-! Uniform constants and the separation in terms of the number of players.
The lower bound charges one factor per secret coordinate. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

def rateDen : ℕ := 2 * (4 * 640000000 * (2^160)^12 + 39)
def leafFactor : ℕ := 6 * (2^160)^64

theorem rateDen_pos : 0 < rateDen := by decide

theorem linearEstimate {n h t C : ℕ} (hn : n ≤ 4 * h * C + 39)
    (ht : 1 ≤ t) (hh : h ≤ 640000000 * (t + 1)) :
    n ≤ t * (2 * (4 * 640000000 * C + 39)) := by
  have e : 4 * h ≤ 5120000000 * t := by omega
  calc n ≤ 4 * h * C + 39 := hn
       _ ≤ 5120000000 * t * C + 78 * t :=
         Nat.add_le_add (Nat.mul_le_mul_right _ e) (by omega)
       _ = _ := by ring

theorem ratio {n h t : ℕ} (hn : n ≤ 4 * h * (2^160)^12 + 39)
    (ht : 1 ≤ t) (hh : h ≤ 640000000 * (t + 1)) :
    n / rateDen ≤ t := by
  have h' : n ≤ t * rateDen := linearEstimate hn ht hh
  exact (Nat.div_le_div_right h').trans_eq (Nat.mul_div_cancel _ rateDen_pos)

/-- The erasure family is downward closed and Q3. The upper and lower bounds
refer to this same family. Ordinary sharing has a linear dealer and linear
recovery. The product lower bound needs neither of these assumptions. -/
structure Separates (P : Type) [Fintype P] (A : Set P → Prop) : Prop where
  downward : Downward A
  q3 : Q3 A
  maximal : 2^(card P / rateDen) ≤ Nat.card (MaximalSets A) ∧ Nat.card (MaximalSets A) ≤ 2^card P
  formula : ∃ f : Formula P, (∀ E, f.holds E ↔ ¬ A E) ∧ f.size ≤ leafFactor * card P
  ordinary : ∀ (K : Type) [Field K] [Fintype K],
    ∃ s : Ordinary P K (fun E => ¬ A E), s.size ≤ leafFactor * card P
  lower : ∀ (K S : Type) [Field K] [Fintype S] (I : P → Type) [∀ p, Fintype (I p)]
    (d : Distribution S K I), Private A d → Products A d →
    2^(card P / rateDen) * card S ≤ ∑ p, card (I p)
  replication : ∀ (K S : Type) [Field K] [Fintype K] [Fintype S],
    ∃ (I : P → Type) (_ : ∀ p, Fintype (I p)) (d : Distribution S K I),
      Private A d ∧ Recovers A d ∧ Products A d ∧
      (∑ p, card (I p)) ≤ card P * Nat.card (MaximalSets A) * card S

namespace Separates
variable {P : Type} [Fintype P] {A : Set P → Prop} (s : Separates P A)
include s

theorem ordinaryPMF (K : Type) [Field K] [Fintype K] :
    ∃ d : Ordinary P K (fun E => ¬ A E),
      d.size ≤ leafFactor * card P ∧ Private A d.dist ∧ Recovers A d.dist := by
  obtain ⟨d,hd⟩ := s.ordinary K
  exact ⟨d,hd,by simpa only [not_not] using d.privateLaw,
    by simpa only [not_not] using d.recovery⟩

variable {K S : Type} [Field K] [Fintype S] {I : P → Type} [∀ p, Fintype (I p)]
    {d : Distribution S K I}

theorem coordinatewise (hp : Private A d) (hc : Coordinatewise A d) :
    2^(card P / rateDen) * card S ≤ ∑ p, card (I p) :=
  s.lower K S I d hp hc.products

theorem triple (hp : Private A d) (ht : Triples d) :
    2^(card P / rateDen) * card S ≤ ∑ p, card (I p) :=
  s.lower K S I d hp (ht.products hp)

theorem maximum (hp : Private A d) (hm : Products A d) (m : ℕ)
    (h : ∀ p, card (I p) ≤ m) :
    2^(card P / rateDen) * card S ≤ card P * m := by
  refine (s.lower K S I d hp hm).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun p _ => h p)

end Separates

namespace Matching
variable {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (g : Matching H) (root : Vertex H)

theorem maximalBounds (hq : card Q + 1 = 2^160) :
    2^(card (Player root Q) / rateDen) ≤ card (MaximalSets (g.corrupt (Q := Q) root)) ∧
    card (MaximalSets (g.corrupt (Q := Q) root)) ≤ 2^card (Player root Q) := by
  have hn := (playerBounds (Q := Q) root).2
  rw [hq] at hn
  have : Nonempty H := ⟨root.2⟩
  have e : card (Player root Q) / rateDen ≤ card H :=
    ratio hn Fintype.card_pos (by omega)
  constructor
  · rw [g.maximalCount, hq, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show card (Player root Q) / rateDen ≤
      160 * (4 * card H) by omega)).trans (Nat.le_mul_of_pos_left _ (by decide))
  · exact (card_subtype_le _).trans_eq card_set

theorem finiteSeparation (d : g.Partitions) {t : ℕ} (cuts : g.graph.Cuts t)
    (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t + 1)) (hq : card Q + 1 = 2^160) :
    Separates (Player root Q) (g.corrupt root) := by
  have hle : (d.formula (Q := Q) root).size ≤ leafFactor * card (Player root Q) := by
    simpa only [hq,leafFactor] using d.sizeBound (Q := Q) root
  constructor
  · exact g.downward (Q := Q) root
  · exact g.q3 (Q := Q) root
  · rw [Nat.card_eq_fintype_card]
    exact g.maximalBounds root hq
  · exact ⟨d.formula (Q := Q) root,d.correct (Q := Q) root,hle⟩
  · intro K _ _
    obtain ⟨s,he⟩ := d.ordinary (Q := Q) root K
    exact ⟨s,he.trans_le hle⟩
  · intro K S _ _ I _ dist hp hm
    have hn := (playerBounds (Q := Q) root).2
    rw [hq] at hn
    have ht' := ratio hn (show 1 ≤ t by omega) hh
    have e : card (Player root Q) / rateDen ≤ 38 * t - 122 := by omega
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans
      (g.lower root cuts ht hh hq hp hm)
  · intro K S _ _ _
    let : Nonempty (Index H Q) := ⟨((false,Wing.x),fun _ => ((none,none),(none,none)))⟩
    have hcard : card (MaximalSets (g.corrupt (Q := Q) root)) = card (Index H Q) :=
      (g.maximalCount root).trans indexCard.symm
    rw [Nat.card_eq_fintype_card, hcard]
    exact replicated K S (g.survivor root) (g.corrupt root) (fun _ => Iff.rfl) (g.intersect root)

end Matching
end Strong23
