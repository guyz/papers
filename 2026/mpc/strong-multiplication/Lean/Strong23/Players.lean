module
public import Strong23.Vertex

/-! The player set consists of the violated local assignments for each prime,
plus a fixed finite collection of players for mixed and repeated labels. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype

def AllThree (s : Finset Tag) (b : Bool) : Prop :=
  (b,Wing.x) ∈ s ∧ (b,Wing.y) ∈ s ∧ (b,Wing.z) ∈ s

instance (s : Finset Tag) (b : Bool) : Decidable (AllThree s b) := by
  unfold AllThree
  infer_instance

def AllowedTags (s : Finset Tag) : Prop :=
  s.Nonempty ∧ s.card ≤ 3 ∧ ∀ b, ¬AllThree s b

instance : DecidablePred AllowedTags := fun s => by
  unfold AllowedTags
  infer_instance

abbrev Extra := {s : Finset Tag // AllowedTags s}

theorem wingCard : card Wing = 3 := by decide
theorem tagCard : card Tag = 6 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem extraCard : card Extra = 39 := by decide +kernel

theorem singletonAllowed : ∀ t : Tag, AllowedTags {t} := by decide +kernel

set_option maxHeartbeats 800000 in
theorem exceptional : ∀ (i j k : Tag) (b : Bool), AllThree {i,j,k} b →
    i.1 = b ∧ j.1 = b ∧ k.1 = b ∧ j.2 ≠ i.2 ∧ k.2 ≠ i.2 ∧ k.2 ≠ j.2 := by decide +kernel

def Prime : Bool → Type
  | false => ZMod 2
  | true => ZMod 3

instance primeField : ∀ b, Field (Prime b)
  | false => inferInstanceAs (Field (ZMod 2))
  | true => inferInstanceAs (Field (ZMod 3))

instance primeDecEq : ∀ b, DecidableEq (Prime b)
  | false => inferInstanceAs (DecidableEq (ZMod 2))
  | true => inferInstanceAs (DecidableEq (ZMod 3))

namespace Matching
variable {H J Q : Type} [DecidableEq H] [DecidableEq Q] [Field J] {root : Vertex H}

instance [DecidableEq J] (v : Vertex H) (s : Symbols Q) : Decidable (Violates root J v s) := by
  unfold Violates
  infer_instance

/-- Leave both ends of the omitted edge free. Fill all other unspecified
symbols with blanks, so the two fixed symbols have no effect. -/
def completeData (i : Wing) (d : Pair (Symb Q)) (s : Symb Q) (j : Wing) : Pair (Symb Q) :=
  let blank := (none,none)
  match i,j with
  | .x,.x | .y,.y | .z,.z => d
  | .x,.y | .x,.z | .y,.x => (blank,s)
  | .y,.z | .z,.x | .z,.y => (s,blank)

omit [DecidableEq H] [DecidableEq Q] in
theorem fixedData (i : Wing) (d : Pair (Symb Q)) (s : Symb Q) :
    completeData i d s i = d := by cases i <;> rfl

omit [DecidableEq H] in
theorem freeEdge (i : Wing) (d : Pair (Symb Q)) (s : Symb Q) :
    total J (completeData i d s) = label J s s := by
  cases i <;> simp [total, completeData, label, matchVal]

theorem flexible [Nonempty Q] (v : Vertex H) (i : Wing) (d : Pair (Symb Q)) :
    ∃ r : Record root J Q, r.val.1 = v ∧ r.val.2 i = d := by
  let s : Symb Q := if root = v then (none,none) else (some (Classical.arbitrary Q),none)
  refine ⟨⟨(v,completeData i d s),?_⟩, rfl, fixedData _ _ _⟩
  change sign J v * total J (completeData i d s) ≠ Graph.unitAt J v root
  rw [freeEdge]
  by_cases h : root = v
  · simp [s,h,label,matchVal,Graph.unitAt]
  · have hn : sign J v ≠ 0 := by unfold sign; split <;> simp
    simp [s,h,label,matchVal,Graph.unitAt,hn]

abbrev Player (root : Vertex H) (Q : Type) [DecidableEq Q] :=
  (Σ b, Record root (Prime b) Q) ⊕ Extra

abbrev Index (H Q : Type) := Tag × Input H Q

variable [Fintype H] [Fintype Q]

theorem recordUpper [DecidableEq J] (root : Vertex H) :
    card (Record root J Q) ≤ 2 * card H * (card Q + 1)^12 := by
  refine (card_subtype_le _).trans (le_of_eq ?_)
  simp only [Vertex, Symbols, Symb, Pair, card_prod, card_fun, card_bool, wingCard, card_option]
  ring

theorem recordLower [DecidableEq J] [Nonempty Q] (root : Vertex H) :
    2 * card H ≤ card (Record root J Q) := by
  have h : Function.Surjective (fun r : Record root J Q => r.val.1) := by
    intro v
    obtain ⟨r,e,_⟩ := flexible (root := root) (J := J) v .x
      (((none,none),(none,none)) : Pair (Symb Q))
    exact ⟨r,e⟩
  simpa only [Vertex, card_prod, card_bool] using card_le_of_surjective _ h

theorem playerBounds [Nonempty Q] (root : Vertex H) :
    4 * card H ≤ card (Player root Q) ∧
    card (Player root Q) ≤ 4 * card H * (card Q + 1)^12 + 39 := by
  rw [card_sum, card_sigma, Fintype.sum_bool, extraCard]
  have lo := recordLower (J := Prime false) (Q := Q) root
  have lo' := recordLower (J := Prime true) (Q := Q) root
  have hi := recordUpper (J := Prime false) (Q := Q) root
  have hi' := recordUpper (J := Prime true) (Q := Q) root
  rw [show 4 * card H * (card Q + 1)^12 = 2 * (2 * card H * (card Q + 1)^12) by ring]
  omega

omit [DecidableEq Q] in
theorem indexCard : card (Index H Q) = 6 * (card Q + 1)^(4 * card H) := by
  rw [card_prod, tagCard]
  simp only [Input, Pair, Symb, card_prod, card_fun, card_option]
  rw [pow_mul]
  congr 2
  ring

end Matching
end Strong23
