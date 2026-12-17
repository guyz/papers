module
public import Strong23.Uniform

/-! Sharpness in exponential order. Replicate one additive piece on each
survivor set. A common survivor computes each ordered pair of pieces. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

namespace Replication
variable {T P S K : Type} [Fintype T] [Field K]
    (H : T → Set P) (A : Set P → Prop)
abbrev Holds (p : P) := { i : T // p ∈ H i }
abbrev Coords (S : Type) (p : P) := S × Holds H p

def encode (base : T) (a : S → K) (r : S → T → K) : Vector K (Coords H S) :=
  fun _ i => splitAt base (a i.1) (r i.1) i.2.val

variable [Fintype S] [Fintype K]
def dist (S K : Type) [Fintype S] [Field K] [Fintype K] (base : T) :
    Distribution S K (Coords H S) :=
  fun a => (flat (S → T → K)).map (encode H base a)

variable {H A} (ha : ∀ E, A E ↔ ∃ t, ∀ p ∈ E, p ∉ H t)

include ha in
theorem privacy (base : T) : Private A (dist H S K base) := by
  intro E h a b
  obtain ⟨miss,hm⟩ := (ha E).mp h
  let δ := fun i j => if miss = j then b i - a i else 0
  have hs (i) : (∑ j, δ i j) = b i - a i := by simp [δ]
  unfold dist
  rw [PMF.map_comp, PMF.map_comp]
  apply uniformPerm (Equiv.addRight δ)
  intro r
  funext p k
  have hn : miss ≠ k.2.val := fun e => hm p.val p.property (e.symm ▸ k.2.property)
  change splitAt base (a k.1) (r k.1) k.2.val =
    splitAt base (b k.1) ((r+δ) k.1) k.2.val
  have he : δ k.1 k.2.val = 0 := by simp [δ,hn]
  simp only [splitAt, Pi.add_apply, Finset.sum_add_distrib, hs, he, add_zero]
  split <;> ring

include ha in
theorem recovers (base : T) : Recovers A (dist H S K base) := by
  intro E h
  have good : ∀ t, ∃ p, p ∈ E ∧ p ∈ H t := by
    by_contra! e
    obtain ⟨t,ht⟩ := e
    exact h ((ha E).mpr ⟨t,ht⟩)
  choose p hp hloc using good
  refine ⟨fun v i => ∑ t, v ⟨p t,hp t⟩ (i,⟨t, hloc t⟩), fun a u hu => ?_⟩
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  funext i
  exact split_sum base (a i) (r i)

omit [Fintype K] in
theorem sumHolders (p : P) (f : T → K) (h : ∀ i, p ∉ H i → f i = 0) :
    (∑ i : Holds H p, f i.val) = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => p ∈ H i) f]
  have hz : (∑ i : { i : T // p ∉ H i }, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => h i.val i.property
  rw [hz, add_zero]

variable (H)
def coefficient (K S : Type) [Field K] (owner : T → T → P) :
    ∀ p, Coords H S p → Coords H S p → K :=
  fun p i j => if i.1 = j.1 ∧ owner i.2.val j.2.val = p then 1 else 0

omit [Fintype K] in
theorem atPlayer (base : T) (owner : T → T → P)
    (own : ∀ i j, owner i j ∈ H i ∧ owner i j ∈ H j)
    (a b : S → K) (r r' : S → T → K) (p : P) :
    bil (encode H base a r p) (encode H base b r' p) (coefficient H K S owner p) =
      ∑ k, ∑ i, ∑ j, if owner i j = p then splitAt base (a k) (r k) i *
        splitAt base (b k) (r' k) j else 0 := by
  simp only [bil, Fintype.sum_prod_type, encode, coefficient, ite_and, mul_ite,
    mul_one, mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]
  refine Fintype.sum_congr _ _ fun k => ?_
  let f := fun i j => if owner i j = p then splitAt base (a k) (r k) i *
        splitAt base (b k) (r' k) j else 0
  have h₁ (i : T) : (∑ j : Holds H p, f i j.val) = ∑ j, f i j := by
    apply sumHolders
    intro j hj
    have hne : owner i j ≠ p := fun e => hj (e ▸ (own i j).2)
    simp [f,hne]
  have h₂ : (∑ i : Holds H p, ∑ j, f i.val j) = ∑ i, ∑ j, f i j := by
    apply sumHolders (f := fun i => ∑ j, f i j)
    intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : owner i j ≠ p := fun e => hi (e ▸ (own i j).1)
    simp [f,hne]
  exact (Fintype.sum_congr _ _ fun i : Holds H p => h₁ i.val).trans h₂

variable {H} [Fintype P]
include ha in
theorem products (base : T) (ht : ∀ i j k, ∃ p, p ∈ H i ∧ p ∈ H j ∧ p ∈ H k) :
    Products A (dist H S K base) := by
  intro E h
  obtain ⟨t,he⟩ := (ha E).mp h
  choose owner h₁ h₂ h₃ using fun i j => ht i j t
  refine ⟨coefficient H K S owner, ?_, ?_⟩
  · intro p hp
    funext i j
    have hn : owner i.2.val j.2.val ≠ p := fun e => he p hp (e ▸ h₃ i.2.val j.2.val)
    simp [coefficient,hn]
  · intro a b u hu v hv
    obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
    obtain ⟨r',_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    simp only [atPlayer H base owner (fun i j => ⟨h₁ i j,h₂ i j⟩)]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul, split_sum]

theorem cost (H : T → Set P) (S : Type) [Fintype S] :
    (∑ p, card (Coords H S p)) ≤ card P * card T * card S := by
  have h : (∑ p, card (Coords H S p)) ≤ ∑ _ : P, card T * card S := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  simpa [mul_assoc] using h
end Replication

theorem replicated (K S : Type) [Field K] [Fintype K] [Fintype S]
    {T P : Type} [Fintype T] [Nonempty T] [Fintype P]
    (H : T → Set P) (A : Set P → Prop)
    (ha : ∀ E, A E ↔ ∃ t, ∀ p ∈ E, p ∉ H t)
    (ht : ∀ i j k, ∃ p, p ∈ H i ∧ p ∈ H j ∧ p ∈ H k) :
    ∃ (I : P → Type) (_ : ∀ p, Fintype (I p)) (d : Distribution S K I),
      Private A d ∧ Recovers A d ∧ Products A d ∧
      (∑ p, card (I p)) ≤ card P * card T * card S := by
  let b := Classical.arbitrary T
  exact ⟨Replication.Coords H S, fun _ => inferInstance, Replication.dist H S K b,
    Replication.privacy ha b, Replication.recovers ha b, Replication.products ha b ht,
    Replication.cost H S⟩
end Strong23
