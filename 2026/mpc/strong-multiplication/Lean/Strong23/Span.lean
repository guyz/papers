module
public import Strong23.Ordinary

/-! A monotone span program with one row per share coordinate. The target
is the secret column's unit vector. Arbitrary linear decoders give row-span
witnesses. Privacy rules out such witnesses on all other sets. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

structure SpanProgram (P K : Type) [Fintype P] [Field K] (q : Set P → Prop) where
  rowIds : P → Type
  finiteRows : ∀ p, Fintype (rowIds p)
  colIds : Type
  finiteCols : Fintype colIds
  target : colIds → K
  rows : ∀ p, rowIds p → colIds → K
  computes : ∀ E : Set P, q E ↔
    ∃ c : ∀ p : E, rowIds p.val → K, ∀ j,
      (∑ p : E, ∑ i, c p i * rows p.val i j) = target j

attribute [instance] SpanProgram.finiteRows SpanProgram.finiteCols
variable {P K : Type} [Field K] {q : Set P → Prop}
def SpanProgram.size [Fintype P] (m : SpanProgram P K q) : ℕ :=
  ∑ p, card (m.rowIds p)

theorem dualCoordinates {E : Type} {I : E → Type} [Fintype E] [∀ p, Fintype (I p)]
    (R : ((p : E) → I p → K) →ₗ[K] K) :
    ∃ c : (p : E) → I p → K, ∀ v, (∑ p, ∑ i, c p i * v p i) = R v := by
  let basis (p : E) (i : I p) : (x : E) → I x → K :=
    Pi.single p (Pi.single i (1 : K) : I p → K)
  refine ⟨fun p i => R (basis p i), fun v => ?_⟩
  have e : (∑ p, ∑ i, v p i • basis p i) = v := by
    funext p i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single p]
    · simp [basis, Pi.single_apply]
    · intro x _ hx
      simp [basis, Pi.single_eq_of_ne (Ne.symm hx)]
    · simp
  conv_rhs => rw [← e]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => mul_comm _ _

namespace Ordinary
variable (d : Ordinary P K q)

def columns : (Option d.Coins → K) →ₗ[K] ((p : P) → d.I p → K) :=
  d.give.comp ({
    toFun := fun v => (v none,fun i => v (some i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : (Option d.Coins → K) →ₗ[K] (K × (d.Coins → K)))

def row (p : P) (i : d.I p) (j : Option d.Coins) : K :=
  d.columns (Pi.single j 1) p i

theorem dot (p : P) (i : d.I p) (v : Option d.Coins → K) :
    (∑ j, v j * d.row p i j) = d.columns v p i := by
  have e : (∑ j, v j • (Pi.single j 1 : Option d.Coins → K)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e]
  simp only [row, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable [Fintype P]

theorem spanIff (E : Set P) : q E ↔
    ∃ c : ∀ p : E, d.I p.val → K, ∀ j : Option d.Coins,
      (∑ p : E, ∑ i, c p i * d.row p.val i j) = if j = none then 1 else 0 := by
  constructor
  · intro h
    obtain ⟨R,hR⟩ := d.recon E h
    obtain ⟨c,hc⟩ := dualCoordinates R
    refine ⟨c, fun j => ?_⟩
    rw [hc (fun p i => d.row p.val i j)]
    change R (fun p => d.give ((Pi.single j (1 : K) : Option d.Coins → K) none,
      fun i => (Pi.single j (1 : K) : Option d.Coins → K) (some i)) p.val) = _
    rw [hR]
    simp [Pi.single_apply,eq_comm]
  · rintro ⟨c,hc⟩
    by_contra hn
    obtain ⟨e,he⟩ := d.privacy E hn 1 0
    let v : Option d.Coins → K := fun j => Option.elim j 1 (fun i => -e 0 i)
    have zero (p : E) : d.columns v p.val = 0 := by
      have de : (v none,fun i => v (some i)) = ((1,0) - (0,e 0) : K × (d.Coins → K)) := by
        ext <;> simp [v]
      change d.give (v none,fun i => v (some i)) p.val = 0
      rw [de, map_sub, Pi.sub_apply, he 0 _ p.property, sub_self]
    have x : (∑ j, v j * ∑ p : E, ∑ i, c p i * d.row p.val i j) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [mul_left_comm (v _) (c p i), ← Finset.mul_sum, d.dot, zero,
        Pi.zero_apply, mul_zero]
    simp [hc, v, mul_ite] at x

def msp : SpanProgram P K q where
  rowIds := d.I
  finiteRows := d.finI
  colIds := Option d.Coins
  finiteCols := inferInstance
  target j := if j = none then 1 else 0
  rows := d.row
  computes := d.spanIff

theorem msp_size : d.msp.size = d.size := rfl

end Ordinary
end Strong23
