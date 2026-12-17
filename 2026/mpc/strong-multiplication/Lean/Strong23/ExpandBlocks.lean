module
public import Strong23.ExpandMatching

/-! The boundary of a cut as the sum of the costs of the black vertices in
each block. A block of cost zero lies on just one side of the cut. -/
@[expose] public section
namespace Strong23
namespace Expand
open Fintype

theorem cubic {H : Type} [Fintype H] [DecidableEq H] (g : Matching H) (v : Bool × H) :
    g.graph.boundary {v} = 3 := by
  have h (p : Equiv.Perm H) :
      (∑ k, Graph.passes {v} (false,k) (true,p k)) = 1 := by
    rcases v with ⟨_ | _, j⟩
    · simp [Graph.passes, ite_not]
    · simp [Graph.passes, ← Equiv.eq_symm_apply, ite_not]
  simp only [Graph.boundary, Matching.graph, h]

abbrev Site (L : ℕ) := Bool × Edge L
variable {L : ℕ}

def cost (s : Finset (Site L)) (x : Vec L) : ℕ :=
  ∑ u : Slot × Slot,
    (Graph.passes s (false,x,u) (true, (matching L).xy (x,u)) +
     Graph.passes s (false,x,u) (true, (matching L).xz (x,u)) +
     Graph.passes s (false,x,u) (true, (matching L).yz (x,u)))

theorem totalCost [NeZero L] (s : Finset (Site L)) :
    (∑ x, cost s x) = (matching L).graph.boundary s := by
  simp only [cost, Graph.boundary, Matching.graph, Fintype.sum_prod_type, Finset.sum_add_distrib]

theorem noPass {A : Type} [DecidableEq A] (s : Finset A) (x y : A) :
    Graph.passes s x y = 0 ↔ (x ∈ s ↔ y ∈ s) := by
  simp [Graph.passes]

theorem uncut {s : Finset (Site L)} {x : Vec L} (h : cost s x = 0) (i j : Slot) :
    ((false,x,i,j) ∈ s ↔ (true,diagonal (x,i,j)) ∈ s) ∧
    ((false,x,i,j) ∈ s ↔ (true,x,i+1,j) ∈ s) ∧
    ((false,x,i,j) ∈ s ↔ (true,x,i,j+1) ∈ s) := by
  unfold cost at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
    (i,j) (Finset.mem_univ _)
  simpa [Nat.add_eq_zero_iff, noPass, matching, and_assoc] using h'

/-- A uniformity argument internal to a block. XZ and YZ identify black
vertices with the same sum of indices. The off-diagonal XY edges suffice
to identify each nonzero sum with the preceding one. -/
theorem blockConstant (B W : Slot → Slot → Prop)
    (a : ∀ i j, i ≠ j → (B i j ↔ W i j))
    (b : ∀ i j, B i j ↔ W (i+1) j)
    (c : ∀ i j, B i j ↔ W i (j+1)) (i j : Slot) :
    (B i j ↔ B 0 0) ∧ (W i j ↔ B 0 0) := by
  have slide (n : ℕ) (k : Slot) : B k n ↔ B (k+n) 0 := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, b k ((n : Slot)+1), ← c (k+1) n]
      simpa [add_assoc, add_comm, add_left_comm] using ih (k+1)
  have link (n : ℕ) : B n 0 ↔ B 0 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      by_cases h : (n : Slot) + 1 = 0
      · rw [h]
      · exact (a _ _ h).trans ((b n 0).symm.trans ih)
  have black (u v : Slot) : B u v ↔ B 0 0 := by
    have h := (slide v.val u).trans (by
      simpa using link (u+v).val : B (u + (v.val : Slot)) 0 ↔ B 0 0)
    simpa using h
  refine ⟨black i j, ?_⟩
  simpa using (c i (j-1)).symm.trans (black i (j-1))

theorem uniformBlock {s : Finset (Site L)} {x : Vec L} (h : cost s x = 0)
    (color : Bool) (i j : Slot) : (color,x,i,j) ∈ s ↔ (false,x,0,0) ∈ s := by
  have he := blockConstant (fun a b => (false,x,a,b) ∈ s) (fun a b => (true,x,a,b) ∈ s)
    (fun a b e => by simpa [diagonal, e] using (uncut h a b).1)
    (fun a b => (uncut h a b).2.1) (fun a b => (uncut h a b).2.2) i j
  cases color
  · exact he.1
  · exact he.2

variable [NeZero L]

/-- Project to the base by sampling the same black vertex of each block. -/
def sample (s : Finset (Site L)) : Finset (Vec L) :=
  Finset.univ.filter fun x => (false,x,0,0) ∈ s

theorem sampleFlux (s : Finset (Site L)) (i : Slot) :
    flux (sample s) (step i) ≤ 2 * (matching L).graph.boundary s := by
  have h (x : Vec L) :
      Graph.passes (sample s) x (step i x) ≤ cost s x + cost s (step i x) := by
    by_cases h₀ : cost s x + cost s (step i x) = 0
    · obtain ⟨hx, hy⟩ := Nat.add_eq_zero_iff.mp h₀
      rw [h₀, Nat.le_zero, noPass]
      simp only [sample, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← uniformBlock hx false i i, ← uniformBlock hy true (partner i) (partner i)]
      simpa [diagonal] using (uncut hx i i).1
    · unfold Graph.passes
      split <;> omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib, Equiv.sum_comp (step i) (cost s), totalCost, ← two_mul] at hs
  exact hs

def load (s : Finset (Site L)) (x : Vec L) : ℕ :=
  ∑ c : Bool, ∑ i : Slot, ∑ j : Slot, if (c,x,i,j) ∈ s then 1 else 0

theorem totalLoad (s : Finset (Site L)) : (∑ x, load s x) = s.card := by
  have e : (∑ v : Site L, if v ∈ s then 1 else 0) = s.card := by simp
  unfold load
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type] at e
  have r (c : Bool) :
      (∑ k : Edge L, if (c,k) ∈ s then 1 else 0) =
      ∑ x : Vec L, ∑ i : Slot, ∑ j : Slot, if (c,x,i,j) ∈ s then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _
  simp only [r] at e
  exact e

theorem loadBounds (s : Finset (Site L)) (x : Vec L) :
    load s x ≤ 128 * (if x ∈ sample s then 1 else 0) + 128 * cost s x ∧
    128 * (if x ∈ sample s then 1 else 0) ≤ load s x + 128 * cost s x := by
  by_cases h : cost s x = 0
  · simp only [load, uniformBlock h, h, sample, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.sum_const, Finset.card_univ, card_bool, ZMod.card, smul_eq_mul]
    omega
  · have b : load s x ≤ 128 := by
      calc
        _ ≤ ∑ _ : Bool, ∑ _ : Slot, ∑ _ : Slot, (1 : ℕ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by split <;> omega
        _ = _ := by simp [ZMod.card]
    split <;> omega

theorem sampleSize (s : Finset (Site L)) :
    s.card ≤ 128 * (sample s).card + 128 * (matching L).graph.boundary s ∧
    128 * (sample s).card ≤ s.card + 128 * (matching L).graph.boundary s := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (loadBounds s x).1)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (loadBounds s x).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, totalCost, totalLoad,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Expand
end Strong23
