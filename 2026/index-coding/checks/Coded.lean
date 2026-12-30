module

public import Graph

@[expose] public section

/-! Direct and difference observations on blocks indexed by receivers.
The polynomial and linear statements both allow arbitrary decoding. -/
namespace Coded
open Finset IndexDegree Module

variable {Y J P F : Type*} [Field F] [DecidableEq P] {b l : ℕ}
abbrev Data (Y J : Type*) (b : ℕ) (F : Type*) := Y × J × Fin b → F
abbrev Info (Y J : Type*) (b : ℕ) (F : Type*) :=
  Data Y J b F × (Y × J × J × Fin b → F)

def observe (w : J → Y → P) (y : Y) (z : Data Y J b F) : Info Y J b F :=
  (fun ⟨x,j,i⟩ => if w j x = w j y then 0 else z (x,j,i),
   fun ⟨x,j,k,i⟩ => if w j x = w j y ∧ w k x = w k y
     then z (x,j,i) - z (x,k,i) else 0)

def shift (w : J → Y → P) (u : Y → Fin b → F) (y : Y) : Data Y J b F :=
  fun ⟨x,j,i⟩ => if w j x = w j y then u x i else 0

theorem invisible (w : J → Y → P) (u : Y → Fin b → F) (y : Y) :
    observe w y (shift w u y) = 0 := by
  apply Prod.ext
  · funext ⟨x,j,i⟩
    by_cases h : w j x = w j y <;> simp [observe,shift,h]
  · funext ⟨x,j,k,i⟩
    by_cases h : w j x = w j y <;> by_cases g : w k x = w k y <;> simp [observe,shift,h,g]

variable [Fintype Y] [Fintype J]

/-- A product of restriction indicators either vanishes or specifies one common
pattern on each of at most t restrictions. The count also allows unrealized patterns. -/
theorem patterns [DecidableEq J] [Fintype P] (t : ℕ) (w : J → Y → P) :
    finrank F (layer (fun (r : J × P) (y : Y) => if r.2 = w r.1 y then (1 : F) else 0)
        (caps (J × P) t)) ≤
      ∑ a ∈ range (t+1), (Fintype.card J).choose a * Fintype.card P ^ a := by
  classical
  let L := Σ s : ↥(caps J t), ↥s.val → P
  let gen : L → Y → F := fun p y =>
    if ∀ i : ↥p.1.val, p.2 i = w i.val y then 1 else 0
  let e : J × P → Y → F := fun r y => if r.2 = w r.1 y then 1 else 0
  have prod (s : Finset (J × P)) (y : Y) :
      mon e s y = if ∀ r ∈ s, r.2 = w r.1 y then 1 else 0 := by
    unfold mon
    simp only [Finset.prod_apply]
    split
    next yes => exact prod_eq_one (fun r hr => ite_eq_left (yes r hr))
    next no =>
      push Not at no
      obtain ⟨r,hr,ne⟩ := no
      exact prod_eq_zero hr (ite_eq_right ne)
  have sub : layer e (caps (J × P) t) ≤ Submodule.span F (Set.range gen) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,hs⟩,rfl⟩
    change mon e s ∈ _
    by_cases ex : ∃ y, ∀ r ∈ s, r.2 = w r.1 y
    · obtain ⟨z,hz⟩ := ex
      let U := s.image Prod.fst
      have hu : U ∈ caps J t := in_caps.mpr (card_image_le.trans (in_caps.mp hs))
      apply Submodule.subset_span
      exact Set.mem_range.mpr ⟨⟨⟨U,hu⟩, fun j => w j.val z⟩,by
        ext y
        rw [prod]
        have iff : (∀ j : ↥U, w j.val z = w j.val y) ↔ ∀ r ∈ s, r.2 = w r.1 y := by
          constructor
          · exact fun h r hr => (hz r hr).trans (h ⟨r.1,mem_image_of_mem _ hr⟩)
          · intro h j
            obtain ⟨r,hr,eq⟩ := mem_image.mp j.property
            rw [← eq]
            exact (hz r hr).symm.trans (h r hr)
        simp only [gen,iff]⟩
    · have z : mon e s = 0 := by
        ext y
        rw [prod,ite_eq_right (fun h => ex ⟨y,h⟩)]
        rfl
      rw [z]
      exact Submodule.zero_mem _
  refine (Submodule.finrank_mono sub).trans ((finrank_range_le_card (R := F) gen).trans ?_)
  let sets := fun j => powersetCard j (univ : Finset J)
  have eq : caps J t = (range (t+1)).biUnion sets := by
    ext u
    simp [sets]
  have disj : (↑(range (t+1)) : Set ℕ).PairwiseDisjoint sets := by
    intro j _ l _ ne
    exact disjoint_left.mpr fun _ hu hv =>
      ne ((mem_powersetCard.mp hu).2.symm.trans (mem_powersetCard.mp hv).2)
  apply le_of_eq
  simp only [L,Fintype.card_sigma,Fintype.card_fun,Fintype.card_coe]
  rw [sum_coe_sort (caps J t) (fun s => Fintype.card P ^ s.card),eq,sum_biUnion disj]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ _s ∈ sets a, Fintype.card P ^ a := sum_congr rfl (fun s hs => by
      rw [(mem_powersetCard.mp hs).2])
    _ = _ := by simp [sets]

/-- The finite zero-error bound for w equal to the restriction at each leaf. -/
theorem polynomial [Fintype P] [Fintype F] {t : ℕ} (w : J → Y → P) (own : Y → J)
    (E : Fin l → Data Y J b F → F) (deg : ∀ j, Degree t (E j))
    (D : Y → (Fin l → F) → Info Y J b F → Fin b → F)
    (ok : ∀ y z, D y (fun j => E j z) (observe w y z) = fun i => z (y,own y,i)) :
    b * Fintype.card Y ≤ (∑ a ∈ range (t+1),
      (Fintype.card J).choose a * Fintype.card P ^ a) * l := by
  classical
  let e : J × P → Y → F := fun r y => if r.2 = w r.1 y then 1 else 0
  have idem (r : J × P) : e r * e r = e r := by
    ext y
    simp only [e, Pi.mul_apply]
    split <;> simp
  have low (u : Y → Fin b → F) (r : Y × J × Fin b) :
      (fun y => shift w u y r) ∈ layer e (caps (J × P) 1) := by
    rcases r with ⟨x,j,i⟩
    have mem := (layer e (caps (J × P) 1)).smul_mem (u x i) (low_atom e (j,w j x))
    have eq : (fun y => shift w u y (x,j,i)) = u x i • e (j,w j x) := by
      ext y
      simp [e,shift]
    rw [eq]
    exact mem
  have hit (y : Y) (u : Y → Fin b → F) :
      D y (fun j => E j (shift w u y)) 0 = u y := by
    simpa only [invisible,shift,ite_true] using ok y (shift w u y)
  have cols (u : Y → Fin b → F) (j : Fin l) :
      (fun y => E j (shift w u y)) ∈ layer e (caps (J × P) t) := by
    apply substitute e idem (caps (J × P)) (by simp) _ _ (shift w u) (low u) (deg j)
    · intro i j hij s hs
      exact in_caps.mpr ((in_caps.mp hs).trans hij)
    · intro i j
      exact combine
  have h := exact_table (layer e (caps (J × P) t))
    (fun u j y => E j (shift w u y)) cols (fun y v => D y v 0) hit
  exact h.trans (Nat.mul_le_mul_right l (patterns t w))

/-- For linear encoders the dimension bound holds over an arbitrary field. -/
theorem linear (w : J → Y → P) (own : Y → J) (W : Submodule F (Y → F))
    (hits : ∀ j x, (fun y => if w j x = w j y then (1 : F) else 0) ∈ W)
    (E : Fin l → Data Y J b F →ₗ[F] F)
    (D : Y → (Fin l → F) → Info Y J b F → Fin b → F)
    (ok : ∀ y z, D y (fun j => E j z) (observe w y z) = fun i => z (y,own y,i)) :
    b * Fintype.card Y ≤ finrank F W * l := by
  classical
  let X := Y × J × Fin b
  have low (u : Y → Fin b → F) (r : X) : (fun y => shift w u y r) ∈ W := by
    rcases r with ⟨x,j,i⟩
    have mem := W.smul_mem (u x i) (hits j x)
    simpa [shift,Pi.smul_def] using mem
  have lands (u : Y → Fin b → F) (j : Fin l) : (fun y => E j (shift w u y)) ∈ W := by
    let unit : X → Data Y J b F := fun r a => if a = r then 1 else 0
    have expand (v : Data Y J b F) : v = ∑ r : X, v r • unit r := by
      ext a
      simp only [Data,Finset.sum_apply]
      simp [unit]
    have eq : (fun y => E j (shift w u y)) =
        ∑ r : X, E j (unit r) • (fun y => shift w u y r) := by
      ext y
      rw [expand (shift w u y),map_sum]
      simp only [Finset.sum_apply]
      apply sum_congr rfl
      intro r _
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [eq]
    exact W.sum_mem (fun r _ => W.smul_mem _ (low u r))
  let T : (Y → Fin b → F) →ₗ[F] (Fin l → W) :=
    { toFun := fun u j => ⟨fun y => E j (shift w u y),lands u j⟩
      map_add' := by
        intro u v
        funext j
        apply Subtype.ext
        funext y
        change E j (shift w (u+v) y) = E j (shift w u y) + E j (shift w v y)
        rw [← map_add]
        congr 1
        funext ⟨x,k,i⟩
        by_cases h : w k x = w k y <;> simp [shift,h]
      map_smul' := by
        intro r u
        funext j
        apply Subtype.ext
        funext y
        change E j (shift w (r • u) y) = r • E j (shift w u y)
        rw [← map_smul]
        congr 1
        funext ⟨x,k,i⟩
        simp [shift] }
  apply linear_table W T (fun y v => D y v 0)
  intro y u
  change D y (fun j => E j (shift w u y)) 0 = u y
  simpa only [invisible,shift,ite_true] using ok y (shift w u y)

end Coded
#print axioms Coded.polynomial
#print axioms Coded.linear
