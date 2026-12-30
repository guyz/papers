module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! Polynomial substitution and recovery from a table of broadcasts. -/
noncomputable section
open Finset Module
namespace IndexDegree
variable {F Y I X : Type*} [Field F]

/-- Degree of a polynomial expression. The weakening rule allows any upper bound. -/
inductive Degree : ℕ → ((X → F) → F) → Prop where
  | const (c : F) : Degree 0 (fun _ => c)
  | input (x : X) : Degree 1 (fun z => z x)
  | plus {n : ℕ} {f g : (X → F) → F} : Degree n f → Degree n g → Degree n (fun z => f z + g z)
  | times {m n : ℕ} {f g : (X → F) → F} :
      Degree m f → Degree n g → Degree (m+n) (fun z => f z * g z)
  | weaken {m n : ℕ} {f : (X → F) → F} : m ≤ n → Degree m f → Degree n f

def mon (e : I → Y → F) (s : Finset I) : Y → F := ∏ i ∈ s, e i

def layer (e : I → Y → F) (A : Finset (Finset I)) : Submodule F (Y → F) :=
  Submodule.span F (Set.range (fun s : ↥A => mon e s.val))

theorem size_layer (e : I → Y → F) (A : Finset (Finset I)) :
    finrank F (layer e A) ≤ A.card := by
  have h := finrank_range_le_card (R := F) (fun s : ↥A => mon e s.val)
  rw [Fintype.card_coe] at h
  exact h

theorem atom {e : I → Y → F} {A : Finset (Finset I)} {s : Finset I} (hs : s ∈ A) :
    mon e s ∈ layer e A :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨s,hs⟩,rfl⟩)

theorem nest {e : I → Y → F} {A B : Finset (Finset I)} (h : A ⊆ B) :
    layer e A ≤ layer e B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact atom (h s.property)

variable [DecidableEq I]

theorem prod_layer {e : I → Y → F} (he : ∀ i, e i * e i = e i)
    {A B C : Finset (Finset I)}
    (h : ∀ s ∈ A, ∀ t ∈ B, s ∪ t ∈ C)
    {f g : Y → F} (hf : f ∈ layer e A) (hg : g ∈ layer e B) :
    f * g ∈ layer e C := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ layer e C)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    have idem (u : Finset I) : mon e u * mon e u = mon e u := by
      simp only [mon, ← prod_mul_distrib, he]
    have hm : mon e (s.val ∪ t.val) * mon e (s.val ∩ t.val) = mon e s.val * mon e t.val :=
      prod_union_inter
    have idu : mon e (s.val ∪ t.val) * mon e (s.val ∩ t.val) = mon e (s.val ∪ t.val) := by
      have hi : s.val ∩ t.val ⊆ s.val ∪ t.val := inter_subset_left.trans subset_union_left
      have hx : mon e ((s.val ∪ t.val) \ (s.val ∩ t.val)) * mon e (s.val ∩ t.val) =
          mon e (s.val ∪ t.val) := prod_sdiff hi
      rw [← hx, mul_assoc, idem]
    rw [← hm, idu]
    exact atom (h _ s.property _ t.property)
  · intros; rw [zero_mul]; exact zero_mem _
  · intros; rw [mul_zero]; exact zero_mem _
  · intro x y z _ _ _ hx hy; rw [add_mul]; exact add_mem hx hy
  · intro x y z _ _ _ hy hz; rw [mul_add]; exact add_mem hy hz
  · intro c x y _ _ hx; rw [smul_mul_assoc]; exact (layer e C).smul_mem c hx
  · intro c x y _ _ hy; rw [mul_smul_comm]; exact (layer e C).smul_mem c hy

/-- Substituting functions supported on level one in a degree-t expression lands at level t. -/
theorem substitute (e : I → Y → F) (he : ∀ i, e i * e i = e i)
    (A : ℕ → Finset (Finset I)) (empty : ∅ ∈ A 0)
    (inc : ∀ {i j}, i ≤ j → A i ⊆ A j)
    (join : ∀ i j, ∀ s ∈ A i, ∀ t ∈ A j, s ∪ t ∈ A (i+j))
    (z : Y → X → F) (hz : ∀ x, (fun y => z y x) ∈ layer e (A 1))
    {t : ℕ} {f : (X → F) → F} (hf : Degree t f) :
    (fun y => f (z y)) ∈ layer e (A t) := by
  induction hf with
  | const c =>
    have hc := (layer e (A 0)).smul_mem c (atom empty)
    have hc' : (fun _ : Y => c) = c • mon e ∅ := by ext; simp [mon]
    rw [hc']
    exact hc
  | input x => exact hz x
  | plus _ _ ih jh => exact add_mem ih jh
  | times _ _ ih jh => exact prod_layer he (join _ _) ih jh
  | weaken h _ ih => exact nest (inc h) ih

variable [Fintype Y]

/-- The finite-field zero-error bound, for arbitrary recovery maps on the rows. -/
theorem exact_table [Fintype F] {b l : ℕ} (W : Submodule F (Y → F))
    (T : (Y → Fin b → F) → Fin l → Y → F)
    (lies : ∀ x j, T x j ∈ W)
    (D : Y → (Fin l → F) → Fin b → F) (correct : ∀ y h, D y (fun j => T h j y) = h y) :
    b * Fintype.card Y ≤ finrank F W * l := by
  classical
  let U : (Y → Fin b → F) → Fin l → W := fun x j => ⟨T x j, lies x j⟩
  have inj : Function.Injective U := by
    intro f g eq
    funext y
    have hh : (fun j => T f j y) = fun j => T g j y :=
      funext fun j => congrFun (congrArg Subtype.val (congrFun eq j)) y
    rw [← correct y f, ← correct y g, hh]
  have hc := Fintype.card_le_of_injective U inj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Module.card_eq_pow_finrank (K := F) (V := W), ← pow_mul, ← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hc

/-- The linear table bound also holds over infinite fields. -/
theorem linear_table {b l : ℕ} (W : Submodule F (Y → F))
    (T : (Y → Fin b → F) →ₗ[F] (Fin l → W))
    (D : Y → (Fin l → F) → Fin b → F)
    (correct : ∀ y h, D y (fun j => (T h j).val y) = h y) :
    b * Fintype.card Y ≤ finrank F W * l := by
  have inj : Function.Injective T := by
    intro f g eq
    funext y
    rw [← correct y f, ← correct y g, eq]
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa [finrank_pi_fintype, Nat.mul_comm] using h
section bounded
variable [Fintype I]

def caps (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : Finset (Finset I) :=
  univ.filter (fun s : Finset I => s.card ≤ n)

@[simp] theorem in_caps {s : Finset I} {k : ℕ} :
    s ∈ caps I k ↔ s.card ≤ k := by simp [caps]

theorem combine {j k : ℕ} (s : Finset I) (hs : s ∈ caps I j) (t : Finset I)
    (ht : t ∈ caps I k) : s ∪ t ∈ caps I (j+k) :=
  in_caps.mpr ((card_union_le s t).trans (Nat.add_le_add (in_caps.mp hs) (in_caps.mp ht)))

omit [Fintype Y] in
theorem low_one (e : I → Y → F) (k : ℕ) :
    (fun _ : Y => (1 : F)) ∈ layer e (caps I k) := by
  have h : mon e ∅ ∈ layer e (caps I k) := atom (by simp)
  simp only [mon, prod_empty] at h
  exact h

omit [Fintype Y] in
theorem low_atom (e : I → Y → F) (i : I) : e i ∈ layer e (caps I 1) := by
  have h : mon e {i} ∈ layer e (caps I 1) := atom (by simp)
  simpa only [mon,prod_singleton] using h

theorem pascal_sum (n c k : ℕ) :
    (n+c).choose (k+1) = n.choose (k+1) + ∑ u ∈ range c, (n+u).choose k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ', ih, sum_range_succ]
    omega

/- Multilinear support bound for a column of either binomial matrix. -/
omit [Fintype Y] in
theorem column (e : I → Y → ℕ) (he : ∀ i y, e i y = 0 ∨ e i y = 1)
    (s : Finset I) (a c k : ℕ) :
    (fun y => ((a + c * ∑ i ∈ s, e i y).choose k : F)) ∈
      layer (fun i y => (e i y : F)) (caps I k) := by
  let v := fun i y => (e i y : F)
  have hv : ∀ i, v i * v i = v i := by
    intro i
    ext y
    rcases he i y with h|h <;> simp [v,h]
  induction s using Finset.induction_on generalizing a k with
  | empty =>
    have h := (layer v (caps I k)).smul_mem (a.choose k : F) (low_one v k)
    simpa [v,Pi.smul_def] using h
  | @insert i s hi ih =>
    cases k with
    | zero => simp only [Nat.choose_zero_right, Nat.cast_one]; exact low_one v _
    | succ k =>
      let w : Y → ℕ := fun y => ∑ j ∈ s, e j y
      let f (a k : ℕ) := fun y => ((a + c*w y).choose k : F)
      have hg : (∑ u ∈ range c, f (a+u) k) ∈ layer v (caps I k) :=
        (layer v (caps I k)).sum_mem (fun u _ => ih (a+u) k)
      have hprod := prod_layer hv combine hg (low_atom v i)
      have eq : (fun y => ((a + c * ∑ j ∈ insert i s, e j y).choose (k+1) : F)) =
          f a (k+1) + (∑ u ∈ range c, f (a+u) k) * v i := by
        ext y
        rw [sum_insert hi, Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
        change ((a+c*(e i y + w y)).choose (k+1) : F) = _
        rcases he i y with h|h
        · simp [h, f, v]
        · rw [h, Nat.mul_add, Nat.mul_one, show a+(c+c*w y) = (a+c*w y)+c by omega,
              pascal_sum, Nat.cast_add, Nat.cast_sum]
          simp only [f,v,h,Nat.cast_one,mul_one]
          congr 1
          apply sum_congr rfl
          intro u _
          rw [show a+c*w y+u = a+u+c*w y by omega]
      rw [eq]
      exact add_mem (ih a (k+1)) hprod

/-- A degree-t encoder on substituted inputs of degree m, with exact recovery on each
row, needs enough coordinates to represent b symbols at every row. -/
theorem graph_bound [Fintype F] {b l t m : ℕ}
    (e : I → Y → F) (he : ∀ i, e i * e i = e i)
    (z : (Y → Fin b → F) → Y → X → F)
    (hz : ∀ h x, (fun y => z h y x) ∈ layer e (caps I m))
    (E : Fin l → (X → F) → F) (deg : ∀ j, Degree t (E j))
    (D : Y → (Fin l → F) → Fin b → F)
    (ok : ∀ y h, D y (fun j => E j (z h y)) = h y) :
    b * Fintype.card Y ≤ (caps I (m*t)).card * l := by
  have lands (h : Y → Fin b → F) (j : Fin l) :
      (fun y => E j (z h y)) ∈ layer e (caps I (m*t)) := by
    apply substitute e he (fun k => caps I (m*k)) (by simp) _ _ (z h) _ (deg j)
    · intro i j hij s hs
      exact in_caps.mpr ((in_caps.mp hs).trans (Nat.mul_le_mul_left m hij))
    · intro i j s hs s' hs'
      rw [Nat.mul_add]
      exact combine s hs s' hs'
    · simpa only [Nat.mul_one] using hz h
  have hb := exact_table (layer e (caps I (m*t))) (fun h j y => E j (z h y)) lands D ok
  exact hb.trans (Nat.mul_le_mul_right l (size_layer e _))
end bounded

end IndexDegree
#print axioms IndexDegree.size_layer
#print axioms IndexDegree.substitute
#print axioms IndexDegree.exact_table
#print axioms IndexDegree.linear_table
#print axioms IndexDegree.column
#print axioms IndexDegree.graph_bound
