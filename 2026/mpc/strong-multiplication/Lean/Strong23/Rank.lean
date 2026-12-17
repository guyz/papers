module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose

/-! Two-mode factorization of the contracted witness. No slice-rank theorem is needed. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {K X Y Z P S I D : Type} [Field K]

def Cost (M : X → Y → K) (n : ℕ) : Prop :=
  ∃ f : X → Fin n → K, ∃ g : Y → Fin n → K, ∀ x y, M x y = ∑ i, f x i * g y i

theorem factors [Fintype I] (f : X → I → K) (g : Y → I → K) :
    Cost (fun x y => ∑ i, f x i * g y i) (card I) := by
  let e := Fintype.equivFin I
  refine ⟨fun x i => f x (e.symm i), fun y i => g y (e.symm i), fun x y => ?_⟩
  exact (Equiv.sum_comp e.symm (fun i => f x i * g y i)).symm

theorem Cost.flip {M : X → Y → K} {n} (h : Cost M n) :
    Cost (fun y x => M x y) n := by
  obtain ⟨f,g,e⟩ := h
  exact ⟨g,f,fun y x => (e x y).trans (Fintype.sum_congr _ _ fun i => mul_comm _ _)⟩

theorem combine [Fintype P] (U : P → X → Y → K) (n : P → ℕ)
    (h : ∀ p, Cost (U p) (n p)) : Cost (fun x y => ∑ p, U p x y) (∑ p, n p) := by
  choose f g hfg using h
  have w := factors (I := Σ p, Fin (n p)) (fun x i => f i.1 x i.2) (fun y i => g i.1 y i.2)
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, hfg] using w

def bil [Fintype I] (f g : I → K) (c : I → I → K) : K :=
  ∑ a, ∑ b, f a * g b * c a b

theorem bilSwap [Fintype I] (f g : I → K) (c : I → I → K) :
    bil f g c = bil g f (fun j i => c i j) := by
  unfold bil
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by ring

def Slice (W : X → Y → Z → K) : Prop :=
  (∃ u : X → K, ∃ v : Y → Z → K, ∀ x y z, W x y z = u x * v y z) ∨
  (∃ u : Y → K, ∃ v : X → Z → K, ∀ x y z, W x y z = u y * v x z)

theorem leftCost [Fintype I] [Fintype Z] (u : X → K) (v : Y → Z → K)
    (f : X → I → K) (g : Y → I → K) (c : Z → I → I → K) :
    Cost (fun x y => ∑ z, u x * v y z * bil (f x) (g y) (c z)) (card I) := by
  let L := fun x a => u x * f x a
  let R := fun y a => ∑ z, ∑ b, v y z * g y b * c z a b
  have eq : (fun x y => ∑ z, u x * v y z * bil (f x) (g y) (c z)) =
      (fun x y => ∑ a, L x a * R y a) := by
    funext x y
    simp only [L, R, bil, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun z =>
      Fintype.sum_congr _ _ fun b => by ring
  rw [eq]
  exact factors L R

theorem sliceCost [Fintype I] [Fintype Z] {W : X → Y → Z → K}
    (h : Slice W) (f : X → I → K) (g : Y → I → K) (c : Z → I → I → K) :
    Cost (fun x y => ∑ z, W x y z * bil (f x) (g y) (c z)) (card I) := by
  rcases h with ⟨u,v,hu⟩ | ⟨u,v,hu⟩
  · simp only [hu]
    exact leftCost u v f g c
  · have w := (leftCost u v g f (fun z j i => c z i j)).flip
    simp only [hu]
    conv => lhs; ext x y; arg 2; ext z; rw [bilSwap]
    exact w

/-- Local validity is needed only where the player's contribution can be nonzero. -/
theorem localCost [Fintype I] [Fintype Z] {T : Type} [Fintype T]
    (W : X → Y → Z → K) (f : X → I → K) (g : Y → I → K) (c : Z → I → I → K)
    (V : T → X → Y → Z → K) (hs : ∀ t, Slice (V t))
    (eq : ∀ x y z, bil (f x) (g y) (c z) ≠ 0 → W x y z = ∑ t, V t x y z) :
    Cost (fun x y => ∑ z, W x y z * bil (f x) (g y) (c z)) (card T * card I) := by
  let U := fun t x y => ∑ z, V t x y z * bil (f x) (g y) (c z)
  have h := combine U (fun _ => card I) (fun t => sliceCost (hs t) f g c)
  have w : (fun x y => ∑ z, W x y z * bil (f x) (g y) (c z)) =
      (fun x y => ∑ t, U t x y) := by
    funext x y
    unfold U
    rw [Finset.sum_comm (f := fun t z => V t x y z * bil (f x) (g y) (c z))]
    refine Fintype.sum_congr _ _ fun z => ?_
    by_cases hb : bil (f x) (g y) (c z) = 0
    · simp [hb]
    · rw [eq x y z hb, Finset.sum_mul]
  rw [w]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using h

theorem Cost.lower [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]
    {M : X → Y → K} {n} (c : Cost M n)
    (L : D → X → K) (R : D → Y → K)
    (proj : ∀ i j, (∑ x, ∑ y, L i x * R j y * M x y) = if i = j then 1 else 0) :
    card D ≤ n := by
  obtain ⟨f,g,hfg⟩ := c
  let A : Matrix D (Fin n) K := Matrix.of fun i t => ∑ x, L i x * f x t
  let B : Matrix (Fin n) D K := Matrix.of fun t j => ∑ y, R j y * g y t
  have ab : A * B = 1 := by
    ext i j
    rw [Matrix.one_apply, ← proj, Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply, hfg, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro x
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun y => Fintype.sum_congr _ _ fun t => by ring
  have le := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  simpa only [ab, Matrix.rank_one, Fintype.card_fin] using le


theorem Slice.extend {W : X → Y → Z → K} (h : Slice W) :
    Slice (fun (x : X × S) (y : Y × S) z => W x.1 y.1 z) := by
  rcases h with ⟨u,v,h⟩ | ⟨u,v,h⟩
  · exact Or.inl ⟨fun x => u x.1, fun y => v y.1, fun _ _ _ => h _ _ _⟩
  · exact Or.inr ⟨fun y => u y.1, fun x => v x.1, fun _ _ _ => h _ _ _⟩

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype D] [DecidableEq D]
  [Fintype S] [DecidableEq S] [Fintype P]

/-- The projection of a contracted witness costs its full dimension times the
number of independent secret coordinates. The players may have different sizes. -/
theorem packedBound {T : Type} [Fintype T] {I : P → Type} [∀ p, Fintype (I p)]
    (W : X → Y → Z → K) (L : D → X → K) (R : D → Y → K)
    (proj : ∀ i j, (∑ x, ∑ y, L i x * R j y * ∑ z, W x y z) = if i = j then 1 else 0)
    (f : ∀ p, X × S → I p → K) (g : ∀ p, Y × S → I p → K) (c : ∀ p, Z → I p → I p → K)
    (idn : ∀ (x : X × S) (y : Y × S) z, (∑ p, bil (f p x) (g p y) (c p z)) =
        if x.2 = y.2 then 1 else 0)
    (V : P → T → X → Y → Z → K) (hs : ∀ p t, Slice (V p t))
    (eq : ∀ p (x : X × S) (y : Y × S) z, bil (f p x) (g p y) (c p z) ≠ 0 →
        W x.1 y.1 z = ∑ t, V p t x.1 y.1 z) :
    card D * card S ≤ card T * ∑ p, card (I p) := by
  let U := fun p (x : X × S) (y : Y × S) =>
    ∑ z, W x.1 y.1 z * bil (f p x) (g p y) (c p z)
  have hp : ∀ p, Cost (U p) (card T * card (I p)) := fun p =>
    localCost (fun x y => W x.1 y.1) (f p) (g p) (c p)
      (fun t x y => V p t x.1 y.1) (fun t => (hs p t).extend) (eq p)
  let L' := fun (i : D × S) (x : X × S) => if i.2 = x.2 then L i.1 x.1 else 0
  let R' := fun (i : D × S) (y : Y × S) => if i.2 = y.2 then R i.1 y.1 else 0
  rw [← Fintype.card_prod, Finset.mul_sum]
  apply (combine U _ hp).lower L' R'
  rintro ⟨i,k⟩ ⟨j,l⟩
  have e (x : X × S) (y : Y × S) : (∑ p, U p x y) =
      if x.2 = y.2 then ∑ z, W x.1 y.1 z else 0 := by
    unfold U
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, idn]
    split <;> simp_all only [mul_one, mul_zero, Finset.sum_const_zero]
  simp only [e, Fintype.sum_prod_type, L', R', ite_mul, zero_mul, mul_ite,
    mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq, Prod.mk.injEq]
  by_cases h : k = l
  · subst l
    simpa using proj i j
  · simp [h]

end Strong23
