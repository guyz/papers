import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/- Support lower bounds, one-sided decoder normalization, and
   induced cells in bipartite partial or perfect matchings. -/
namespace Point.Lower

theorem oneBit (d : Bool → Bool) (h0 : ∃ x, d x = false) (h1 : ∃ x, d x = true) :
    ∀ x, d x = (x ^^ d false) := by
  rcases h0 with ⟨x, hx⟩
  rcases h1 with ⟨y, hy⟩
  intro z
  cases x <;> cases y <;> cases z <;> simp_all

/-- Closure under single-coordinate flips forces the full cube. -/
theorem fullCube {I : Type} [Fintype I] [DecidableEq I] (S : (I → Bool) → Prop)
    (base : ∃ x, S x)
    (flip : ∀ x, S x → ∀ i, S (fun j => if j = i then !(x j) else x j))
    (y : I → Bool) : S y := by
  rcases base with ⟨x, hx⟩
  have all : ∀ s : Finset I, S (fun j => if j ∈ s then y j else x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert i s hi ih =>
      by_cases e : y i = x i
      · convert ih using 1
        funext j
        by_cases h : j = i <;> simp [h, e]
      · convert flip _ ih i using 1
        funext j
        by_cases h : j = i
        · subst j
          simp [hi]
          cases a : y i <;> cases b : x i <;> simp_all
        · simp [h]
  simpa using all Finset.univ

/-- Support-level privacy supplies a partner for each key and function.
After the decoder normalization, both sides attain every output string. -/
theorem oneBitSupport {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty A]
    (f : A → I → Bool) (g : B → I → Bool)
    (zeroA : ∀ a, ∃ b, f a = g b)
    (zeroB : ∀ b, ∃ a, f a = g b)
    (point : ∀ a i, ∃ b, g b = (fun j => if j = i then !(f a j) else f a j)) :
    Function.Surjective f ∧ Function.Surjective g := by
  have sf : Function.Surjective f := by
    intro y
    apply fullCube (fun x => ∃ a, f a = x) _ _ y
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨f a, a, rfl⟩
    · rintro _ ⟨a, rfl⟩ i
      obtain ⟨b, hb⟩ := point a i
      obtain ⟨a', ha'⟩ := zeroB b
      exact ⟨a', ha'.trans hb⟩
  refine ⟨sf, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := sf y
  obtain ⟨b, hb⟩ := zeroA a
  exact ⟨b, hb.symm⟩

section Pairing

variable {I A B X Y : Type} (R : I → A → B → Prop) (t : I)
    (f : A → X) (g : B → Y) (d : X → Y → Bool)
    (correct : ∀ i a b, R i a b → (d (f a) (g b) = true ↔ i = t))

include correct

theorem tupleEq (b : B) (a : I → A) (pairs : ∀ i, R i (a i) b) (j : I) :
    f (a j) = f (a t) ↔ j = t := by
  constructor
  · intro eq
    apply (correct j (a j) b (pairs j)).mp
    rw [eq]
    exact (correct t (a t) b (pairs t)).mpr rfl
  · rintro rfl
    rfl

/-- A cross edge between two edges of the same left-response cell can only
belong to the original target and must coincide with the first edge. -/
theorem inducedLeft
    (matching : ∀ a b c, R t a b → R t a c → b = c)
    {a a' : A} {b b' : B} {j : I}
    (first : R t a b) (second : R t a' b') (cell : f a = f a') (cross : R j a b') :
    j = t ∧ b = b' := by
  have hj : j = t := by
    apply (correct j a b' cross).mp
    rw [cell]
    exact (correct t a' b' second).mpr rfl
  subst j
  exact ⟨rfl, matching _ _ _ first cross⟩

theorem inducedRight
    (matching : ∀ a b c, R t a b → R t a c → b = c)
    {a : A} {b b' : B} {j : I}
    (first : R t a b) (cell : g b = g b') (cross : R j a b') :
    j = t ∧ b = b' := by
  have hj : j = t := by
    apply (correct j a b' cross).mp
    rw [← cell]
    exact (correct t a b first).mpr rfl
  subst j
  exact ⟨rfl, matching _ _ _ first cross⟩

end Pairing

section Perfect

variable {I A B X : Type} (perm : I → A ≃ B) (color : I → A → X)

/-- The induced condition says that an edge of any matching into a second
endpoint of the same cell has to be the cell edge at that right vertex.
Edge-disjointness turns edge equality into equality of targets. -/
theorem perfectDecoder
    (disjoint : ∀ i j a, perm i a = perm j a → i = j)
    (induced : ∀ t a a' j, color t a = color t a' → perm j a = perm t a' → a = a')
    (t j : I) (a : A) :
    color t a = color t ((perm t).symm (perm j a)) ↔ j = t := by
  constructor
  · intro same
    have e := induced t a _ j same ((perm t).apply_symm_apply _).symm
    apply disjoint j t a
    exact ((perm t).apply_symm_apply _).symm.trans (congrArg (perm t) e.symm)
  · rintro rfl
    rw [Equiv.symm_apply_apply]

end Perfect


section Law
variable {A B X Y Z : Type} [Fintype A] [Fintype B]
/-- Nonnegative joint masses restricted to the two full marginal supports. -/
structure Law (X A B : Type) [Fintype A] [Fintype B] where
  mass : Option X → A → B → ℝ
  nonneg : ∀ t a b, 0 ≤ mass t a b
  leftPos : ∀ a, 0 < ∑ b, mass none a b
  rightPos : ∀ b, 0 < ∑ a, mass none a b
  left : ∀ t a, ∑ b, mass t a b = ∑ b, mass none a b
  right : ∀ t b, ∑ a, mass t a b = ∑ a, mass none a b

variable (L : Law X A B)
def Law.edge (L : Law X A B) (i : Option X) (a : A) (b : B) := 0 < L.mass i a b

theorem Law.leftMate (L : Law X A B) (t : Option X) (a : A) : ∃ b, L.edge t a b := by
  by_contra! h
  have zero : ∑ b, L.mass t a b = 0 := by
    exact Finset.sum_eq_zero (fun b _ => le_antisymm (le_of_not_gt (h b)) (L.nonneg t a b))
  rw [L.left] at zero
  exact (L.leftPos a).ne' zero

theorem Law.rightMate (L : Law X A B) (t : Option X) (b : B) : ∃ a, L.edge t a b := by
  by_contra! h
  have zero : ∑ a, L.mass t a b = 0 := by
    exact Finset.sum_eq_zero (fun a _ => le_antisymm (le_of_not_gt (h a)) (L.nonneg t a b))
  rw [L.right] at zero
  exact (L.rightPos b).ne' zero

variable [Fintype X] [DecidableEq X]

def OK (L : Law X A B) (f : A → X → Y) (g : B → X → Z) (D : X → Y → Z → Bool) :=
  ∀ t a b, L.edge t a b → ∀ y, D y (f a y) (g b y) = decide (t = some y)

variable [Nonempty A] [Nonempty B]
theorem counting (f : A → X → Y) (g : B → X → Z) (D : X → Y → Z → Bool)
    (ok : OK L f g D) :
    Fintype.card X + 1 ≤ Fintype.card A ∧ Fintype.card X + 1 ≤ Fintype.card B := by
  have uniq (i j : Option X) (a : A) (b : B) (hi : L.edge i a b) (hj : L.edge j a b) :
      i = j := by
    have same (x : X) : (i = some x) ↔ (j = some x) := by
      have eq := (ok i a b hi x).symm.trans (ok j a b hj x)
      simpa using eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some x => exact (same x).mpr rfl
    | some x => exact ((same x).mp rfl).symm
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  choose u hu using (fun i => L.rightMate i b)
  choose v hv using (fun i => L.leftMate i a)
  rw [← Fintype.card_option]
  constructor
  · exact Fintype.card_le_of_injective u (fun i j e => uniq i j _ _ (hu i) (e.symm ▸ hu j))
  · exact Fintype.card_le_of_injective v (fun i j e => uniq i j _ _ (hv i) (e.symm ▸ hv j))

omit [Nonempty B] in
theorem binaryLower (f : A → X → Bool) (g : B → X → Z) (D : X → Bool → Z → Bool)
    (ok : OK L f g D) :
    2^(Fintype.card X) ≤ Fintype.card A ∧ 2^(Fintype.card X) ≤ Fintype.card B := by
  let g' := fun b y => D y false (g b y)
  have norm (b : B) (y : X) (x : Bool) : D y x (g b y) = (x ^^ g' b y) := by
    obtain ⟨a0,h0⟩ := L.rightMate none b
    obtain ⟨a1,h1⟩ := L.rightMate (some y) b
    refine oneBit (fun z => D y z (g b y)) ⟨f a0 y, ?_⟩ ⟨f a1 y, ?_⟩ x
    · simpa using ok none a0 b h0 y
    · simpa using ok (some y) a1 b h1 y
  have z (a : A) (b : B) (e : L.edge none a b) : f a = g' b := by
    funext y
    have aux := ok none a b e y
    rw [norm] at aux
    simpa using aux
  have pt (a : A) (i : X) :
      ∃ b, g' b = fun j => if j=i then !(f a j) else f a j := by
    obtain ⟨b,e⟩ := L.leftMate (some i) a
    refine ⟨b,?_⟩
    funext y
    have aux := ok (some i) a b e y
    rw [norm] at aux
    by_cases he : y=i
    · subst y
      cases h1 : f a i <;> cases h2 : g' b i <;> simp_all only [decide_true,ite_true,
        Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true]
    · have e' : f a y = g' b y := by simpa [Ne.symm he] using aux
      simpa [he] using e'.symm
  have za (a : A) : ∃ b, f a = g' b := by
    obtain ⟨b,e⟩ := L.leftMate none a
    exact ⟨b,z a b e⟩
  have zb (b : B) : ∃ a, f a = g' b := by
    obtain ⟨a,e⟩ := L.rightMate none b
    exact ⟨a,z a b e⟩
  obtain ⟨ff,gg⟩ := oneBitSupport f g' za zb pt
  have fa := Fintype.card_le_of_surjective f ff
  have gb := Fintype.card_le_of_surjective g' gg
  simpa [Fintype.card_fun] using And.intro fa gb

end Law
end Point.Lower
