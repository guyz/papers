import Std
/-!
One chosen branch of the later passes. A name can be copied into two
descendants (fork) or replaced by a weighted list of new names (edge).
The two children of a fork must receive the very same starting name.
An empty product has value one. All lists preserve multiplicities.
-/
namespace Slots
universe u v
variable {A : Type u} {I : Type v}

structure Ops (A : Type u) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_zero : ∀ x, add x zero = x

variable (o : Ops A)
def sum (xs : List A) := xs.foldr o.add o.zero

theorem appendSum (xs ys : List A) :
    sum o (xs ++ ys) = o.add (sum o xs) (sum o ys) := by
  induction xs with
  | nil => exact (o.zero_add _).symm
  | cons a l ih =>
    change o.add a (sum o (l ++ ys)) = o.add (o.add a (sum o l)) (sum o ys)
    rw [ih, o.add_assoc]

theorem scale (a : A) (xs : List A) :
    sum o (xs.map (o.mul a)) = o.mul a (sum o xs) := by
  induction xs with
  | nil => exact (o.mul_zero _).symm
  | cons x xs ih =>
    change o.add (o.mul a x) (sum o (xs.map (o.mul a))) = o.mul a (o.add x (sum o xs))
    rw [ih, o.mul_add]

def cross (xs ys : List A) := xs.flatMap fun x => ys.map (o.mul x)

theorem crossSum (xs ys : List A) :
    sum o (cross o xs ys) = o.mul (sum o xs) (sum o ys) := by
  induction xs with
  | nil => exact (o.zero_mul _).symm
  | cons a xs ih =>
    change sum o (ys.map (o.mul a) ++ cross o xs ys) =
        o.mul (o.add a (sum o xs)) (sum o ys)
    rw [appendSum, scale, ih, o.add_mul]

inductive Tree (A : Type u) (I : Type v)
  | leaf (bit : I → A)
  | unit
  | fork (left right : Tree A I)
  | edge (choices : I → List (A × I)) (child : Tree A I)

def terms : Tree A I → I → List A
  | .leaf f, i => [f i]
  | .unit, _ => [o.one]
  | .fork l r, i => cross o (terms l i) (terms r i)
  | .edge rule t, i =>
    (rule i).flatMap fun p => (terms t p.2).map (o.mul p.1)

def contract : Tree A I → I → A
  | .leaf f, i => f i
  | .unit, _ => o.one
  | .fork l r, i => o.mul (contract l i) (contract r i)
  | .edge rule t, i =>
    sum o ((rule i).map fun p => o.mul p.1 (contract t p.2))

theorem exactContraction (t : Tree A I) (i : I) :
    sum o (terms o t i) = contract o t i := by
  induction t generalizing i with
  | leaf f => exact o.add_zero _
  | unit => exact o.add_zero _
  | fork l r hl hr => rw [terms, contract, crossSum, hl, hr]
  | edge rule t ih =>
    rw [terms, contract]
    generalize rule i = xs
    induction xs with
    | nil => rfl
    | cons p l hl =>
      rw [List.flatMap_cons, appendSum, scale, ih, hl, List.map_cons]
      rfl

#print axioms Slots.exactContraction
end Slots
