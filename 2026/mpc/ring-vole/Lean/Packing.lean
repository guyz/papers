import Std

/- The sparse product uses all coefficients of a block. The length of each
   input block is public. The coefficient ring can have zero divisors. -/
namespace Packing

/-- Each product exponent fits below the degree at which folding starts. -/
theorem belowDegree {wx wy a b : Nat} (ha : a < wx) (hb : b < wy) :
    a + wx*b < wx*wy := by
  have bound := Nat.mul_le_mul_left wx (show b+1 ≤ wy from hb)
  rw [Nat.mul_succ] at bound
  omega

/-- Remainder and quotient recover both indices from a product exponent. -/
theorem decode {wx a : Nat} (b : Nat) (ha : a < wx) :
    (a + wx*b) % wx = a ∧ (a + wx*b) / wx = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left a b (by omega : 0 < wx), Nat.div_eq_of_lt ha]
  simp

theorem unique {wx a b a' b' : Nat} (ha : a < wx) (ha' : a' < wx)
    (h : a + wx*b = a' + wx*b') : a = a' ∧ b = b' := by
  have left := decode b ha
  have right := decode b' ha'
  rw [h] at left
  omega

section
variable {R : Type} [Lean.Grind.CommRing R]

def total (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

theorem totalZero {n : Nat} (f : Nat → R) (h : ∀ i, i < n → f i = 0) :
    total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (by intro i hi; exact h i (by omega)), h n (by omega)]
    grind

theorem totalSingle {n i : Nat} (f : Nat → R) (hi : i < n)
    (h : ∀ j, j < n → j ≠ i → f j = 0) :
    total n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases same : i = n
    · subst i
      rw [totalZero f (by intro j hj; exact h j (by omega) (by omega))]
      grind
    · rw [ih (by omega) (by intro j hj; exact h j (by omega)), h n (by omega) (by omega)]
      grind

/-- Contribution of c X^e to the coefficient at k, folding once at degree N. -/
def foldTerm (N k e : Nat) (c : R) : R :=
  if e < N then (if e = k then c else 0)
  else if e = N + k then -c else 0

/-- Expand the product of the two sparse input polynomials. -/
def coefficient (wx wy : Nat) (x y : Nat → R) (k : Nat) : R :=
  total wx (fun a => total wy (fun b =>
    foldTerm (wx*wy) k (a + wx*b) (x a * y b)))

theorem productAt {wx wy a b : Nat} (x y : Nat → R)
    (ha : a < wx) (hb : b < wy) :
    coefficient wx wy x y (a + wx*b) = x a * y b := by
  unfold coefficient
  rw [totalSingle _ ha]
  · rw [totalSingle _ hb]
    · simp [foldTerm, belowDegree ha hb]
    · intro b' hb' hne
      have diff : a + wx*b' ≠ a + wx*b := fun eq => hne (unique ha ha eq).2
      rw [foldTerm, ite_eq_left (belowDegree ha hb'), ite_eq_right diff]
  · intro a' ha' hne
    apply totalZero
    intro b' hb'
    have diff : a' + wx*b' ≠ a + wx*b := fun eq => hne (unique ha' ha eq).1
    rw [foldTerm, ite_eq_left (belowDegree ha' hb'), ite_eq_right diff]

/-- Each position in a full product block has exactly the prescribed value. -/
theorem allCoefficients {wx wy k : Nat} (x y : Nat → R)
    (hx : 0 < wx) (hk : k < wx*wy) :
    coefficient wx wy x y k = x (k % wx) * y (k / wx) := by
  have bynd : k / wx < wy := (Nat.div_lt_iff_lt_mul hx).mpr (by rwa [Nat.mul_comm])
  have packed := productAt x y (Nat.mod_lt k hx) bynd
  rw [Nat.mod_add_div] at packed
  exact packed

/-- The predicate marks the constant coefficients of the final diagonal entries.
    All other entries retain their original values. -/
def table {ι : Type} (base : ι → R) (diagonal : ι → Bool)
    (target : R) (i : ι) : R :=
  if diagonal i then base i - target else base i

def action {ι : Type} (diagonal : ι → Bool) (shift : R) (i : ι) : R :=
  if diagonal i then -shift else 0

theorem affine {ι : Type} (base : ι → R) (diagonal : ι → Bool) (v z : R) :
    table base diagonal (v+z) =
      fun i => table base diagonal v i + action diagonal z i := by
  funext i
  unfold table action
  split <;> grind

/-- One stored table works for every query z, including queries at a punctured tag. -/
theorem programmed {ι : Type} (base : ι → R) (diagonal : ι → Bool) (γ z : R) :
    (fun i => table base diagonal (-γ) i + action diagonal z i) =
      table base diagonal (z-γ) := by
  rw [← affine, show -γ+z = z-γ by grind]

theorem honest {ι : Type} (base : ι → R) (diagonal : ι → Bool) (γ τ : R) :
    (fun i => table base diagonal (-γ) i + action diagonal (τ+γ) i) =
      table base diagonal τ := by
  rw [programmed, show τ+γ-γ = τ by grind]

end

end Packing

#print axioms Packing.belowDegree
#print axioms Packing.decode
#print axioms Packing.unique
#print axioms Packing.productAt
#print axioms Packing.allCoefficients
#print axioms Packing.affine
#print axioms Packing.programmed
#print axioms Packing.honest
