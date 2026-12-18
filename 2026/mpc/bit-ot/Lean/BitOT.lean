import Mathlib

namespace BitOT

/-- Each compatible edge has a correctly reversed representation. -/
theorem reversal (a b c : Bool) :
    let v := if c then b else a
    (if xor a b then xor v c else v) = a := by
  cases a <;> cases b <;> cases c <;> decide

theorem transmission (a b c u v x : Bool) :
    let d := xor x c
    let tx := xor (if x then v else u) (if xor x d then b else a)
    xor tx (if c then b else a) = (if x then v else u) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases x <;> decide

/-- A monochromatic rectangle forced by recombination across a record split. -/
theorem rectangle {X Y U V : Type} (A : X → U → Prop) (B : Y → V → Prop)
    (adj : U → V → Prop) (F : X → Y → Bool)
    (replay : ∀ x y u v, A x u → B y v → adj u v → F x y = true)
    (I : Type) (agree : U → V → I → Prop)
    (compatible : ∀ u v, (∀ i, agree u v i) → adj u v)
    (left : Set I)
    (lu : U → Prop) (rv : V → Prop)
    (il : ∀ u u' v i, i ∈ left → lu u → lu u' → agree u' v i → agree u v i)
    (ir : ∀ u v v' i, i ∉ left → rv v → rv v' → agree u v' i → agree u v i)
    (x : X) (y : Y) (u u' : U) (v v' : V)
    (a : A x u) (b : B y v)
    (hu : lu u) (hu' : lu u') (hv : rv v) (hv' : rv v')
    (h₁ : ∀ i, agree u v' i) (h₂ : ∀ i, agree u' v i) :
    F x y = true := by
  refine replay x y u v a b (compatible _ _ fun i => ?_)
  by_cases h : i ∈ left
  · exact il u u' v i h hu hu' (h₂ i)
  · exact ir u v v' i h hv hv' (h₁ i)

/-- Multiplicity counting at the distinct shifted evaluation points. -/
theorem deficient (h n d : ℕ) (_hh : 0 < h) (hn : 0 < n)
    (bound : d * (h * (2*h+1)) ≤ 4*h*(n-1)) : d*h < 2*n := by
  by_contra! bad
  have lower := Nat.mul_le_mul_left (2*h) bad
  have upper := Nat.mul_le_mul_left (4*h) (show n-1 < n by omega).le
  nlinarith [Nat.mul_pos (show 0 < 4*h by omega) hn,
    Nat.mul_lt_mul_of_pos_left (show n-1 < n by omega) (show 0 < 4*h by omega)]

/-- The small-bin estimate after the list and second-moment bounds. -/
theorem small_bin (p m n l s : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (count : p^2 ≤ 24*m*n*s) (moment : s ≤ p*(5*l))
    (scale : n*l ≤ 2*(m⁻¹)^8) :
    p ≤ 240*m*(m⁻¹)^8 := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  calc
    p * p = p^2 := by ring
    _ ≤ 24*m*n*s := count
    _ ≤ 24*m*n*(p*(5*l)) := by gcongr
    _ = 120*m*p*(n*l) := by ring
    _ ≤ 120*m*p*(2*(m⁻¹)^8) := by gcongr
    _ = p*(240*m*(m⁻¹)^8) := by ring

theorem information (m q h g loss entropy mi : ℝ)
    (count : entropy - mi ≤ loss)
    (budget : mi ≤ q*(2*g-h-2))
    (leak : 2*m - entropy ≤ 1+2*q*(g-h)) :
    2*m - 1 - loss ≤ q*(4*g-3*h-2) := by linarith

end BitOT

#print axioms BitOT.reversal
#print axioms BitOT.transmission
#print axioms BitOT.rectangle
#print axioms BitOT.deficient
#print axioms BitOT.small_bin
#print axioms BitOT.information
