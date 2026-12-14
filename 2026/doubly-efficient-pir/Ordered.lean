import Std

/-!
A coefficient is indexed by the incoming positions absent from a monomial.
The same coefficient is used under any right padding by the missing product
of fresh variables. Offsets and cut points are absolute positions.
-/
namespace Ordered

def leading (a : Bool) (xs : List Nat) : Bool := if xs = [] then a else false

def sumBits (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => sumBits f n ^^ f n

theorem congrSum {f g : Nat → Bool} (n : Nat) (eq : ∀ i, i < n → f i = g i) :
    sumBits f n = sumBits g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits, sumBits, ih (fun i hi => eq i (by omega)), eq n (by omega)]

structure Block where
  value : Bool
  coeff : Nat → Nat → List Nat → Bool
  cut : Nat → Nat → Nat
  next : ∀ a k, a ≤ cut a k
  zero : ∀ a xs, coeff 0 a xs = false
  accuracy : ∀ k a xs, xs.length < k → coeff k a xs = leading value xs
  locality : ∀ k a xs, (∃ j ∈ xs, cut a k ≤ j) →
    coeff (k+1) a xs = false ∧ coeff k a xs = false

def diff (b : Block) (a e : Nat) (xs : List Nat) :=
  b.coeff (e+1) a xs ^^ b.coeff e a xs

theorem gain (b : Block) (a e : Nat) (xs : List Nat) (h : xs.length < e) :
    diff b a e xs = false := by
  rw [diff, b.accuracy _ _ _ (by omega), b.accuracy _ _ _ h, Bool.xor_self]

theorem telescope (b : Block) (a h : Nat) (xs : List Nat) (z : Bool) :
    sumBits (fun e => diff b a e xs && z) h = (b.coeff h a xs && z) := by
  induction h with
  | zero => simp [sumBits, b.zero]
  | succ h ih =>
    rw [sumBits, ih, diff, Bool.and_xor_distrib_right, Bool.xor_left_comm,
        Bool.xor_self, Bool.xor_false]

def left (c : Nat) (xs : List Nat) := xs.filter (fun x => decide (x < c))
def right (c : Nat) (xs : List Nat) := xs.filter (fun x => decide (c ≤ x))

theorem partition (c : Nat) (xs : List Nat) :
    (left c xs).length + (right c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold left right at *
    by_cases h : a < c
    · simp [h, Nat.not_le.mpr h]; omega
    · simp [h, Nat.le_of_not_gt h]; omega

theorem cutTerm (b : Block) (a e : Nat) (xs : List Nat) (z : Bool) :
    (diff b a e (left (b.cut a e) xs) && leading z (right (b.cut a e) xs))
      = (diff b a e xs && z) := by
  by_cases h : ∃ j ∈ xs, b.cut a e ≤ j
  · have hh : right (b.cut a e) xs ≠ [] := by
      obtain ⟨j,hj,hd⟩ := h
      intro hn
      exact List.filter_eq_nil_iff.mp hn j hj (decide_eq_true hd)
    obtain ⟨h1,h2⟩ := b.locality e a xs h
    simp [leading, hh, diff, h1, h2]
  · have hl : left (b.cut a e) xs = xs := by
      apply List.filter_eq_self.mpr
      intro j hj
      exact decide_eq_true (Nat.lt_of_not_ge (fun hle => h ⟨j,hj,hle⟩))
    have hr : right (b.cut a e) xs = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj he
      exact h ⟨j,hj,of_decide_eq_true he⟩
    simp [hr,hl,leading]

def total : List Block → Bool
  | [] => true
  | b::bs => b.value && total bs

def run : List Block → Nat → Nat → List Nat → Bool
  | [], _, _, xs => leading true xs
  | b::bs, h, a, xs =>
    sumBits (fun e =>
      let c := b.cut a e
      diff b a e (left c xs) && run bs (h-e) c (right c xs)) h

/-- The ordered sum of all products of differences of total index below h
has exactly the desired coefficients at every omission pattern of size < h. -/
theorem orderedGap (bs : List Block) (h a : Nat) (xs : List Nat) (small : xs.length < h) :
    run bs h a xs = leading (total bs) xs := by
  induction bs generalizing h a xs with
  | nil => rfl
  | cons b bs ih =>
    rw [run]
    refine Eq.trans (b := sumBits (fun e => diff b a e xs && total bs) h) ?_ ?_
    · apply congrSum
      intro e he
      dsimp only
      rw [← cutTerm b a e xs (total bs)]
      by_cases short : (left (b.cut a e) xs).length < e
      · simp [gain b a e _ short]
      · have part := partition (b.cut a e) xs
        rw [ih (h-e) (b.cut a e) (right (b.cut a e) xs) (by omega)]
    · rw [telescope, b.accuracy h a xs small, total]
      cases xs <;> simp [leading]

#print axioms Ordered.orderedGap
end Ordered
