import Short
import Pass
/-!
The incoming response as a sum of actual products on consecutive intervals.
This file proves that its Boolean coefficients are Ordered.run, including
the movement of every cut. The fit condition is used inside the induction.
-/
namespace Intervals
open Majority Pass

def indices : Nat → List Bool → List Nat
  | _, [] => []
  | a, false::r => indices (a+1) r
  | a, true::r => a::indices (a+1) r

theorem size (r : List Bool) (a : Nat) : (indices a r).length = omissions r := by
  induction r generalizing a with
  | nil => rfl
  | cons b r ih => cases b <;> simp [indices, ih, omissions]

theorem add (p : List Bool) (f g : Fn) :
    anf (fun u => f u ^^ g u) p = (anf f p ^^ anf g p) := sumCoefficient _ f g

theorem zero (p : List Bool) : anf (fun _ => false) p = false := by
  simpa using (add p (fun _ => false) (fun _ => false))

theorem multiply (f g : Fn) (p q : List Bool) :
    anf (fun u => f (u.take p.length) && g (u.drop p.length)) (p++q) =
       (anf f p && anf g q) := by
  induction p generalizing f with
  | nil =>
    change anf (fun u => f [] && g u) q = (f [] && anf g q)
    cases f [] <;> simp [zero]
  | cons a p ih =>
    cases a
    · change (anf (fun u => f (false::u.take p.length) && g (u.drop p.length)) (p++q) ^^
          anf (fun u => f (true::u.take p.length) && g (u.drop p.length)) (p++q)) =
          ((anf (fun u => f (false::u)) p ^^ anf (fun u => f (true::u)) p) && anf g q)
      rw [ih (fun u => f (false::u)), ih (fun u => f (true::u)), Bool.and_xor_distrib_right]
    · exact ih (fun u => f (false::u))

theorem splitAt (f g : Fn) (r : List Bool) (n : Nat) (fit : n ≤ r.length) :
    anf (fun u => f (u.take n) && g (u.drop n)) r =
       (anf f (r.take n) && anf g (r.drop n)) := by
  have h := multiply f g (r.take n) (r.drop n)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left fit] at h
  exact h

theorem rangeIndex {a j : Nat} {r : List Bool} (mem : j ∈ indices a r) :
    a ≤ j ∧ j < a+r.length := by
  induction r generalizing a with
  | nil => simp [indices] at mem
  | cons b r ih =>
    rw [List.length_cons]
    cases b
    · rw [indices] at mem
      have h := ih mem
      omega
    · rw [indices, List.mem_cons] at mem
      rcases mem with eq | h
      · omega
      · have hh := ih h
        omega

theorem joinIndex (a : Nat) (p q : List Bool) :
    indices a (p++q) = indices a p ++ indices (a+p.length) q := by
  induction p generalizing a with
  | nil => simp [indices]
  | cons b p ih =>
    cases b <;> simp [indices, ih, Nat.add_assoc, Nat.add_comm 1]

theorem sliceIndex (a n : Nat) (r : List Bool) (fit : n ≤ r.length) :
    indices a r = indices a (r.take n) ++ indices (a+n) (r.drop n) := by
  have eq := joinIndex a (r.take n) (r.drop n)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left fit] at eq
  exact eq

theorem divide (a n : Nat) (r : List Bool) (fit : n ≤ r.length) :
    Ordered.left (a+n) (indices a r) = indices a (r.take n) ∧
    Ordered.right (a+n) (indices a r) = indices (a+n) (r.drop n) := by
  have lt : ∀ j ∈ indices a (r.take n), j < a+n := by
    intro j hj
    have hx := (rangeIndex hj).2
    rw [List.length_take, Nat.min_eq_left fit] at hx
    exact hx
  have ge : ∀ j ∈ indices (a+n) (r.drop n), a+n ≤ j := fun _ hj => (rangeIndex hj).1
  rw [Ordered.left, Ordered.right, sliceIndex a n r fit, List.filter_append, List.filter_append]
  have p := (List.filter_eq_self (p := fun j => decide (j < a+n))).mpr
      (fun j hj => decide_eq_true (lt j hj))
  have q := (List.filter_eq_self (p := fun j => decide (a+n ≤ j))).mpr
      (fun j hj => decide_eq_true (ge j hj))
  have u := (List.filter_eq_nil_iff (p := fun j => decide (j < a+n))).mpr
      (fun j hj h => Nat.not_lt.mpr (ge j hj) (of_decide_eq_true h))
  have v := (List.filter_eq_nil_iff (p := fun j => decide (a+n ≤ j))).mpr
      (fun j hj h => Nat.not_le.mpr (lt j hj) (of_decide_eq_true h))
  simp [p,q,u,v]

theorem flags (a : Nat) (r : List Bool) :
    ((List.range' a r.length).map fun j => decide (j ∈ indices a r)) = r := by
  induction r generalizing a with
  | nil => rfl
  | cons b r ih =>
    have no : a ∉ indices (a+1) r := by
      intro he
      have h := (rangeIndex he).1
      omega
    rw [List.length_cons, List.range'_succ, List.map_cons]
    cases b
    · simp [indices, no]
      exact ih (a+1)
    · rw [indices]
      congr 1
      · simp
      · refine Eq.trans ?_ (ih (a+1))
        refine List.map_congr_left ?_
        intro j hj
        obtain ⟨i,_,eq⟩ := List.mem_range'.mp hj
        have ne : j ≠ a := by omega
        simp [ne]

theorem forget (r : Sites) (f : Fn) :
    coefficient r f = anf f (r.map Prod.fst) := by
  induction r generalizing f with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨u,b⟩ := p
    cases u
    · change (coefficient r (fun x => f (false::x)) ^^ coefficient r (fun x => f (true::x))) = _
      rw [ih, ih]
      rfl
    · exact ih (fun x => f (false::x))

theorem ignoreFlags (g : Bool) (r s : Sites) (same : r.map Prod.snd = s.map Prod.snd)
    (x : List Bool) : inputs g r x = inputs g s x := by
  induction r generalizing s x with
  | nil => cases s <;> simp_all [inputs]
  | cons p r ih =>
    cases s with
    | nil => simp at same
    | cons t s =>
      obtain ⟨h,h'⟩ := List.cons.inj same
      cases x <;> simp [inputs, mask, h, ih s h']

def raw (i : Short.Source) (k a : Nat) (u : List Bool) :=
  response (inputs i.1 (Short.sites i.2 a k []) u) (vote k)

theorem rawCoeff (i : Short.Source) (k a : Nat) (r : List Bool) (len : r.length = 2*k-1) :
    anf (raw i k a) r = coeff i.1 (Short.sites i.2 a k (indices a r)) (vote k) := by
  let ss := Short.sites i.2 a k (indices a r)
  have h : ss.map Prod.fst = r := by
    simp only [ss, Short.sites, Short.positions, List.map_map, Function.comp_def]
    rw [← len]
    exact flags a r
  have same : ss.map Prod.snd = (Short.sites i.2 a k []).map Prod.snd := by
    simp only [ss, Short.sites, List.map_map, Function.comp_def]
  rw [coeff, forget, h]
  congr 1
  funext u
  rw [ignoreFlags _ _ _ same]
  rfl

def padded (i : Short.Source) (k a : Nat) (u : List Bool) :=
  if k = 0 then false else
    raw i k a (u.take (2*k-1)) && top true (u.drop (2*k-1))

theorem paddedCoeff (i : Short.Source) (k a : Nat) (r : List Bool)
    (fit : 2*k-1 ≤ r.length) :
    anf (padded i k a) r = Short.entry i.1 i.2 k a (indices a r) := by
  by_cases z : k = 0
  · subst k
    have e : padded i 0 a = fun _ => false := by funext u; simp [padded]
    rw [e, zero]
    simp [Short.entry]
  have cut : padded i k a = fun u =>
      raw i k a (u.take (2*k-1)) && top true (u.drop (2*k-1)) := by
    funext u
    simp [padded,z]
  rw [cut, splitAt _ _ _ _ fit, leading, rawCoeff i k a _
       (by rw [List.length_take, Nat.min_eq_left fit]), sliceIndex a _ r fit]
  by_cases h : omissions (r.drop (2*k-1)) = 0
  · have em : indices (a+(2*k-1)) (r.drop (2*k-1)) = [] :=
      List.eq_nil_of_length_eq_zero ((size _ _).trans h)
    have inc : indices a (r.take (2*k-1)) ⊆ Short.positions a k := by
      intro j mem
      obtain ⟨lo,hi⟩ := rangeIndex mem
      rw [List.length_take, Nat.min_eq_left fit] at hi
      exact List.mem_range'.mpr ⟨j-a,by omega,by omega⟩
    rw [em, List.append_nil, Short.entry, ite_eq_right z, ite_eq_left inc, ite_eq_left h, Bool.and_true]
  · have ne : indices (a+(2*k-1)) (r.drop (2*k-1)) ≠ [] := by
      intro eq
      exact h ((size _ _).symm.trans (List.length_eq_zero_iff.mpr eq))
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ne
    rw [Short.outside _ _ _ _ _ ⟨j, List.mem_append.mpr (.inr hj), (rangeIndex hj).1⟩,
        ite_eq_right h, Bool.and_false]

def delta (i : Short.Source) (a e : Nat) (u : List Bool) :=
  padded i (e+1) a u ^^ padded i e a u

theorem deltaCoeff (i : Short.Source) (a e : Nat) (p : List Bool)
    (fit : 2*e+1 ≤ p.length) :
    anf (delta i a e) p = Ordered.diff (Short.block i.1 i.2) a e (indices a p) := by
  unfold delta
  rw [add, paddedCoeff _ _ _ _ (by omega), paddedCoeff _ _ _ _ (by omega)]
  rfl

theorem linear (f : Nat → Fn) (h : Nat) (r : List Bool) :
    anf (fun u => Ordered.sumBits (fun e => f e u) h) r =
    Ordered.sumBits (fun e => anf (f e) r) h := by
  induction h with
  | zero => exact zero r
  | succ h ih =>
    simp only [Ordered.sumBits]
    rw [add _ (fun u => Ordered.sumBits (fun e => f e u) h) (f h), ih]

def actual : List Short.Source → Nat → Nat → Fn
  | [], _, _ => top true
  | i::tail, h, a => fun u =>
    Ordered.sumBits (fun e =>
      delta i a e (u.take (2*e+1)) &&
      actual tail (h-e) (a+(2*e+1)) (u.drop (2*e+1))) h

theorem coefficients (src : List Short.Source) (h a : Nat) (r : List Bool)
    (fit : src.length + 2*h ≤ r.length + 2) :
    anf (actual src h a) r = Ordered.run (Short.blocks src) h a (indices a r) := by
  induction src generalizing h a r with
  | nil =>
    have eq : indices a r = [] ↔ omissions r = 0 := by
      rw [← List.length_eq_zero_iff, size]
    change anf (top true) r = Ordered.leading true (indices a r)
    rw [leading]
    simp [Ordered.leading, eq]
  | cons i tail ih =>
    rw [List.length_cons] at fit
    have cons : Short.blocks (i::tail) = Short.block i.1 i.2 :: Short.blocks tail := rfl
    rw [actual, cons, Ordered.run]
    rw [linear (fun e u => delta i a e (u.take (2*e+1)) &&
                 actual tail (h-e) (a+(2*e+1)) (u.drop (2*e+1)))]
    apply Ordered.congrSum
    intro e he
    have width : 2*e+1 ≤ r.length := by omega
    have tailFit : tail.length + 2*(h-e) ≤ (r.drop (2*e+1)).length + 2 := by
      rw [List.length_drop]
      omega
    obtain ⟨l,r'⟩ := divide a _ r width
    change anf (fun u => delta i a e (u.take (2*e+1)) &&
        actual tail (h-e) (a+(2*e+1)) (u.drop (2*e+1))) r =
        (Ordered.diff (Short.block i.1 i.2) a e (Ordered.left (a+(2*e+1)) (indices a r)) &&
        Ordered.run (Short.blocks tail) (h-e) (a+(2*e+1))
            (Ordered.right (a+(2*e+1)) (indices a r)))
    rw [splitAt _ _ _ _ width, deltaCoeff _ _ _ _
       (by rw [List.length_take, Nat.min_eq_left width]; exact Nat.le_refl _), ih _ _ _ tailFit, l, r']

theorem accurate (src : List Short.Source) (h a : Nat) (r : List Bool)
    (fit : src.length + 2*h ≤ r.length + 2) (few : omissions r < h) :
    anf (actual src h a) r = if omissions r = 0 then src.all Prod.fst else false := by
  rw [coefficients _ _ _ _ fit]
  have small : (indices a r).length < h := by rw [size]; exact few
  have eq : indices a r = [] ↔ omissions r = 0 := by
    rw [← List.length_eq_zero_iff, size]
  rw [Short.shortGap _ _ _ _ small]
  simp [Ordered.leading, eq]

theorem maskedSplit (src : List Short.Source) (h a : Nat) (u : List Bool)
    (pos : 0 < h) (fit : src.length + 2*h ≤ u.length + 2) :
    (actual src h a u ^^ monomials u (truncate h (actual src h a))) =
      (src.all Prod.fst && u.all id) := by
  apply separate h _ _ _ pos
  intro r len few
  exact accurate src h a r (by omega) few

#print axioms Intervals.coefficients
#print axioms Intervals.maskedSplit
end Intervals
