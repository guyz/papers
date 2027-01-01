import Slots

/- All repairs for a fixed query act on the same graph of retained
   inequalities after contraction. The estimates on distances use the
   original graph, with one representative per contracted vertex. -/
namespace Reroute

open Slots Role
variable {J V C O : Type} [DecidableEq C]

theorem separated (d : O → O → ℕ) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (u x y z : O) (hu : d u x ≤ 3) (hz : d y z ≤ 3)
    (adj : d x y ≤ 3) (apart : 10 < d u z) : False := by
  have h := tri u x z
  have g := tri x y z
  omega

theorem step (d : O → O → ℕ) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (x a b y : O) (xa : d x a ≤ 1) (ab : d a b ≤ 1) (by' : d b y ≤ 1) :
    d x y ≤ 3 := by
  have h := tri x a y
  have g := tri a b y
  omega

open Classical in
theorem simultaneous
    (adj : V → V → Prop) (role : J → V → Role) (p : J → Bool) (old : V → C)
    (x z a b : J → V)
    (hx : ∀ i, role i (x i) = first) (hz : ∀ i, role i (z i) = second)
    (ha : ∀ i j, role i (a j) = exterior) (hb : ∀ i j, role i (b j) = exterior)
    (diff : ∀ v w, adj v w → old v ≠ old w)
    (loc : ∀ i v w, adj v w → allowed (p i) (role i v) (role i w))
    (d : O → O → ℕ) (diag : ∀ v, d v v = 0) (symm : ∀ a b, d a b = d b a)
    (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (rep : V → O) (center : J → V → O)
    (radius : ∀ i v, role i v ≠ exterior → d (center i v) (rep v) ≤ 3)
    (short : ∀ v w, adj v w → d (rep v) (rep w) ≤ 3)
    (apart : ∀ i j v w, i ≠ j → 10 < d (center i v) (center j w)) :
    ∃ f : V → C ⊕ Bool,
      (∀ v w, adj v w → f v ≠ f w) ∧
      (∀ i, (f (x i) = f (b i) ↔ p i = true) ∧ (f (z i) = f (a i) ↔ p i = true)) ∧
      (∀ v, (∀ i, role i v = exterior) → f v = Sum.inl (old v)) := by
  let color (i : J) (v : V) := paint (p i) (old (b i)) (old (a i)) (role i v) (old v)
  let f (v : V) := if h : ∃ i, role i v ≠ exterior then color h.choose v
                   else Sum.inl (old v)
  have outside (v : V) (h : ∀ i, role i v = exterior) : f v = Sum.inl (old v) := by
    have nh : ¬ ∃ i, role i v ≠ exterior := by
      rintro ⟨i, hi⟩
      exact hi (h i)
    unfold f
    rw [dite_eq_right nh]
  have inside (i : J) (v w : V) (hi : role i v ≠ exterior)
      (hvw : d (rep v) (rep w) ≤ 3) : f w = color i w := by
    by_cases h : ∃ j, role j w ≠ exterior
    · have eq : h.choose = i := by
        by_contra hn
        have hz' := radius h.choose w h.choose_spec
        rw [symm] at hz'
        exact separated d tri _ _ _ _ (radius i v hi)
          hz' hvw (apart i h.choose v w (Ne.symm hn))
      unfold f
      rw [dite_eq_left h, eq]
    · have eq : role i w = exterior := by
        by_contra hn
        exact h ⟨i, hn⟩
      simp [f, h, color, eq, paint]
  have here (v : V) : d (rep v) (rep v) ≤ 3 := by simp [diag]
  refine ⟨f, ?_, ?_, outside⟩
  · intro v w e
    by_cases hv : ∃ i, role i v ≠ exterior
    · obtain ⟨i, hi⟩ := hv
      rw [inside i v v hi (here v), inside i v w hi (short v w e)]
      exact proper _ _ _ _ _ _ _ (loc i v w e) (diff v w e)
    by_cases hw : ∃ i, role i w ≠ exterior
    · obtain ⟨i, hi⟩ := hw
      have len : d (rep w) (rep v) ≤ 3 := by rw [symm]; exact short v w e
      rw [inside i w v hi len, inside i w w hi (here w)]
      exact proper _ _ _ _ _ _ _ (loc i v w e) (diff v w e)
    rw [outside v (fun i => by by_contra hi; exact hv ⟨i, hi⟩),
        outside w (fun i => by by_contra hi; exact hw ⟨i, hi⟩)]
    exact fun h => diff v w e (Sum.inl.inj h)
  · intro i
    have hi : role i (x i) ≠ exterior := by simp [hx]
    have hj : role i (z i) ≠ exterior := by simp [hz]
    rw [inside i (x i) (x i) hi (here _), inside i (z i) (z i) hj (here _),
      outside (a i) (fun j => ha j i), outside (b i) (fun j => hb j i)]
    unfold color
    rw [hx, hz]
    exact inserted (p i) (old (b i)) (old (a i)) (old (x i)) (old (z i))

end Reroute

#print axioms Reroute.separated
#print axioms Reroute.step
#print axioms Reroute.simultaneous
