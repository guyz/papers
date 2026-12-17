module
public import Strong23.Character

/-! Three ordered lists of oriented edges and the cut conditions used in the proof. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {J V H : Type} [Field J] [DecidableEq J] [Fintype H] [Fintype V] [DecidableEq V]

structure Graph (H V : Type) where
  src : Labels H V
  dst : Labels H V

namespace Graph
variable (g : Graph H V)
def grad (f : V → J) : Labels H J := fun k =>
  (f (g.src k).1 - f (g.dst k).1, f (g.src k).2.1 - f (g.dst k).2.1,
    f (g.src k).2.2 - f (g.dst k).2.2)

def passes (s : Finset V) (x y : V) : ℕ :=
  if (x ∈ s ↔ y ∈ s) then 0 else 1
def boundary (s : Finset V) : ℕ :=
  (∑ k, passes s (g.src k).1 (g.dst k).1) +
  (∑ k, passes s (g.src k).2.1 (g.dst k).2.1) +
  ∑ k, passes s (g.src k).2.2 (g.dst k).2.2

structure Cuts (t : ℕ) : Prop where
  size : 2 ≤ card V
  cubic : ∀ v, g.boundary {v} ≤ 3
  connected : ∀ s, g.boundary s = 0 → s.Nonempty → s = Finset.univ
  balanced : ∀ s, g.boundary s < t → 4 * s.card < card V ∨ 3 * card V < 4 * s.card

omit [Fintype H] [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem grad_add (f f' : V → J) : g.grad (f+f') = g.grad f + g.grad f' := by
  ext k <;> simp [grad] <;> ring

omit [Fintype H] [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem grad_sub (f f' : V → J) : g.grad (f-f') = g.grad f - g.grad f' := by
  apply eq_sub_iff_add_eq.mpr
  rw [← grad_add, sub_add_cancel]

omit [Fintype H] [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem grad_const (c : J) : g.grad (fun _ => c) = 0 := by
  ext k <;> simp [grad]

def fiber (f : V → J) (c : J) := Finset.univ.filter (fun v => f v = c)
def big (f : V → J) := 3 * card V < 4 * (fiber f 0).card

omit [Fintype H] in
theorem pass_le (f : V → J) (c : J) (x y : V) :
    passes (fiber f c) x y ≤ bit (f x - f y) := by
  by_cases h : f x = f y
  · simp [passes, fiber, h]
  · simp only [bit, sub_ne_zero.mpr h, ↓reduceIte]
    unfold passes
    split <;> omega

theorem boundary_le (f : V → J) (c : J) : g.boundary (fiber f c) ≤ weight (g.grad f) := by
  unfold boundary weight active grad
  exact Nat.add_le_add
    (Nat.add_le_add (Finset.sum_le_sum fun _ _ => pass_le _ _ _ _)
      (Finset.sum_le_sum fun _ _ => pass_le _ _ _ _))
    (Finset.sum_le_sum fun _ _ => pass_le _ _ _ _)

def unitAt (J : Type) [Field J] (v x : V) : J := if x = v then 1 else 0
omit [Fintype H] [Fintype V] in
theorem bit_single (v x y : V) :
    bit (unitAt J v x - unitAt J v y) = passes {v} x y := by
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp [passes, bit, unitAt, hx, hy]

def incidence (J : Type) [Field J] (v : V) := g.grad (unitAt J v)
omit [Fintype V] in
theorem degree (v : V) : weight (g.incidence J v) = g.boundary {v} := by
  simp only [weight, active, incidence, grad, bit_single, boundary]

variable {t : ℕ} {g : Graph H V}
theorem Cuts.unique (cg : g.Cuts t) (f f' : V → J)
    (h : g.grad f = g.grad f') (v : V) (e : f v = f' v) : f = f' := by
  have h0 : weight (g.grad (f-f')) = 0 := by
    rw [grad_sub, h, sub_self]
    simp [weight, active, bit]
  have eq := cg.connected (fiber (f-f') 0)
    (Nat.eq_zero_of_le_zero ((g.boundary_le (f-f') 0).trans h0.le))
    ⟨v, by simp [fiber,e]⟩
  funext i
  have hi : i ∈ fiber (f-f') 0 := by rw [eq]; simp
  simpa [fiber,sub_eq_zero] using hi

omit [Field J] [Fintype H] [DecidableEq V] in
theorem largeClass [Fintype J] (hj : card J ≤ 3) (hv : 2 ≤ card V) (f : V → J) :
    ∃ c, card V ≤ 4 * (fiber f c).card := by
  have e : (∑ c, (fiber f c).card) = card V := by
    simp only [fiber, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hn
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => (hn c).le)
  rw [← Finset.mul_sum, e, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have := h.trans (Nat.mul_le_mul_right _ hj)
  omega

theorem Cuts.normalize [Fintype J] (cg : g.Cuts t) (hj : card J ≤ 3) (f : V → J)
    (hw : weight (g.grad f) < t) : ∃ u, g.grad u = g.grad f ∧ big u := by
  obtain ⟨c, hc⟩ := largeClass hj cg.size f
  have h := (cg.balanced _ (lt_of_le_of_lt (g.boundary_le f c) hw)).resolve_left
    (Nat.not_lt.mpr hc)
  refine ⟨f - fun _ => c, ?_, ?_⟩
  · rw [grad_sub, grad_const, sub_zero]
  · simpa [big, fiber, sub_eq_zero] using h

omit [Fintype H] in
theorem overlap (hv : 2 ≤ card V) {f f' : V → J} (h : big f) (h' : big f') (v : V) :
    ∃ i, i ≠ v ∧ f i = 0 ∧ f' i = 0 := by
  have e := Finset.card_union_add_card_inter (fiber f 0) (fiber f' 0)
  have l := Finset.card_le_univ (fiber f 0 ∪ fiber f' 0)
  by_contra! hn
  have sub : fiber f 0 ∩ fiber f' 0 ⊆ ({v} : Finset V) := by
    intro i hi
    simp [fiber] at hi
    exact Finset.mem_singleton.mpr (by_contra fun hne => hn i hne hi.1 hi.2)
  have b := Finset.card_le_card sub
  rw [Finset.card_singleton] at b
  unfold big at h h'
  omega

end Graph
end Strong23
