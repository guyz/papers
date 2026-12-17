module
public import Strong23.Graph

/-! Existence, uniqueness and translation of the majority-normalized phase. -/
@[expose] public section
noncomputable section
namespace Strong23.Graph
open Fintype
variable {J K V H : Type} [Field J] [DecidableEq J] [Field K] [Fintype H]
  [Fintype V] [DecidableEq V] {g : Graph H V} {t : ℕ}
open scoped Classical

def coeff (g : Graph H V) (c : Phase J K) (t : ℕ) (root : V) (a : Labels H J) : K :=
  if h : ∃ u, g.grad u = a ∧ big u ∧ weight a < t then c.χ (h.choose root) else 0

theorem Cuts.value (cg : g.Cuts t) (c : Phase J K) (root : V)
    {a : Labels H J} {u : V → J} (hu : g.grad u = a) (hbig : big u) (h : weight a < t) :
    g.coeff c t root a = c.χ (u root) := by
  unfold coeff
  split
  next he =>
    obtain ⟨v,_,hv,hv'⟩ := overlap cg.size he.choose_spec.2.1 hbig root
    rw [cg.unique he.choose u (he.choose_spec.1.trans hu.symm) v (hv.trans hv'.symm)]
  next he => exact False.elim (he ⟨u,hu,hbig,h⟩)

theorem Cuts.base (cg : g.Cuts t) (c : Phase J K) (root : V) (ht : 0 < t) :
    g.coeff c t root 0 = 1 := by
  have e : big (fun _ : V => (0 : J)) := by
    simp [big, fiber]
    have := cg.size
    omega
  rw [cg.value c root (g.grad_const (0 : J)) e (by simpa [weight,active,bit] using ht)]
  exact c.identity

variable [Fintype J]
theorem Cuts.covariance (cg : g.Cuts t) (hj : card J ≤ 3) (c : Phase J K) (root v : V)
    (a : Labels H J) (h : weight a < t) (h' : weight (a + g.incidence J v) < t) :
    g.coeff c t root (a + g.incidence J v) =
      c.χ (unitAt J v root) * g.coeff c t root a := by
  by_cases ha : ∃ f, g.grad f = a
  · obtain ⟨f, rfl⟩ := ha
    obtain ⟨u, hu, hub⟩ := cg.normalize hj f h
    have hg : g.grad (u + unitAt J v) = g.grad f + g.incidence J v := by
      rw [grad_add, hu]; rfl
    obtain ⟨u',hu',hub'⟩ := cg.normalize hj (u + unitAt J v) (by rwa [hg])
    obtain ⟨i,hi,he,he'⟩ := overlap cg.size hub' hub v
    have eq := cg.unique _ _ hu' i (by simp [he,he',unitAt,hi])
    rw [cg.value c root (hu'.trans hg) hub' h', cg.value c root hu hub h, eq,
      Pi.add_apply, c.add, mul_comm]
  · have no : ¬∃ f, g.grad f = a + g.incidence J v := by
      rintro ⟨f,hf⟩
      apply ha
      exact ⟨f - unitAt J v, by rw [grad_sub, hf, incidence, add_sub_cancel_right]⟩
    have zero (b : Labels H J) (hb : ¬∃ f, g.grad f = b) : g.coeff c t root b = 0 := by
      unfold coeff
      split
      next e => exact False.elim (hb ⟨e.choose,e.choose_spec.1⟩)
      next => rfl
    rw [zero _ no, zero _ ha, mul_zero]

end Strong23.Graph
