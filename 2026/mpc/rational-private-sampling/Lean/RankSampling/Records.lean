import RankSampling.Privacy

/-! Local records at a transcript. The two parties' consistency
conditions restrict their independent records separately. -/
noncomputable section
open Finset
namespace RankSampling
variable {K A B Z T R S : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- On the product of two local supports, agreement forces one
transcript label, even when records include the local input. -/
theorem common_label [Nonempty Z] (a : A → T → R → K) (b : B → T → S → K)
    (x : A → T → R → Z) (y : B → T → S → Z)
    (agree : ∀ i j t r s, 0 < a i t r → 0 < b j t s → x i t r = y j t s) :
    ∃ l : T → Z, ∀ i j t r s, 0 < a i t r → 0 < b j t s →
      x i t r = l t ∧ y j t s = l t := by
  suffices ∀ t, ∃ z, ∀ i j r s, 0 < a i t r → 0 < b j t s →
      x i t r = z ∧ y j t s = z from by
    choose l hl using this
    exact ⟨l,fun i j t => hl t i j⟩
  intro t
  by_cases h : ∃ j s, 0 < b j t s
  · obtain ⟨j₀,s₀,hs₀⟩ := h
    refine ⟨y j₀ t s₀,fun i j r s hr hs => ?_⟩
    have e := agree i j₀ t r s₀ hr hs₀
    exact ⟨e, (agree i j t r s hr hs).symm.trans e⟩
  · exact ⟨Classical.arbitrary Z,fun _ j _ s _ hs => (h ⟨j,s,hs⟩).elim⟩

variable [Fintype T] [Fintype R] [Nonempty R] [DecidableEq Z]
  {C : A → B → Z → K} {l : T → Z} {w : A → B → T → K}

/-- The local record has unnormalized weights a. The other party's
total consistent weight b depends only on its input and the transcript. -/
def recordView (l : T → Z) (a : A → T → R → K) (b : B → T → K)
    (i : A) (j : B) (z : Z) (v : T × R) : K :=
  if l v.1 = z then a i v.1 v.2 * b j v.1 else 0

/-- At a factored transcript law the simulator can add the local
record conditional on the transcript. Projection gives the converse.
Apply once per party, swapping the inputs for the second party. -/
theorem records_iff (a : A → T → R → K) (b : B → T → K)
    (ha : ∀ i t r, 0 ≤ a i t r)
    (hw : ∀ i j t, w i j t = (∑ r, a i t r) * b j t) :
    Sim C (recordView l a b) ↔ Sim C (observed l w) := by
  classical
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨fun i z t => ∑ r, u i z (t,r), fun i z => ⟨?_,?_⟩, ?_⟩
    · exact fun t => sum_nonneg fun r _ => (hu i z).1 (t,r)
    · rw [← Fintype.sum_prod_type]
      exact (hu i z).2
    · intro i j z t
      rw [mul_sum]
      simp only [← he, recordView, observed, hw, sum_ite_irrel, sum_const_zero, ← sum_mul]
  · rintro ⟨u,hu,he⟩
    let d := fun r : R => if r = Classical.arbitrary R then (1:K) else 0
    have hd : Probability d := by
      refine ⟨fun r => ?_, by simp [d]⟩
      unfold d
      split <;> simp
    choose v hv ev using fun i t => conditional (ha i t) rfl hd
    refine ⟨fun i z p => u i z p.1 * v i p.1 p.2, fun i z => ⟨?_,?_⟩, ?_⟩
    · exact fun p => mul_nonneg ((hu i z).1 p.1) ((hv i p.1).1 p.2)
    · simp only [Fintype.sum_prod_type, ← mul_sum, fun t => (hv i t).2, mul_one, (hu i z).2]
    · rintro i j z ⟨t,r⟩
      change _ = C i j z * (u i z t * v i t r)
      rw [← mul_assoc, ← he]
      simp only [recordView, observed, hw, ite_mul, zero_mul, mul_right_comm _ (b j t),
        ← ev]

end RankSampling
