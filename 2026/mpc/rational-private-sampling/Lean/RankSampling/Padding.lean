import RankSampling.Basic

/-! Normalized products and the effect of appending a disjoint identity matrix. -/
noncomputable section
open Finset
namespace RankSampling
variable {K I J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A zero factor can be replaced by any probability law at zero weight. -/
private theorem normalizedFactor [Fintype I] [Nonempty I]
    (u : I → K) (hu : ∀ i, 0 ≤ u i) :
    ∃ v : I → K, Probability v ∧ ∀ i, (∑ j, u j) * v i = u i := by
  classical
  have h := sum_nonneg (s := univ) (fun i _ => hu i)
  rcases h.eq_or_lt with h0 | hpos
  · let i₀ : I := Classical.arbitrary I
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hu i)).mp h0.symm
    refine ⟨fun i => if i = i₀ then 1 else 0, ⟨?_, by simp⟩, ?_⟩
    · intro i
      by_cases h : i = i₀ <;> simp [h]
    · intro i
      rw [← h0, zero_mul]
      exact (hz i (mem_univ _)).symm
  · refine ⟨fun i => u i / ∑ j, u j,
      ⟨fun i => div_nonneg (hu i) hpos.le, ?_⟩, ?_⟩
    · rw [← sum_div, div_self hpos.ne']
    · intro i
      exact mul_div_cancel₀ _ hpos.ne'

theorem lowRank_iff_mixture [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {P : I → J → K} {k : ℕ} (hP : ∑ i, ∑ j, P i j = 1) :
    LowRank P k ↔ Mixture P k := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    choose U hU eU using fun t => normalizedFactor (u t) (hu t)
    choose V hV eV using fun t => normalizedFactor (v t) (hv t)
    refine ⟨fun t => (∑ i, u t i) * (∑ j, v t j), U, V, ⟨?_, ?_⟩, hU, hV, ?_⟩
    · intro t
      exact mul_nonneg (sum_nonneg fun i _ => hu t i) (sum_nonneg fun j _ => hv t j)
    · simp_rw [sum_mul_sum]
      rw [sum_comm, ← hP]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (h i j).symm
    · intro i j
      rw [h]
      apply sum_congr rfl
      intro t _
      rw [mul_mul_mul_comm, eU, eV]
  · rintro ⟨p, u, v, hp, hu, hv, h⟩
    refine ⟨fun t i => p t * u t i, v, fun t i => mul_nonneg (hp.1 t) ((hu t).1 i),
      fun t => (hv t).1, ?_⟩
    intro i j
    simp only [mul_assoc]
    exact h i j

variable {k d : ℕ}

theorem lowRank_div_iff {P : I → J → K} {c : K} (hc : 0 < c) :
    LowRank (fun i j => P i j / c) k ↔ LowRank P k := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨fun t i => c * u t i, v, fun t i => mul_nonneg hc.le (hu t i), hv, ?_⟩
    intro i j
    simp only [mul_assoc, ← mul_sum, ← h]
    exact (mul_div_cancel₀ _ hc.ne').symm
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨fun t i => u t i / c, v, fun t i => div_nonneg (hu t i) hc.le, hv, ?_⟩
    intro i j
    simp only [h, sum_div, div_mul_eq_mul_div]

def diag (P : I → J → K) (d : ℕ) : I ⊕ Fin d → J ⊕ Fin d → K
  | .inl i, .inl j => P i j
  | .inr i, .inr j => if i = j then 1 else 0
  | _, _ => 0

private theorem padRank {P : I → J → K} (h : LowRank P k) :
    LowRank (diag P d) (k + d) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  let extend {A : Type} (w : Fin k → A → K) : Fin k ⊕ Fin d → A ⊕ Fin d → K
    | .inl t, .inl i => w t i
    | .inr t, .inr i => if t = i then 1 else 0
    | _, _ => 0
  have hn {A : Type} (w : Fin k → A → K) (hw : ∀ t i, 0 ≤ w t i) :
      ∀ t i, 0 ≤ extend w t i := by
    rintro (t|t) (i|i) <;> simp [extend, hw]
    split <;> simp
  refine ⟨fun t => extend u (finSumFinEquiv.symm t),
    fun t => extend v (finSumFinEquiv.symm t),
    fun t => hn u hu _, fun t => hn v hv _, ?_⟩
  intro i j
  rw [← (finSumFinEquiv (m := k) (n := d)).sum_comp, Fintype.sum_sum_type]
  cases i <;> cases j <;> simp [diag, extend, e]

  simp [eq_comm]

/-- Each added diagonal entry consumes a separate term. No such term
can contribute to an old row. -/
theorem lowRank_diag_iff {P : I → J → K} :
    LowRank (diag P d) (k + d) ↔ LowRank P k := by
  classical
  refine ⟨?_, padRank⟩
  rintro ⟨u,v,hu,hv,e⟩
  have zero (i j) (h : diag P d i j = 0) (t) :
      u t i * v t j = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun s _ => mul_nonneg (hu s i) (hv s j))).mp
      ((e i j).symm.trans h) t (mem_univ _)
  have witness (a : Fin d) :
      ∃ t, u t (.inr a) ≠ 0 ∧ v t (.inr a) ≠ 0 := by
    have h := e (.inr a) (.inr a)
    simp only [diag, ite_true] at h
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne h.symm one_ne_zero)
    exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  choose w hw using witness
  have winj : Function.Injective w := by
    intro a b hab
    by_contra h
    have h' := zero (.inr a) (.inr b) (by simp [diag,h]) (w a)
    apply (mul_ne_zero (hw a).1 _ h')
    rw [hab]
    exact (hw b).2
  let D := Set.range w
  have hD : Fintype.card D = d := by
    simpa using (Fintype.card_congr (Equiv.ofInjective w winj)).symm
  have hc : Fintype.card (↑Dᶜ : Type) = k := by
    rw [Fintype.card_compl_set, hD, Fintype.card_fin, Nat.add_sub_cancel]
  let z := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun t i => u (z t).val (.inl i), fun t j => v (z t).val (.inl j),
          fun t i => hu _ _, fun t j => hv _ _, ?_⟩
  intro i j
  let f := fun t => u t (.inl i) * v t (.inl j)
  change P i j = ∑ t, f (z t).val
  rw [z.sum_comp (fun t => f t.val)]
  let keep := univ.filter fun t => t ∈ Dᶜ
  have hk : ∀ x, x ∈ keep ↔ x ∈ Dᶜ := fun x => by simp [keep]
  have hs : ∑ t ∈ keep, f t = ∑ t : ↑Dᶜ, f t.val := sum_subtype keep hk f
  rw [← hs]
  refine (e (.inl i) (.inl j)).trans (sum_filter_of_ne ?_).symm
  intro t _ hne
  change t ∉ D
  rintro ⟨a, rfl⟩
  have eq := (mul_eq_zero.mp (zero (.inl i) (.inr a) rfl (w a))).resolve_right (hw a).2
  exact hne (by simp [eq])

theorem normalized_diag_iff {P : I → J → K} {c : K} (hc : 0 < c) :
    LowRank (fun i j => diag P d i j / c) (k + d) ↔ LowRank P k :=
  (lowRank_div_iff hc).trans lowRank_diag_iff

end RankSampling
