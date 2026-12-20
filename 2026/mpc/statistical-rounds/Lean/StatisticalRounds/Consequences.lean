module

public import StatisticalRounds.Encoding
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Compression without correctness constraints and algebraic optimal error

The first section omits real output totals from the vector used in
sparsification. The second isolates the exact input from real algebra needed
to deduce that the minimum error is algebraic.
-/

@[expose] public section
noncomputable section
namespace StatisticalRounds

section ErrorOnly

open Finset

abbrev Short (X Y A B : Type) := SimKey X Y A B ⊕ (Bool × X × Y)

variable {X Y A B : Type}

def observeKey : Short X Y A B → Coord X Y A B
  | .inl j => .inl j
  | .inr e => .inr (.inl e)

def retain (z : Stats X Y A B) : Short X Y A B → ℝ :=
  fun j => z (observeKey j)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def shortBound (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] : ℕ :=
  max (Fintype.card X) (Fintype.card Y) + Fintype.card (Short X Y A B)

theorem shortBound_eq :
    shortBound X Y A B = max (Fintype.card X) (Fintype.card Y) +
      Fintype.card X * Fintype.card A + Fintype.card Y * Fintype.card B +
      2 * (Fintype.card X * Fintype.card Y) := by
  simp [shortBound, Short, SimKey, Fintype.card_sum, Fintype.card_prod, add_assoc]

theorem shortLocal_bound (s : Side) :
    Fintype.card (Local X Y s) + Fintype.card (Short X Y A B) ≤ shortBound X Y A B := by
  apply Nat.add_le_add_right
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

variable {F : Table X Y A B} {alphabet : Type → Prop} {r : ℕ}
  {w : X × Y → ℝ} {z : Stats X Y A B} [Nonempty X]

/-- Preserve the two simulator mass vectors and every projected error.
The new real output probabilities are summed afresh from the retained children. -/
theorem Tree.compress_errors (h : Tree F alphabet r w z) {k : ℕ}
    (hk : shortBound X Y A B ≤ k) :
    ∃ z', Tree F (fun I => I = Fin k) r w z' ∧ retain z' = retain z := by
  induction h with
  | stop u v m hu hv hm => exact ⟨_, .stop u v m hu hv hm, rfl⟩
  | @send r w z s I hi hI p q hn hp hq _ ih =>
    have hk' : 0 < k :=
      lt_of_lt_of_le (lt_of_lt_of_le (Fintype.card_pos (α := X)) (le_max_left _ _))
        (le_trans (Nat.le_add_right _ _) hk)
    have hs : HasSum (fun i => retain (q i)) (retain z) :=
      Pi.hasSum.mpr (fun j => Pi.hasSum.mp hq (observeKey j))
    obtain ⟨a, c, hc, hp', hq'⟩ := sparse_branch ((shortLocal_bound s).trans hk) hp hs
    choose z' ht' he' using ih
    let q' := fun i => c i • z' (a i)
    refine ⟨∑ i, q' i, Tree.send s (Fin k) ⟨⟨0, hk'⟩⟩ rfl (fun i => c i • p (a i)) q'
      (fun i l => mul_nonneg (hc i) (hn _ l)) hp' (hasSum_fintype q') ?_, ?_⟩
    · intro i
      rw [advance_scale_edge]
      exact (ht' (a i)).scale (hc i)
    · funext j
      unfold retain
      rw [Finset.sum_apply]
      apply (hasSum_fintype _).unique
      apply (Pi.hasSum.mp hq' j).congr_fun
      intro i
      exact congrArg (fun x : ℝ => c i • x) (congrFun (he' (a i)) j)

/-- A direct test on the shorter alphabet suffices when only the errors
are requested. -/
theorem error_query_iff (r : ℕ) (F : Table X Y A B) (ε : ℝ) :
    (Encoding.query X Y A B (shortBound X Y A B) r false).Holds
        (Encoding.parameters F ε) ↔ Encoding.Feasible F Countable r ε false := by
  have hk : 0 < shortBound X Y A B :=
    lt_of_lt_of_le (lt_of_lt_of_le (Fintype.card_pos (α := X)) (le_max_left _ _))
      (Nat.le_add_right _ _)
  rw [Encoding.query_iff hk]
  constructor
  · rintro ⟨p, ⟨ht, hm⟩, he, hc⟩
    refine ⟨p, ⟨ht.mono ?_, hm⟩, he, hc⟩
    rintro _ rfl
    infer_instance
  · rintro ⟨p, ⟨ht, hm⟩, he, _⟩
    obtain ⟨q, hq, eq⟩ := ht.compress_errors (le_refl (shortBound X Y A B))
    refine ⟨q, ⟨hq, fun j => ?_⟩, fun a i => ?_, by simp⟩
    · exact (congrFun eq (.inl j)).trans (hm j)
    · exact (congrFun eq (.inr (a,i))).trans_le (he _ _)

end ErrorOnly


section Algebraicity

open Filter Topology Polynomial Encoding

/-- Two reals agree on the signs of all polynomials in a finite list. -/
def SameSigns (s : Finset ℚ[X]) (x y : ℝ) : Prop :=
  ∀ p ∈ s, (aeval x p < 0 ↔ aeval y p < 0) ∧ (0 < aeval x p ↔ 0 < aeval y p)

/-- Every set described by a finite Boolean combination of polynomial
sign conditions has this property. -/
def SignDescription (P : ℝ → Prop) : Prop :=
  ∃ s : Finset ℚ[X], ∀ x y, SameSigns s x y → (P x ↔ P y)

/-- At a transcendental point the sign of each nonzero rational polynomial
persists on a neighborhood, so such a point cannot be a least element. -/
theorem algebraic_least {P : ℝ → Prop} {x : ℝ}
    (desc : SignDescription P) (h : IsLeast {t | P t} x) : IsAlgebraic ℚ x := by
  obtain ⟨s, hs⟩ := desc
  by_contra hx
  have hc : ∀ᶠ y in 𝓝 x, SameSigns s x y := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro p _
    by_cases hp : p = 0
    · simp [hp]
    have hn : aeval x p ≠ 0 := fun hz => hx ⟨p, hp, hz⟩
    have ht := (p.continuous_aeval (A := ℝ)).tendsto x
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · filter_upwards [ht.eventually_lt_const hneg] with y hy
      exact ⟨iff_of_true hneg hy, iff_of_false hneg.not_gt hy.not_gt⟩
    · filter_upwards [ht.eventually_const_lt hpos] with y hy
      exact ⟨iff_of_false hpos.not_gt hy.not_gt, iff_of_true hpos hy⟩
  have hbelow : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨y, hy, hsame⟩ := (hbelow.and (hc.filter_mono nhdsWithin_le_nhds)).exists
  exact hy.not_ge (h.2 ((hs x y hsame).mp h.1))

/-- The precise external input from quantifier elimination. Only one
parameter remains free, and the other parameters have rational values. -/
def UnivariateElimination : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (φ : Formula (Unit ⊕ Γ)) (q : Γ → ℚ),
    SignDescription (fun t => φ.Holds (Sum.elim (fun _ => t) (fun j => (q j : ℝ))))

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y]

/-- The set of feasible thresholds has a least element whenever nonempty,
even with the optional requirement of exact correctness. -/
theorem least_threshold (F : Table X Y A B) (r : ℕ) (correct : Bool)
    (hne : ∃ ε, Feasible F Countable r ε correct) :
    ∃ ε, IsLeast {t | Feasible F Countable r t correct} ε := by
  let D := {z : Stats X Y A B | correct = true → ∀ i o, z (.inr (.inr (i,o))) = F i o}
  have hd : IsClosed D := by
    unfold D
    cases correct
    · simp
    · simpa using correct_closed F
  obtain ⟨_, z, hz, _, hc⟩ := hne
  obtain ⟨p, hp, ht, hmin⟩ := minimum_on_closed F r hd ⟨z, hc, hz⟩
  refine ⟨worst p, ⟨p, ht, worst_le.mp le_rfl, hp⟩, ?_⟩
  rintro ε ⟨q, hq, he, hc'⟩
  exact (hmin q hc' hq).trans (worst_le.mpr he)

/-- Existence of the optimum is unconditional. The algebraic-number
conclusion takes univariate real elimination as an explicit hypothesis. -/
theorem algebraic_threshold (qe : UnivariateElimination) (r : ℕ) (correct : Bool)
    (Q : X × Y → A × B → ℚ)
    (hne : ∃ ε, Feasible (fun i o => (Q i o : ℝ)) Countable r ε correct) :
    ∃ ε, IsLeast {t | Feasible (fun i o => (Q i o : ℝ)) Countable r t correct} ε ∧
      IsAlgebraic ℚ ε := by
  let F : Table X Y A B := fun i o => Q i o
  obtain ⟨ε, he⟩ := least_threshold F r correct hne
  refine ⟨ε, he, algebraic_least ?_ he⟩
  obtain ⟨s, hs⟩ := qe (query X Y A B (bound X Y A B) r correct) (fun io => Q io.1 io.2)
  refine ⟨s, fun x y h => ?_⟩
  exact (message_query_iff r F x correct).symm.trans
    ((hs x y h).trans (message_query_iff r F y correct))

end Algebraicity

end StatisticalRounds
