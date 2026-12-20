module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Tactic.Linarith

open Filter Topology Finset Module Submodule
/-!
# Exact message compression for statistical privacy

We use real weights. Totals at internal nodes are unconditioned. This permits a
branch with zero real weight and positive ideal weight. The sum over arbitrary
discrete message choices is an unconditional sum in a finite-dimensional space.
-/

@[expose] public section

noncomputable section
namespace StatisticalRounds

open Filter Topology Finset Module Submodule

section Sparsification

variable {I E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Reserve a basis of the span before truncating. Small corrections in these
coordinates then have room to be negative without making any weight negative. -/
theorem finite_conic_sum {v : I → E} {w : E} (hv : HasSum v w) :
    ∃ (s : Finset I) (c : I → ℝ), (∀ i ∈ s, 0 ≤ c i) ∧ ∑ i ∈ s, c i • v i = w := by
  classical
  obtain ⟨K, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let := hli.finite
  let := Fintype.ofFinite K
  let P := span ℝ (Set.range (v ∘ a))
  let B := Basis.span hli
  have mem : ∀ s : Finset I, ∑ i ∈ s, v i ∈ P := by
    intro s
    apply P.sum_mem
    intro i _
    unfold P
    rw [hspan]
    exact subset_span (Set.mem_range_self i)
  have hsum : Tendsto (fun s : Finset I => ∑ i ∈ s, v i) atTop (𝓝 w) := hv
  have hw : w ∈ P := P.isClosed_of_finiteDimensional.mem_of_tendsto hsum
    (Eventually.of_forall mem)
  let x : P := ⟨w, hw⟩
  let y : Finset I → P := fun s => ⟨_, mem s⟩
  have hy : Tendsto y atTop (𝓝 x) := tendsto_subtype_rng.mpr hsum
  have hr : Tendsto (fun s => x - y s) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := x)).sub hy
  have hsmall : ∀ᶠ s in atTop, ∀ k : K, -1 < B.coord k (x - y s) := by
    rw [eventually_all]
    intro k
    have hc := ((B.coord k).continuous_of_finiteDimensional.tendsto _).comp hr
    exact hc.eventually_const_lt (by simp)
  let t := univ.image a
  obtain ⟨s, hs, hs'⟩ := (hsmall.and (eventually_ge_atTop t)).exists
  let d := Function.extend a (fun k => B.coord k (x - y s)) (fun _ => (0 : ℝ))
  have hd : ∀ k, d (a k) = B.coord k (x - y s) := fun k => ha.extend_apply _ _ k
  have hz (i) (hi : i ∉ t) : d i = 0 := by
    have h : ¬∃ k, a k = i := by simpa [t] using hi
    simp [d, h]
  refine ⟨s, fun i => 1 + d i, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ t
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hi
      simp only [hd]
      linarith [hs k]
    · simp [hz i hi]
  · have tail : ∑ i ∈ s, d i • v i = w - ∑ i ∈ s, v i := by
      rw [← sum_subset (show t ⊆ s from hs') (fun i _ hi => by rw [hz i hi, zero_smul])]
      unfold t
      rw [sum_image ha.injOn]
      have h := congrArg P.subtype (B.sum_repr (x - y s))
      rw [map_sum] at h
      simpa only [hd, map_smul, Basis.coord_apply, B, Basis.span_apply, coe_subtype,
        Function.comp_apply, x, y, Submodule.coe_sub] using h
    simp only [add_smul, one_smul, sum_add_distrib, tail, add_sub_cancel]


omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
private theorem relation {v : I → E} {s : Finset I} (h : finrank ℝ E < s.card) :
    ∃ g : I → ℝ, ∑ i ∈ s, g i • v i = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  have hn : ¬LinearIndependent ℝ (fun i : s => v i.val) := by
    intro hl
    have hc := hl.fintype_card_le_finrank
    simp only [Fintype.card_coe] at hc
    exact h.not_ge hc
  obtain ⟨f, hf, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let g (j : I) := if hj : j ∈ s then f ⟨j, hj⟩ else (0 : ℝ)
  have hg : ∑ j ∈ s, g j • v j = 0 := by
    rw [← sum_attach]
    simpa [g, Finset.attach] using hf
  have hh : g i ≠ 0 := by simpa [g, i.property] using hi
  obtain hi' | hi' := lt_or_gt_of_ne hh
  · exact ⟨fun j => -g j, by simp [neg_smul, hg], i.val, i.property, neg_pos.mpr hi'⟩
  · exact ⟨g, hg, i.val, i.property, hi'⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
private theorem reduce_support (v : I → E) (s : Finset I) (c : I → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ (t : Finset I) (b : I → ℝ), t.card ≤ finrank ℝ E ∧ (∀ i ∈ t, 0 ≤ b i) ∧
      ∑ i ∈ t, b i • v i = ∑ i ∈ s, c i • v i := by
  classical
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
    by_cases h : s.card ≤ finrank ℝ E
    · exact ⟨s, c, h, hc, rfl⟩
    obtain ⟨g, hg, j, hj, hj'⟩ := relation (v := v) (lt_of_not_ge h)
    let pos := s.filter fun i => 0 < g i
    obtain ⟨k, hk, hmin⟩ := pos.exists_min_image (fun i => c i / g i)
      ⟨j, mem_filter.mpr ⟨hj, hj'⟩⟩
    obtain ⟨hks, hkg⟩ := mem_filter.mp hk
    let d (i : I) := c i - (c k / g k) * g i
    have hd : ∀ i ∈ s.erase k, 0 ≤ d i := by
      intro i hi
      have his := (mem_erase.mp hi).2
      apply sub_nonneg.mpr
      by_cases hgi : 0 < g i
      · exact (le_div_iff₀ hgi).mp (hmin _ (mem_filter.mpr ⟨his, hgi⟩))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hc _ hks) hkg.le) (le_of_not_gt hgi)) (hc _ his)
    obtain ⟨t, b, ht, hb, he⟩ := ih _ (erase_ssubset hks) d hd
    refine ⟨t, b, ht, hb, he.trans ?_⟩
    rw [sum_erase _ (by simp [d, hkg.ne'])]
    simp only [d, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg, smul_zero, sub_zero]

/-- Conic Carathéodory with arbitrary summable families as input. -/
theorem sparse_sum {v : I → E} {w : E} (hv : HasSum v w) :
    ∃ (s : Finset I) (c : I → ℝ), s.card ≤ finrank ℝ E ∧ (∀ i ∈ s, 0 ≤ c i) ∧
      ∑ i ∈ s, c i • v i = w := by
  obtain ⟨s, c, hc, he⟩ := finite_conic_sum hv
  obtain ⟨t, b, ht, hb, he'⟩ := reduce_support v s c hc
  exact ⟨t, b, ht, hb, he'.trans he⟩

end Sparsification


/-- A fixed-size list of messages. Slots not used by the sparse sum get zero weight. -/
theorem sparse_slots {I J : Type} [Nonempty I] [Fintype J] {m : ℕ}
    (hm : Fintype.card J ≤ m) {v : I → J → ℝ} {w : J → ℝ} (hv : HasSum v w) :
    ∃ (a : Fin m → I) (c : Fin m → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v (a i) = w := by
  classical
  obtain ⟨s, b, hs, hb, he⟩ := sparse_sum hv
  rw [finrank_pi] at hs
  obtain ⟨f⟩ : Nonempty (s ↪ Fin m) := Function.Embedding.nonempty_of_card_le
    (by simpa using hs.trans hm)
  let a := Function.extend f (fun j => j.val) (fun _ => Classical.arbitrary I)
  let c := Function.extend f (fun j => b j.val) (fun _ => (0 : ℝ))
  have hz (i) (hi : i ∉ Set.range f) : c i = 0 := Function.extend_apply' _ _ _ hi
  refine ⟨a, c, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [show c (f j) = b j.val from f.injective.extend_apply _ _ _]
      exact hb _ j.property
    · simp [hz i hi]
  · rw [← he, ← sum_coe_sort s]
    symm
    apply Fintype.sum_of_injective f f.injective
    · intro i hi
      rw [hz i hi, zero_smul]
    · intro j
      simp [c, a, f.injective.extend_apply]

/-- One rescaling that preserves all local transition and continuation sums. -/
theorem sparse_branch {I L J : Type} [Nonempty I] [Fintype L] [Fintype J] {m : ℕ}
    (hm : Fintype.card L + Fintype.card J ≤ m)
    {p : I → L → ℝ} {v : I → J → ℝ} {w : J → ℝ}
    (hp : HasSum p 1) (hv : HasSum v w) :
    ∃ (a : Fin m → I) (c : Fin m → ℝ), (∀ i, 0 ≤ c i) ∧
      HasSum (fun i => c i • p (a i)) 1 ∧ HasSum (fun i => c i • v (a i)) w := by
  let z := fun i => Sum.elim (p i) (v i)
  have ht : HasSum z (Sum.elim (1 : L → ℝ) w) := by
    apply Pi.hasSum.mpr
    rintro (l | j)
    · exact Pi.hasSum.mp hp l
    · exact Pi.hasSum.mp hv j
  obtain ⟨a, c, hc, he⟩ := sparse_slots (m := m) (by simpa using hm) ht
  refine ⟨a, c, hc, Pi.hasSum.mpr ?_, Pi.hasSum.mpr ?_⟩
  · intro l
    have h := congrFun he (Sum.inl l)
    simp only [Finset.sum_apply, Pi.smul_apply, z, Sum.elim_inl] at h
    rw [← h]
    exact hasSum_fintype _
  · intro j
    have h := congrFun he (Sum.inr j)
    simp only [Finset.sum_apply, Pi.smul_apply, z, Sum.elim_inr] at h
    rw [← h]
    exact hasSum_fintype _

section Semantics

/-- A sender uses only one input, selected by the public history. -/
inductive Side
  | alice | bob

def Local (X Y : Type) : Side → Type
  | .alice => X
  | .bob => Y

variable {X Y A B : Type}

def own : (s : Side) → X × Y → Local X Y s
  | .alice => Prod.fst
  | .bob => Prod.snd

instance [Fintype X] [Fintype Y] (s : Side) : Fintype (Local X Y s) := by
  cases s
  · exact inferInstanceAs (Fintype X)
  · exact inferInstanceAs (Fintype Y)

abbrev Table (X Y A B : Type) := X × Y → A × B → ℝ
abbrev SimKey (X Y A B : Type) := (X × A) ⊕ (Y × B)

/-- The first group records total masses of simulator distributions.
The second and third groups record errors and real output probabilities. -/
abbrev Coord (X Y A B : Type) :=
  SimKey X Y A B ⊕ (Bool × (X × Y)) ⊕ ((X × Y) × (A × B))

abbrev Stats (X Y A B : Type) := Coord X Y A B → ℝ

def key (alice : Bool) (i : X × Y) (o : A × B) : SimKey X Y A B :=
  if alice then .inl (i.1, o.1) else .inr (i.2, o.2)

def advance (w : X × Y → ℝ) (s : Side) (p : Local X Y s → ℝ) : X × Y → ℝ :=
  fun i => w i * p (own s i)

def realMass (w : X × Y → ℝ) (u : X → A → ℝ) (v : Y → B → ℝ) (i : X × Y) (o : A × B) :
    ℝ := w i * u i.1 o.1 * v i.2 o.2

variable [Fintype A] [Fintype B]

/-- The probability of a leaf in each simulator is an independent variable.
The global normalization for these variables will be imposed at the root. -/
def leaf (F : Table X Y A B) (w : X × Y → ℝ) (u : X → A → ℝ) (v : Y → B → ℝ)
    (m : SimKey X Y A B → ℝ) : Stats X Y A B
  | .inl k => m k
  | .inr (.inl (alice, i)) =>
    (∑ o, |realMass w u v i o - F i o * m (key alice i o)|) / 2
  | .inr (.inr (i, o)) => realMass w u v i o

def Law {C : Type} [Fintype C] (v : C → ℝ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1

/-- A projected protocol with two transcript simulators. The first index counts
the available messages. The second is a vector of reach probabilities over input
pairs. The third sums the statistics of every leaf in the subtree. -/
inductive Tree (F : Table X Y A B) (alphabet : Type → Prop) :
    ℕ → (X × Y → ℝ) → Stats X Y A B → Prop
  | stop {r w} (u : X → A → ℝ) (v : Y → B → ℝ) (m : SimKey X Y A B → ℝ)
      (hu : ∀ x, Law (u x)) (hv : ∀ y, Law (v y)) (hm : ∀ k, 0 ≤ m k) :
      Tree F alphabet r w (leaf F w u v m)
  | send {r w z} (s : Side) (I : Type) (hi : Nonempty I) (hI : alphabet I)
      (p : I → Local X Y s → ℝ) (q : I → Stats X Y A B)
      (hn : ∀ i l, 0 ≤ p i l) (hp : HasSum p 1) (hq : HasSum q z)
      (children : ∀ i, Tree F alphabet r (advance w s (p i)) (q i)) :
      Tree F alphabet (r + 1) w z

variable {F : Table X Y A B} {alphabet : Type → Prop}
  {r : ℕ} {w : X × Y → ℝ} {z : Stats X Y A B}


theorem advance_scale (s : Side) (w : X × Y → ℝ) (p : Local X Y s → ℝ) (c : ℝ) :
    advance (c • w) s p = c • advance w s p := by
  funext i
  simp [advance, mul_assoc]

theorem advance_scale_edge (s : Side) (w : X × Y → ℝ) (p : Local X Y s → ℝ) (c : ℝ) :
    advance w s (c • p) = c • advance w s p := by
  funext i
  simp [advance, mul_left_comm]

theorem leaf_scale (u : X → A → ℝ) (v : Y → B → ℝ) (m : SimKey X Y A B → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    leaf F (c • w) u v (c • m) = c • leaf F w u v m := by
  funext j
  rcases j with k | (⟨a, i⟩ | ⟨i, o⟩)
  · rfl
  · have ht (o : A × B) :
        |realMass (c • w) u v i o - F i o * (c • m) (key a i o)| =
          c * |realMass w u v i o - F i o * m (key a i o)| := by
      have h₁ : realMass (c • w) u v i o = c * realMass w u v i o := by
        simp [realMass, mul_assoc]
      rw [h₁, Pi.smul_apply, smul_eq_mul, mul_left_comm (F i o) c,
        ← mul_sub, abs_mul, abs_of_nonneg hc]
    simp only [leaf, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
    exact congrArg (· / 2) (sum_congr rfl fun o _ => ht o)
  · simp [leaf, realMass, mul_assoc]

/-- Reweight all simulator entries together with the real incoming masses.
All the conditional laws strictly inside this subtree stay the same. -/
theorem Tree.scale (h : Tree F alphabet r w z) {c : ℝ} (hc : 0 ≤ c) :
    Tree F alphabet r (c • w) (c • z) := by
  induction h with
  | stop u v m hu hv hm =>
    rw [← leaf_scale _ _ _ hc]
    exact .stop u v _ hu hv (fun k => mul_nonneg hc (hm k))
  | send s I hi hI p q hn hp hq _ ih =>
    apply Tree.send s I hi hI p _ hn hp (hq.const_smul c)
    intro i
    rw [advance_scale]
    exact ih i

theorem Tree.mono {alphabet' : Type → Prop} (h : Tree F alphabet r w z)
    (hsub : ∀ I, alphabet I → alphabet' I) : Tree F alphabet' r w z := by
  induction h with
  | stop u v m hu hv hm => exact .stop u v m hu hv hm
  | send s I hi hI p q hn hp hq _ ih =>
    exact .send s I hi (hsub I hI) p q hn hp hq ih

variable [Fintype X] [Fintype Y]

def bound (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] : ℕ :=
  max (Fintype.card X) (Fintype.card Y) + Fintype.card (Coord X Y A B)

theorem bound_eq :
    bound X Y A B = max (Fintype.card X) (Fintype.card Y) +
      Fintype.card X * Fintype.card A + Fintype.card Y * Fintype.card B +
      2 * (Fintype.card X * Fintype.card Y) +
      (Fintype.card X * Fintype.card Y) * (Fintype.card A * Fintype.card B) := by
  simp [bound, Coord, SimKey, Fintype.card_sum, Fintype.card_prod, add_assoc]

theorem local_bound (s : Side) :
    Fintype.card (Local X Y s) + Fintype.card (Coord X Y A B) ≤ bound X Y A B := by
  apply Nat.add_le_add_right
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

variable [Nonempty X]

/-- All sender choices in the new tree come from one common finite alphabet.
This equality of totals holds before testing an error threshold. -/
theorem Tree.compress (h : Tree F alphabet r w z) {k : ℕ} (hk : bound X Y A B ≤ k) :
    Tree F (fun I => I = Fin k) r w z := by
  induction h with
  | stop u v m hu hv hm => exact .stop u v m hu hv hm
  | send s I hi hI p q hn hp hq _ ih =>
    have hk' : 0 < k :=
      lt_of_lt_of_le (lt_of_lt_of_le (Fintype.card_pos (α := X)) (le_max_left _ _))
        (le_trans (Nat.le_add_right _ _) hk)
    obtain ⟨a, c, hc, hp', hq'⟩ := sparse_branch ((local_bound s).trans hk) hp hq
    refine Tree.send s (Fin k) ⟨⟨0, hk'⟩⟩ rfl (fun i => c i • p (a i)) _
      (fun i l => mul_nonneg (hc i) (hn _ l)) hp' hq' ?_
    intro i
    rw [advance_scale_edge]
    exact (ih (a i)).scale (hc i)

/-- At the root the real input-pair weights are one, and each simulator
must assign total probability one for each of its own input-output pairs. -/
def Realizes (F : Table X Y A B) (alphabet : Type → Prop) (r : ℕ) (z : Stats X Y A B) : Prop :=
  Tree F alphabet r 1 z ∧ ∀ k, z (.inl k) = 1

theorem compression_iff {k : ℕ} (hk : bound X Y A B ≤ k) :
    Realizes F Countable r z ↔ Realizes F (fun I => I = Fin k) r z := by
  constructor
  · exact fun ⟨t, m⟩ => ⟨t.compress hk, m⟩
  · rintro ⟨t, m⟩
    refine ⟨t.mono ?_, m⟩
    rintro _ rfl
    infer_instance

end Semantics


section Attainment

variable {X Y A B : Type} [Fintype A] [Fintype B]
  {F : Table X Y A B} {alphabet : Type → Prop} {r : ℕ}
  {w : X × Y → ℝ} {z : Stats X Y A B}

/-- A simulator's mass at any prefix is nonnegative, including prefixes
unreachable in the real execution. -/
theorem Tree.sim_nonneg (h : Tree F alphabet r w z) (k : SimKey X Y A B) :
    0 ≤ z (.inl k) := by
  induction h with
  | stop _ _ _ _ _ hm => exact hm k
  | send _ _ _ _ _ _ _ _ hq _ ih =>
    exact (Pi.hasSum.mp hq (.inl k)).nonneg ih

private theorem closed_forall {D I : Type} [TopologicalSpace D] {p : D → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private theorem law_compact {C : Type} [Fintype C] :
    IsCompact {v : C → ℝ | Law v} := by
  have he : {v : C → ℝ | Law v} = Set.Icc 0 1 ∩ {v | ∑ i, v i = 1} := by
    ext v
    constructor
    · rintro ⟨h, hs⟩
      refine ⟨⟨h, fun i => ?_⟩, hs⟩
      exact (single_le_sum (f := v) (fun j _ => h j) (mem_univ i)).trans_eq hs
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private theorem kernel_compact {D C : Type} [Fintype C] :
    IsCompact {u : D → C → ℝ | ∀ x, Law (u x)} :=
  isCompact_pi_infinite (s := fun _ : D => {v : C → ℝ | Law v}) (fun _ => law_compact)

abbrev State (X Y A B : Type) := (X × Y → ℝ) × Stats X Y A B

private abbrev StopData (X Y A B : Type) :=
  (X × Y → ℝ) × (X → A → ℝ) × (Y → B → ℝ) × (SimKey X Y A B → ℝ)

private def stopOut (F : Table X Y A B) (p : StopData X Y A B) : State X Y A B :=
  (p.1, leaf F p.1 p.2.1 p.2.2.1 p.2.2.2)

private def stops (F : Table X Y A B) : Set (State X Y A B) :=
  stopOut F '' (Set.Icc 0 1 ×ˢ {u | ∀ x, Law (u x)} ×ˢ {v | ∀ y, Law (v y)} ×ˢ Set.Icc 0 1)

private theorem stops_compact (F : Table X Y A B) : IsCompact (stops F) := by
  apply IsCompact.image (isCompact_Icc.prod
    (kernel_compact.prod (kernel_compact.prod isCompact_Icc)))
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  rintro (k | (⟨a, i⟩ | ⟨i, o⟩))
  · simp only [leaf]
    fun_prop
  · simp only [leaf, realMass]
    fun_prop
  · simp only [leaf, realMass]
    fun_prop

private abbrev StepData (X Y A B : Type) (s : Side) (k : ℕ) :=
  (X × Y → ℝ) × (Local X Y s → Fin k → ℝ) × (Fin k → State X Y A B)

private def stepOut {s : Side} {k : ℕ} (p : StepData X Y A B s k) : State X Y A B :=
  (p.1, ∑ i, (p.2.2 i).2)

private def steps (s : Side) (k : ℕ) (K : Set (State X Y A B)) : Set (State X Y A B) :=
  stepOut (s := s) (k := k) ''
    ((Set.Icc 0 1 ×ˢ {u | ∀ x, Law (u x)} ×ˢ {g | ∀ i, g i ∈ K}) ∩
      {p | ∀ i, (p.2.2 i).1 = advance p.1 s (fun x => p.2.1 x i)})

omit [Fintype A] [Fintype B] in
private theorem steps_compact (s : Side) (k : ℕ) {K : Set (State X Y A B)}
    (h : IsCompact K) : IsCompact (steps s k K) := by
  unfold steps
  apply IsCompact.image
  · apply IsCompact.inter_right
    · exact isCompact_Icc.prod (kernel_compact.prod
        (isCompact_pi_infinite (s := fun _ : Fin k => K) fun _ => h))
    · apply closed_forall
      intro i
      apply isClosed_eq (by fun_prop)
      unfold advance
      fun_prop
  · unfold stepOut
    fun_prop

/-- The compactness argument bounds a simulator subtree by one in each local
coordinate. These upper bounds are automatic below a normalized root. -/
def sectionsAt (F : Table X Y A B) (k r : ℕ) : Set (State X Y A B) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ Tree F (fun I => I = Fin k) r p.1 p.2 ∧
    ∀ j, p.2 (.inl j) ≤ 1}

private theorem stops_subset (F : Table X Y A B) (k r : ℕ) :
    stops F ⊆ sectionsAt F k r := by
  rintro _ ⟨⟨w, u, v, m⟩, ⟨hw, hu, hv, hm⟩, rfl⟩
  exact ⟨hw, .stop u v m hu hv hm.1, hm.2⟩

private theorem zero_sections (F : Table X Y A B) (k : ℕ) :
    sectionsAt F k 0 = stops F := by
  apply Set.Subset.antisymm _ (stops_subset _ _ _)
  rintro ⟨w, z⟩ ⟨hw, ht, hm⟩
  change Tree F (fun I => I = Fin k) 0 w z at ht
  cases ht with
  | stop u v m hu hv hp => exact ⟨⟨w, u, v, m⟩, ⟨hw, hu, hv, hp, hm⟩, rfl⟩


private theorem send_steps {k : ℕ} (s : Side) (p : Fin k → Local X Y s → ℝ)
    (q : Fin k → Stats X Y A B) (hn : ∀ i l, 0 ≤ p i l) (hp : HasSum p 1)
    (hq : HasSum q z) (children : ∀ i, Tree F (fun I => I = Fin k) r (advance w s (p i)) (q i))
    (hw : w ∈ Set.Icc 0 1) (hm : ∀ j, z (.inl j) ≤ 1) :
    (w, z) ∈ steps s k (sectionsAt F k r) := by
  let g := fun i => (advance w s (p i), q i)
  refine ⟨⟨w, fun l i => p i l, g⟩, ⟨⟨hw, ?_, ?_⟩, fun _ => rfl⟩, ?_⟩
  · intro l
    exact ⟨fun i => hn i l, (hasSum_fintype _).unique (Pi.hasSum.mp hp l)⟩
  · intro i
    refine ⟨⟨fun a => ?_, fun a => ?_⟩, children i, fun j => ?_⟩
    · exact mul_nonneg (hw.1 a) (hn _ _)
    · have h : p i (own s a) ≤ 1 :=
        le_hasSum (Pi.hasSum.mp hp (own s a)) i (fun j _ => hn j _)
      exact (mul_le_of_le_one_right (hw.1 a) h).trans (hw.2 a)
    · exact le_trans (le_hasSum (Pi.hasSum.mp hq (.inl j)) i
        (fun l _ => (children l).sim_nonneg j)) (hm j)
  · exact Prod.ext rfl ((hasSum_fintype q).unique hq)

private theorem steps_send {k : ℕ} (hk : 0 < k) (s : Side)
    (h : (w, z) ∈ steps s k (sectionsAt F k r)) :
    w ∈ Set.Icc 0 1 ∧ Tree F (fun I => I = Fin k) (r + 1) w z := by
  obtain ⟨⟨w', p, g⟩, ⟨⟨hw, hp, hg⟩, hc⟩, he⟩ := h
  change (w', ∑ i, (g i).2) = (w, z) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨hw, Tree.send s (Fin k) ⟨⟨0, hk⟩⟩ rfl (fun i l => p l i) (fun i => (g i).2)
    (fun i l => (hp l).1 i) (Pi.hasSum.mpr ?_) (hasSum_fintype _) ?_⟩
  · intro l
    have h : ∑ i, p l i = 1 := (hp l).2
    simpa only [h, Pi.one_apply] using hasSum_fintype (p l)
  · intro i
    have hi : (g i).1 = advance w' s (fun l => p l i) := hc i
    rw [← hi]
    exact (hg i).2.1

private theorem succ_sections (F : Table X Y A B) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    sectionsAt F k (r + 1) =
      (stops F ∪ steps .alice k (sectionsAt F k r) ∪ steps .bob k (sectionsAt F k r)) ∩
        {p | ∀ j, p.2 (.inl j) ≤ 1} := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨hw, ht, hm⟩
    refine ⟨?_, hm⟩
    change Tree F (fun I => I = Fin k) (r + 1) w z at ht
    cases ht with
    | stop u v m hu hv hp =>
      exact .inl (.inl ⟨⟨w, u, v, m⟩, ⟨hw, hu, hv, hp, hm⟩, rfl⟩)
    | send s I hi hI p q hn hp hq cs =>
      change I = Fin k at hI
      subst I
      have h := send_steps s p q hn hp hq cs hw hm
      cases s
      · exact .inl (.inr h)
      · exact .inr h
  · rintro ⟨((hst | ha) | hb), hm⟩
    · exact stops_subset _ _ _ hst
    · obtain ⟨hw, ht⟩ := steps_send hk .alice ha
      exact ⟨hw, ht, hm⟩
    · obtain ⟨hw, ht⟩ := steps_send hk .bob hb
      exact ⟨hw, ht, hm⟩

theorem sections_compact (F : Table X Y A B) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    IsCompact (sectionsAt F k r) := by
  induction r with
  | zero => rw [zero_sections]; exact stops_compact _
  | succ r ih =>
    rw [succ_sections F hk]
    apply IsCompact.inter_right
    · exact ((stops_compact _).union (steps_compact _ _ ih)).union (steps_compact _ _ ih)
    · exact closed_forall (fun j => isClosed_le (by fun_prop) continuous_const)

theorem fixed_compact (F : Table X Y A B) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    IsCompact {z | Realizes F (fun I => I = Fin k) r z} := by
  have he : {z | Realizes F (fun I => I = Fin k) r z} =
      Prod.snd '' (sectionsAt F k r ∩ {p | p.1 = 1 ∧ ∀ j, p.2 (.inl j) = 1}) := by
    ext z
    constructor
    · rintro ⟨ht, hm⟩
      exact ⟨(1, z), ⟨⟨⟨zero_le_one, le_rfl⟩, ht, fun j => (hm j).le⟩, rfl, hm⟩, rfl⟩
    · rintro ⟨⟨w, z⟩, ⟨⟨_, ht, _⟩, hw, hm⟩, rfl⟩
      change w = 1 at hw
      subst w
      exact ⟨ht, hm⟩
  rw [he]
  apply IsCompact.image _ continuous_snd
  apply (sections_compact F hk r).inter_right
  exact (isClosed_eq continuous_fst continuous_const).inter
    (closed_forall (fun j => isClosed_eq (by fun_prop) continuous_const))


variable [Fintype X] [Fintype Y] [Nonempty X]

theorem realized_compact (F : Table X Y A B) (r : ℕ) :
    IsCompact {z | Realizes F Countable r z} := by
  have hk : 0 < bound X Y A B :=
    lt_of_lt_of_le (lt_of_lt_of_le (Fintype.card_pos (α := X)) (le_max_left _ _))
      (Nat.le_add_right _ _)
  simp_rw [compression_iff (le_refl (bound X Y A B))]
  exact fixed_compact F hk r

variable [Nonempty Y]

def worst (z : Stats X Y A B) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Bool × X × Y))
    (fun e => z (.inr (.inl e)))

omit [Fintype A] [Fintype B] in
theorem worst_continuous : Continuous (worst (X := X) (Y := Y) (A := A) (B := B)) := by
  unfold worst
  exact Continuous.finset_sup'_apply _ (fun i _ => continuous_apply _)

omit [Fintype A] [Fintype B] in
theorem worst_le {ε : ℝ} :
    worst z ≤ ε ↔ ∀ (a : Bool) i, z (.inr (.inl (a, i))) ≤ ε := by
  simp [worst, Finset.sup'_le_iff]

/-- Attainment also holds when correctness is imposed as a closed condition on the real table. -/
theorem minimum_on_closed (F : Table X Y A B) (r : ℕ)
    {D : Set (Stats X Y A B)} (hD : IsClosed D)
    (hne : ∃ z ∈ D, Realizes F Countable r z) :
    ∃ z ∈ D, Realizes F Countable r z ∧
      ∀ z' ∈ D, Realizes F Countable r z' → worst z ≤ worst z' := by
  obtain ⟨z, h₁, h₂⟩ := hne
  obtain ⟨p, ⟨ht, hp⟩, hmin⟩ := ((realized_compact F r).inter_right hD).exists_isMinOn
    ⟨z, h₂, h₁⟩ worst_continuous.continuousOn
  exact ⟨p, hp, ht, fun _ hd hg => hmin ⟨hg, hd⟩⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X] [Nonempty Y] in
theorem correct_closed (F : Table X Y A B) :
    IsClosed {z : Stats X Y A B | ∀ i o, z (.inr (.inr (i, o))) = F i o} :=
  closed_forall (fun _ => closed_forall (fun _ => isClosed_eq (continuous_apply _) continuous_const))

private theorem some_law {C : Type} [Fintype C] [Nonempty C] : ∃ u : C → ℝ, Law u := by
  classical
  let i := Classical.arbitrary C
  exact ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- For nonempty output types an unconstrained protocol always exists. The
minimum is attained already on trees with the explicit finite alphabet. -/
theorem minimum_error [Nonempty A] [Nonempty B] (F : Table X Y A B) (r : ℕ) :
    ∃ z, Realizes F (fun I => I = Fin (bound X Y A B)) r z ∧
      ∀ z', Realizes F Countable r z' → worst z ≤ worst z' := by
  have hne : ∃ z ∈ Set.univ, Realizes F Countable r z := by
    obtain ⟨u, hu⟩ := some_law (C := A)
    obtain ⟨v, hv⟩ := some_law (C := B)
    refine ⟨_, Set.mem_univ _, Tree.stop (fun _ => u) (fun _ => v) 1
      (fun _ => hu) (fun _ => hv) (fun _ => zero_le_one), fun _ => rfl⟩
  obtain ⟨z, _, ht, hmin⟩ := minimum_on_closed _ _ isClosed_univ hne
  exact ⟨z, (compression_iff le_rfl).mp ht, fun z' => hmin z' (Set.mem_univ z')⟩

end Attainment


/-!
## Private records

A distribution below is a nonnegative mass function with sum one.
This section allows countably many tape values and does not require uniform
or finite tapes. It treats one corruption at a time.
-/
namespace Discrete

structure Dist (U : Type) where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : HasSum mass 1

variable {I U V W O T K : Type}

@[ext] theorem Dist.ext {p q : Dist U} (h : ∀ u, p.mass u = q.mass u) : p = q := by
  cases p
  cases q
  congr
  exact funext h

def tv (p q : Dist U) : ℝ := (∑' u, |p.mass u - q.mass u|) / 2

def Dist.relabel (p : Dist U) (e : W ≃ U) : Dist W where
  mass w := p.mass (e w)
  nonneg _ := p.nonneg _
  total := e.hasSum_iff.mpr p.total

def Dist.extend (p : Dist U) (f : U → Dist V) : Dist (U × V) where
  mass z := p.mass z.1 * (f z.1).mass z.2
  nonneg _ := mul_nonneg (p.nonneg _) ((f _).nonneg _)
  total := by
    let g := fun z : U × V => p.mass z.1 * (f z.1).mass z.2
    have hf (u : U) : HasSum (fun v => g (u,v)) (p.mass u) := by
      simpa only [mul_one] using (f u).total.mul_left (p.mass u)
    have h : Summable g := by
      apply (summable_prod_of_nonneg (f := g)
        (fun _ => mul_nonneg (p.nonneg _) ((f _).nonneg _))).mpr
      refine ⟨fun u => (hf u).summable, ?_⟩
      simp_rw [fun u => (hf u).tsum_eq]
      exact p.total.summable
    have he : ∑' z, g z = 1 := (h.hasSum.prod_fiberwise hf).unique p.total
    exact he ▸ h.hasSum

def Dist.project (p : Dist (U × V)) : Dist U where
  mass u := ∑' v, p.mass (u, v)
  nonneg _ := tsum_nonneg (fun _ => p.nonneg _)
  total := p.total.prod_fiberwise (fun u => (p.total.summable.prod_factor u).hasSum)

theorem project_extend (p : Dist U) (f : U → Dist V) : (p.extend f).project = p := by
  ext u
  exact (show ∑' v, p.mass u * (f u).mass v = p.mass u by
    rw [tsum_mul_left, (f u).total.tsum_eq, mul_one])

/-- Omitting the tape can only lower total variation. -/
theorem tv_project (p q : Dist (U × V)) : tv p.project q.project ≤ tv p q := by
  have h := (p.total.sub q.total).summable.abs
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [h.tsum_prod]
  apply Summable.tsum_le_tsum _ (p.project.total.sub q.project.total).summable.abs h.prod
  intro u
  have hu := (p.total.summable.prod_factor u).sub (q.total.summable.prod_factor u)
  have hi := norm_tsum_le_tsum_norm (f := fun v => p.mass (u, v) - q.mass (u, v))
    (by simpa [Real.norm_eq_abs] using hu.abs)
  simpa only [Real.norm_eq_abs, Dist.project, (p.total.summable.prod_factor u).tsum_sub
    (q.total.summable.prod_factor u)] using hi

/-- Keeping the original observation alongside a common stochastic extension
preserves the exact total variation distance. -/
theorem tv_extend (p q : Dist U) (f : U → Dist V) :
    tv (p.extend f) (q.extend f) = tv p q := by
  have h := ((p.extend f).total.sub (q.extend f).total).summable.abs
  unfold tv
  rw [h.tsum_prod]
  congr 1
  apply tsum_congr
  intro u
  change ∑' v, |p.mass u * (f u).mass v - q.mass u * (f u).mass v| = _
  simp_rw [← sub_mul, abs_mul, fun v => abs_of_nonneg ((f u).nonneg v)]
  rw [tsum_mul_left, (f u).total.tsum_eq, mul_one]

open Classical in
def point (u : U) : Dist U where
  mass x := if u = x then 1 else 0
  nonneg x := by by_cases h : u = x <;> simp [h]
  total := hasSum_ite_eq' u 1

/-- Distribution of a deterministic observation. -/
def Dist.observe (p : Dist U) (f : U → W) : Dist W :=
  ((p.extend (fun u => point (f u))).relabel (Equiv.prodComm W U)).project

theorem observe_mass (p : Dist U) (f : U → W) (w : W) :
    (p.observe f).mass w = ∑' u, {u | f u = w}.indicator p.mass u := by
  classical
  apply tsum_congr
  intro u
  change p.mass u * (if f u = w then 1 else 0) = _
  by_cases h : f u = w <;> simp [h]

def Dist.weight (p : Dist U) (E : Set U) : ℝ := ∑' u, E.indicator p.mass u

theorem Dist.nonneg_part (p : Dist U) (E : Set U) (u : U) : 0 ≤ E.indicator p.mass u := by
  by_cases h : u ∈ E
  · simpa only [Set.indicator_of_mem h] using p.nonneg u
  · simp [h]

/-- On a locally impossible history the original distribution serves as an
arbitrary default. Its value cannot affect the real experiment. -/
def Dist.given (p : Dist U) (E : Set U) : Dist U := by
  classical
  by_cases h : p.weight E = 0
  · exact p
  · exact {
      mass := fun u => E.indicator p.mass u / p.weight E
      nonneg := fun u => div_nonneg (p.nonneg_part E u) (tsum_nonneg (p.nonneg_part E))
      total := by
        have hs : HasSum (E.indicator p.mass) (p.weight E) :=
          (p.total.summable.indicator E).hasSum
        simpa only [div_self h] using hs.div_const (p.weight E)
    }

theorem given_weight (p : Dist U) (E : Set U) (u : U) :
    p.weight E * (p.given E).mass u = E.indicator p.mass u := by
  classical
  by_cases h : p.weight E = 0
  · have hu : E.indicator p.mass u ≤ p.weight E :=
      le_hasSum (p.total.summable.indicator E).hasSum u (fun _ _ => p.nonneg_part E _)
    rw [h, zero_mul]
    exact le_antisymm (p.nonneg_part E u) (hu.trans_eq h)
  · simp [Dist.given, h, mul_div_cancel₀ _ h]


/-- Record a deterministic observation of two independent tapes and retain
the first tape. The observation includes both outputs and the transcript. -/
def full (p : Dist U) (q : Dist V) (run : U → V → W) : Dist (W × U) :=
  (p.extend (fun u => q.observe (run u))).relabel (Equiv.prodComm W U)

/-- The transcript and output pair specify a rectangle of compatible tapes. -/
def Rect (run : U → V → W) (L : W → Set U) (R : W → Set V) : Prop :=
  ∀ w u v, run u v = w ↔ u ∈ L w ∧ v ∈ R w

theorem full_mass (p : Dist U) (q : Dist V) {run : U → V → W}
    {L : W → Set U} {R : W → Set V} (h : Rect run L R) (w : W) (u : U) :
    (full p q run).mass (w, u) = (L w).indicator p.mass u * q.weight (R w) := by
  classical
  change p.mass u * (q.observe (run u)).mass w = _
  rw [observe_mass]
  by_cases hu : u ∈ L w
  · have he : {v | run u v = w} = R w := by
      ext v
      simp [h w u v, hu]
    rw [he, Set.indicator_of_mem hu]
    rfl
  · have he : {v | run u v = w} = ∅ := by
      ext v
      simp [h w u v, hu]
    simp [he, hu]

theorem rectangle_mass (p : Dist U) (q : Dist V) {run : U → V → W}
    {L : W → Set U} {R : W → Set V} (h : Rect run L R) (w : W) :
    (full p q run).project.mass w = p.weight (L w) * q.weight (R w) := by
  change (∑' u, (full p q run).mass (w, u)) = _
  simp_rw [full_mass p q h w, tsum_mul_right]
  rfl

/-- The posterior of one tape needs only its own consistency event. -/
theorem recover (p : Dist U) (q : Dist V) {run : U → V → W}
    {L : W → Set U} {R : W → Set V} (h : Rect run L R) :
    (full p q run).project.extend (fun w => p.given (L w)) = full p q run := by
  apply Dist.ext
  rintro ⟨w, u⟩
  change (full p q run).project.mass w * (p.given (L w)).mass u = _
  rw [rectangle_mass p q h, full_mass p q h, mul_right_comm, given_weight]

/-- The ideal observation retains the output pair and the simulator report. -/
def ideal (F : Dist O) (key : O → K) (sim : K → Dist T) : Dist (O × T) :=
  F.extend (fun o => sim (key o))

def idealFull (F : Dist O) (key : O → K) (sim : K → Dist (T × U)) :
    Dist ((O × T) × U) :=
  (ideal F key sim).relabel (Equiv.prodAssoc O T U)

theorem ideal_project (F : Dist O) (key : O → K) (sim : K → Dist (T × U)) :
    (idealFull F key sim).project = ideal F key (fun k => (sim k).project) := by
  apply Dist.ext
  rintro ⟨o, t⟩
  exact tsum_mul_left (f := fun u => (sim (key o)).mass (t, u)) (a := F.mass o)

/-- One simulator for all inputs, including local inputs at which some reports
have zero real probability. The key packages only the local input and output. -/
def liftSim (p : Dist U) (L : K → T → Set U) (sim : K → Dist T) : K → Dist (T × U) :=
  fun k => (sim k).extend (fun t => p.given (L k t))

theorem lift_ideal (F : Dist O) (key : O → K) (sim : K → Dist T)
    (p : Dist U) (L : K → T → Set U) :
    (ideal F key sim).extend (fun w => p.given (L (key w.1) w.2)) =
      idealFull F key (liftSim p L sim) := by
  apply Dist.ext
  rintro ⟨⟨o, t⟩, u⟩
  exact mul_assoc _ _ _

theorem lift_exact (F : Dist O) (key : O → K) (sim : K → Dist T)
    (p : Dist U) (q : Dist V) {run : U → V → O × T}
    {L : K → T → Set U} {R : O × T → Set V}
    (h : Rect run (fun w => L (key w.1) w.2) R) :
    tv (full p q run) (idealFull F key (liftSim p L sim)) =
      tv (full p q run).project (ideal F key sim) := by
  have he := tv_extend (full p q run).project (ideal F key sim)
    (fun w => p.given (L (key w.1) w.2))
  rw [recover p q h, lift_ideal] at he
  exact he

/-- For discrete independent tapes and local transcript consistency, the full
and projected threshold problems agree simultaneously on every input.
Here I indexes input pairs, O output pairs, T transcripts and K local keys. -/
theorem simulation_iff (F : I → Dist O) (key : I → O → K) (ε : I → ℝ)
    (p : Dist U) (q : Dist V) (run : I → U → V → O × T)
    (L : K → T → Set U) (R : I → O × T → Set V)
    (h : ∀ i, Rect (run i) (fun w => L (key i w.1) w.2) (R i)) :
    (∃ sim : K → Dist (T × U), ∀ i,
      tv (full p q (run i)) (idealFull (F i) (key i) sim) ≤ ε i) ↔
    (∃ sim : K → Dist T, ∀ i,
      tv (full p q (run i)).project (ideal (F i) (key i) sim) ≤ ε i) := by
  constructor
  · rintro ⟨sim, hs⟩
    refine ⟨fun k => (sim k).project, fun i => ?_⟩
    rw [← ideal_project]
    exact (tv_project _ _).trans (hs i)
  · rintro ⟨sim, hs⟩
    refine ⟨liftSim p L sim, fun i => ?_⟩
    rw [lift_exact _ _ _ _ _ (h i)]
    exact hs i

end Discrete


namespace FairBit

/-- With no messages, let p and q be the independent probabilities of one.
Only the two diagonal outcomes can overlap the fair target distribution. -/
def loss (p q : ℝ) : ℝ :=
  1 - min (p * q) (1 / 2) - min ((1 - p) * (1 - q)) (1 / 2)

private theorem min_abs (x : ℝ) : 2 * min x (1 / 2) = x + 1 / 2 - |x - 1 / 2| := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  · rw [min_eq_right hx, abs_of_nonneg (sub_nonneg.mpr hx)]
    ring

theorem tv_eq {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (|p * q - 1 / 2| + |p * (1 - q)| + |(1 - p) * q| +
      |(1 - p) * (1 - q) - 1 / 2|) / 2 = loss p q := by
  rw [abs_of_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hq.1)]
  unfold loss
  linarith [min_abs (p * q), min_abs ((1 - p) * (1 - q))]

/-- Replace the two marginal probabilities by their arithmetic mean, which
can only increase the probability of each diagonal outcome. -/
theorem lower {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt 2 - 1 ≤ loss p q := by
  let x := (p + q) / 2
  have hx : 0 ≤ x := div_nonneg (add_nonneg hp.1 hq.1) (by norm_num)
  have hx' : x ≤ 1 := by unfold x; linarith [hp.2, hq.2]
  have h₁ : min (p * q) (1 / 2) ≤ x ^ 2 :=
    (min_le_left _ _).trans (by unfold x; nlinarith [sq_nonneg (p - q)])
  have h₂ : min ((1 - p) * (1 - q)) (1 / 2) ≤ (1 - x) ^ 2 :=
    (min_le_left _ _).trans (by unfold x; nlinarith [sq_nonneg (p - q)])
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold loss
  rcases le_total x (1 - Real.sqrt 2 / 2) with hl | hl
  · have h₃ := pow_le_pow_left₀ hx hl 2
    nlinarith [min_le_right ((1 - p) * (1 - q)) (1 / 2)]
  rcases le_total (Real.sqrt 2 / 2) x with hr | hr
  · have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr hx') (sub_le_sub_left hr 1) 2
    nlinarith [min_le_right (p * q) (1 / 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem attains :
    Real.sqrt 2 / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
    loss (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) = Real.sqrt 2 - 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht := Real.one_lt_sqrt_two
  refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
  unfold loss
  rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
  nlinarith

end FairBit


end StatisticalRounds
