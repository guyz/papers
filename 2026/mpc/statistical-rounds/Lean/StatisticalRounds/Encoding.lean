module

public import StatisticalRounds.Core

/-!
# Existential polynomial constraints for a bounded tree

The free variables are the entries of the desired table and an error
threshold. Every added variable ranges over the reals. The only disjunctions
choose a terminal or one of the two speakers at a node. Finite sums and
finite conjunctions carry their index type and a finite enumeration.
-/

@[expose] public section

noncomputable section
namespace StatisticalRounds.Encoding

open Finset

inductive Term (Γ : Type) : Type 1
  | var (i : Γ)
  | zero
  | one
  | add (a b : Term Γ)
  | sub (a b : Term Γ)
  | mul (a b : Term Γ)
  | sum (D : Type) [Fintype D] (f : D → Term Γ)

variable {Γ Λ : Type}

def Term.eval (ρ : Γ → ℝ) : Term Γ → ℝ
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | @Term.sum _ _ _ f => ∑ i, (f i).eval ρ

def Term.weaken : Term Γ → Term (Λ ⊕ Γ)
  | .var i => .var (.inr i)
  | .zero => .zero
  | .one => .one
  | .add a b => .add a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | @Term.sum _ D _ f => .sum D (fun i => (f i).weaken)

@[simp] theorem eval_weaken (t : Term Γ) (x : Λ → ℝ) (ρ : Γ → ℝ) :
    t.weaken.eval (Sum.elim x ρ) = t.eval ρ := by
  induction t <;> simp_all [Term.weaken, Term.eval]

/-- The syntax permits no negation of a quantified formula. -/
inductive Formula : Type → Type 1
  | eq {Γ : Type} (a b : Term Γ) : Formula Γ
  | le {Γ : Type} (a b : Term Γ) : Formula Γ
  | both {Γ : Type} (a b : Formula Γ) : Formula Γ
  | either {Γ : Type} (a b : Formula Γ) : Formula Γ
  | all {Γ : Type} (D : Type) [Fintype D] (body : D → Formula Γ) : Formula Γ
  | bind {Γ : Type} (D : Type) [Fintype D] (body : Formula (D ⊕ Γ)) : Formula Γ

def Formula.Holds : {Γ : Type} → Formula Γ → (Γ → ℝ) → Prop
  | _, .eq a b, ρ => a.eval ρ = b.eval ρ
  | _, .le a b, ρ => a.eval ρ ≤ b.eval ρ
  | _, .both a b, ρ => a.Holds ρ ∧ b.Holds ρ
  | _, .either a b, ρ => a.Holds ρ ∨ b.Holds ρ
  | _, @Formula.all _ _ _ f, ρ => ∀ i, (f i).Holds ρ
  | _, @Formula.bind _ _ _ f, ρ => ∃ x, f.Holds (Sum.elim x ρ)

def simplex {D : Type} [Fintype D] (p : D → Term Γ) : Formula Γ :=
  .both (.all D (fun i => .le .zero (p i))) (.eq (.sum D p) .one)

@[simp] theorem simplex_iff {D : Type} [Fintype D] (p : D → Term Γ) (ρ : Γ → ℝ) :
    (simplex p).Holds ρ ↔ Law (fun i => (p i).eval ρ) := by
  simp [simplex, Formula.Holds, Term.eval, Law]

/-- A nonnegative number with square equal to the square of a signed
difference represents its absolute value, including at zero. -/
def magnitude (d a : Term Γ) : Formula Γ :=
  .both (.le .zero d) (.eq (.mul d d) (.mul a a))

@[simp] theorem magnitude_iff (d a : Term Γ) (ρ : Γ → ℝ) :
    (magnitude d a).Holds ρ ↔ d.eval ρ = |a.eval ρ| := by
  simp only [magnitude, Formula.Holds, Term.eval]
  constructor
  · rintro ⟨hp, hs⟩
    rw [← abs_of_nonneg hp, ← sq_eq_sq_iff_abs_eq_abs, sq, sq, hs]
  · intro h
    rw [h, ← abs_mul, abs_of_nonneg (mul_self_nonneg (a.eval ρ))]
    exact ⟨abs_nonneg _, rfl⟩

variable {X Y A B : Type}
abbrev Params (Γ X Y A B : Type) := X × Y → A × B → Term Γ
abbrev Reach (Γ X Y : Type) := X × Y → Term Γ
abbrev Totals (Γ X Y A B : Type) := Coord X Y A B → Term Γ

def table (F : Params Γ X Y A B) (ρ : Γ → ℝ) : Table X Y A B :=
  fun i o => (F i o).eval ρ

def vals {D : Type} (v : D → Term Γ) (ρ : Γ → ℝ) : D → ℝ :=
  fun i => (v i).eval ρ

def liftTable (F : Params Γ X Y A B) : Params (Λ ⊕ Γ) X Y A B :=
  fun i o => (F i o).weaken

@[simp] theorem eval_liftTable (F : Params Γ X Y A B) (x : Λ → ℝ) (ρ : Γ → ℝ) :
    table (liftTable F) (Sum.elim x ρ) = table F ρ := by
  funext i o
  simp [table, liftTable]


variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

abbrev LeafVars (X Y A B : Type) :=
  SimKey X Y A B ⊕ (Bool × (X × Y) × (A × B))

/-- Each leaf chooses two independent local output laws and the auxiliary
absolute differences. Its simulator masses are already in the totals z. -/
def terminal (F : Params Γ X Y A B) (w : Reach Γ X Y) (z : Totals Γ X Y A B) :
    Formula Γ :=
  let u := fun x a => Term.var (Γ := LeafVars X Y A B ⊕ Γ) (.inl (.inl (.inl (x,a))))
  let v := fun y b => Term.var (Γ := LeafVars X Y A B ⊕ Γ) (.inl (.inl (.inr (y,b))))
  let d := fun p i o => Term.var (Γ := LeafVars X Y A B ⊕ Γ) (.inl (.inr (p,i,o)))
  let m := fun k => Term.weaken (Λ := LeafVars X Y A B) (z (.inl k))
  let real := fun i o => Term.weaken (Λ := LeafVars X Y A B) (z (.inr (.inr (i,o))))
  .bind (LeafVars X Y A B) <|
    .both (.all X (fun x => simplex (u x))) <|
    .both (.all Y (fun y => simplex (v y))) <|
    .both (.all _ (fun k => .le .zero (m k))) <|
    .both (.all (X × Y) (fun i => .all (A × B) (fun o =>
      .eq (real i o) (.mul (.mul (w i).weaken (u i.1 o.1)) (v i.2 o.2))))) <|
    .all Bool (fun p => .all (X × Y) (fun i =>
      .both (.all (A × B) (fun o =>
        magnitude (d p i o) (.sub (real i o) (.mul (F i o).weaken (m (key p i o))))))
        (.eq (.mul (.add .one .one) (z (.inr (.inl (p,i)))).weaken)
          (.sum (A × B) (fun o => d p i o)))))

def Terminal (F : Table X Y A B) (w : X × Y → ℝ) (z : Stats X Y A B) : Prop :=
  ∃ (u : X → A → ℝ) (v : Y → B → ℝ) (m : SimKey X Y A B → ℝ),
    (∀ x, Law (u x)) ∧ (∀ y, Law (v y)) ∧ (∀ k, 0 ≤ m k) ∧ z = leaf F w u v m

theorem terminal_iff (F : Params Γ X Y A B) (w : Reach Γ X Y) (z : Totals Γ X Y A B)
    (ρ : Γ → ℝ) : (terminal F w z).Holds ρ ↔ Terminal (table F ρ) (vals w ρ) (vals z ρ) := by
  simp only [terminal, Formula.Holds, simplex_iff, magnitude_iff, Term.eval, eval_weaken,
    Sum.elim_inl]
  constructor
  · rintro ⟨x, hu, hv, hm, he, hd⟩
    let u := fun i a => x (.inl (.inl (i,a)))
    let v := fun i b => x (.inl (.inr (i,b)))
    let m := fun k => (z (.inl k)).eval ρ
    refine ⟨u, v, m, hu, hv, hm, ?_⟩
    funext j
    rcases j with k | (⟨p,i⟩ | ⟨i,o⟩)
    · rfl
    · have hg := (hd p i).2
      simp_rw [(hd p i).1, he] at hg
      change (z (.inr (.inl (p,i)))).eval ρ = _
      simp only [leaf, table, realMass, vals, u, v, m]
      linarith
    · exact he i o
  · rintro ⟨u, v, m, hu, hv, hm, he⟩
    let d := fun p i o => |realMass (vals w ρ) u v i o - (table F ρ) i o * m (key p i o)|
    let x : LeafVars X Y A B → ℝ := Sum.elim
      (Sum.elim (fun xa => u xa.1 xa.2) (fun yb => v yb.1 yb.2))
      (fun a => d a.1 a.2.1 a.2.2)
    have h (j) : (z j).eval ρ = leaf (table F ρ) (vals w ρ) u v m j := congrFun he j
    refine ⟨x, hu, hv, ?_, ?_, ?_⟩
    · intro k
      rw [h]
      exact hm k
    · intro i o
      rw [h]
      rfl
    · intro p i
      constructor
      · intro o
        rw [h, h]
        rfl
      · rw [h]
        change (1 + 1) * ((∑ o, d p i o) / 2) = ∑ o, d p i o
        ring


abbrev StepVars (X Y A B : Type) (s : Side) (k : ℕ) :=
  ((Fin k) × Local X Y s) ⊕ ((Fin k) × Coord X Y A B)

abbrev Builder (X Y A B : Type) :=
  ∀ {Γ : Type}, Params Γ X Y A B → Reach Γ X Y → Totals Γ X Y A B → Formula Γ

/-- Quantify the next message probabilities and each child's summary.
The same sender choice must work on all input pairs. -/
def branch (k : ℕ) (s : Side) (child : Builder X Y A B)
    (F : Params Γ X Y A B) (w : Reach Γ X Y) (z : Totals Γ X Y A B) : Formula Γ :=
  let p := fun i l => Term.var (Γ := StepVars X Y A B s k ⊕ Γ) (.inl (.inl (i,l)))
  let q := fun i j => Term.var (Γ := StepVars X Y A B s k ⊕ Γ) (.inl (.inr (i,j)))
  .bind (StepVars X Y A B s k) <|
    .both (.all (Local X Y s) (fun l => simplex (fun i => p i l))) <|
    .both (.all (Coord X Y A B) (fun j =>
      .eq (.sum (Fin k) (fun i => q i j)) (z j).weaken)) <|
    .all (Fin k) (fun i => child (liftTable F)
       (fun a => .mul (w a).weaken (p i (own s a))) (q i))

def Branch (k r : ℕ) (s : Side)
    (F : Table X Y A B) (w : X × Y → ℝ) (z : Stats X Y A B) : Prop :=
  ∃ (p : Fin k → Local X Y s → ℝ) (q : Fin k → Stats X Y A B),
    (∀ i l, 0 ≤ p i l) ∧ HasSum p 1 ∧ HasSum q z ∧
    ∀ i, Tree F (fun I => I = Fin k) r (advance w s (p i)) (q i)

def Correct (k r : ℕ) (child : Builder X Y A B) : Prop :=
  ∀ {Γ} (F : Params Γ X Y A B) (w : Reach Γ X Y) (z : Totals Γ X Y A B) (ρ : Γ → ℝ),
    (child F w z).Holds ρ ↔ Tree (table F ρ) (fun I => I = Fin k) r (vals w ρ) (vals z ρ)

theorem branch_iff {k r : ℕ} {child : Builder X Y A B} (ih : Correct k r child)
    (s : Side) (F : Params Γ X Y A B) (w : Reach Γ X Y) (z : Totals Γ X Y A B)
    (ρ : Γ → ℝ) : (branch k s child F w z).Holds ρ ↔
    Branch k r s (table F ρ) (vals w ρ) (vals z ρ) := by
  unfold Correct at ih
  simp only [branch, Formula.Holds, simplex_iff, ih, Term.eval, eval_weaken,
    eval_liftTable, Sum.elim_inl]
  constructor
  · rintro ⟨x, hp, hq, hc⟩
    let p := fun i l => x (.inl (i,l))
    let q := fun i j => x (.inr (i,j))
    refine ⟨p, q, fun i l => (hp l).1 i, Pi.hasSum.mpr ?_, Pi.hasSum.mpr ?_, ?_⟩
    · intro l
      have h : ∑ i, p i l = 1 := (hp l).2
      simpa only [h, Pi.one_apply] using hasSum_fintype (fun i => p i l)
    · intro j
      have h : ∑ i, q i j = vals z ρ j := hq j
      simpa only [h] using hasSum_fintype (fun i => q i j)
    · intro i
      specialize hc i
      unfold vals at hc
      simp only [Term.eval, eval_weaken, Sum.elim_inl] at hc
      exact hc
  · rintro ⟨p, q, hn, hp, hq, hc⟩
    let x : StepVars X Y A B s k → ℝ :=
      Sum.elim (fun il => p il.1 il.2) (fun ij => q ij.1 ij.2)
    refine ⟨x, fun l => ⟨fun i => hn i l, ?_⟩, fun j => ?_, fun i => ?_⟩
    · exact (hasSum_fintype (fun i => p i l)).unique (Pi.hasSum.mp hp l)
    · exact (hasSum_fintype (fun i => q i j)).unique (Pi.hasSum.mp hq j)
    · unfold vals
      simp only [Term.eval, eval_weaken, Sum.elim_inl]
      exact hc i


/-- Recursive construction. A terminal node may occur at any remaining depth. -/
def encode (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (k : ℕ) :
    ℕ → Builder X Y A B
  | 0 => fun F w z => terminal F w z
  | r+1 => fun F w z =>
    .either (terminal F w z) (.either
      (branch k .alice (encode X Y A B k r) F w z)
      (branch k .bob (encode X Y A B k r) F w z))

omit [Fintype X] [Fintype Y] in
theorem Terminal.tree {k r : ℕ} {F : Table X Y A B} {w z}
    (h : Terminal F w z) : Tree F (fun I => I = Fin k) r w z := by
  obtain ⟨u, v, m, hu, hv, hm, rfl⟩ := h
  exact .stop u v m hu hv hm

omit [Fintype X] [Fintype Y] in
theorem Branch.tree {k r : ℕ} {s : Side} {F : Table X Y A B} {w z}
    (h : Branch k r s F w z) (hk : 0 < k) : Tree F (fun I => I = Fin k) (r + 1) w z := by
  obtain ⟨p, q, hn, hp, hq, hc⟩ := h
  exact .send s (Fin k) ⟨⟨0, hk⟩⟩ rfl p q hn hp hq hc

omit [Fintype X] [Fintype Y] in
theorem zero_tree {k : ℕ} {F : Table X Y A B} {w z} :
    Terminal F w z ↔ Tree F (fun I => I = Fin k) 0 w z := by
  refine ⟨Terminal.tree, fun h => ?_⟩
  cases h with
  | stop u v m hu hv hm => exact ⟨u, v, m, hu, hv, hm, rfl⟩

omit [Fintype X] [Fintype Y] in
theorem succ_tree {k r : ℕ} {F : Table X Y A B} {w z} (hk : 0 < k) :
    (Terminal F w z ∨ Branch k r .alice F w z ∨ Branch k r .bob F w z) ↔
    Tree F (fun I => I = Fin k) (r + 1) w z := by
  constructor
  · rintro (ht | ha | hb)
    · exact ht.tree
    · exact ha.tree hk
    · exact hb.tree hk
  · intro h
    cases h with
    | stop u v m hu hv hm => exact .inl ⟨u, v, m, hu, hv, hm, rfl⟩
    | send s I _ hI p q hn hp hq hc =>
      change I = Fin k at hI
      subst I
      cases s
      · exact .inr (.inl ⟨p, q, hn, hp, hq, hc⟩)
      · exact .inr (.inr ⟨p, q, hn, hp, hq, hc⟩)

theorem encode_correct {k : ℕ} (hk : 0 < k) (r : ℕ) :
    Correct k r (encode X Y A B k r) := by
  induction r with
  | zero =>
    intro Γ F w z ρ
    simp only [encode]
    exact (terminal_iff F w z ρ).trans zero_tree
  | succ r ih =>
    intro Γ F w z ρ
    simp only [encode]
    simp only [Formula.Holds, terminal_iff, branch_iff ih, succ_tree hk]


/-- Free variables consist of one threshold and all entries of the target table. -/
abbrev InputVars (X Y A B : Type) := Unit ⊕ ((X × Y) × (A × B))

def parameters (F : Table X Y A B) (ε : ℝ) : InputVars X Y A B → ℝ :=
  Sum.elim (fun _ => ε) (fun io => F io.1 io.2)

/-- The threshold formula can optionally impose an exact real output law. -/
def query (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (k r : ℕ) (correct : Bool) : Formula (InputVars X Y A B) :=
  let D := Coord X Y A B
  let Γ := D ⊕ InputVars X Y A B
  let F : Params Γ X Y A B := fun i o => .var (.inr (.inr (i,o)))
  let z : Totals Γ X Y A B := fun j => .var (.inl j)
  .bind D <|
    .both (encode X Y A B k r F (fun _ => .one) z) <|
    .both (.all _ (fun j => .eq (z (.inl j)) .one)) <|
    .both (.all Bool (fun p => .all (X × Y) (fun i =>
      .le (z (.inr (.inl (p,i)))) (.var (.inr (.inl ())))))) <|
    if correct then
      .all (X × Y) (fun i => .all (A × B) (fun o => .eq (z (.inr (.inr (i,o)))) (F i o)))
    else .eq .one .one

def Feasible (F : Table X Y A B) (alphabet : Type → Prop) (r : ℕ) (ε : ℝ)
    (correct : Bool) : Prop :=
  ∃ z, Realizes F alphabet r z ∧
    (∀ p i, z (.inr (.inl (p,i))) ≤ ε) ∧
    (correct = true → ∀ i o, z (.inr (.inr (i,o))) = F i o)

theorem query_iff {k : ℕ} (hk : 0 < k) (r : ℕ) (F : Table X Y A B) (ε : ℝ)
    (correct : Bool) :
    (query X Y A B k r correct).Holds (parameters F ε) ↔
      Feasible F (fun I => I = Fin k) r ε correct := by
  have ih : Correct k r (encode X Y A B k r) := encode_correct hk r
  unfold Correct at ih
  cases correct <;> simp [query, Formula.Holds, ih, parameters, Feasible, Realizes,
    Term.eval, and_assoc] <;> rfl

/-- The binary protocol test has no additional cap on changes of speaker. -/
theorem bit_query_iff (c : ℕ) (F : Table X Y A B) (ε : ℝ) (correct : Bool) :
    (query X Y A B 2 c correct).Holds (parameters F ε) ↔
      Feasible F (fun I => I = Fin 2) c ε correct :=
  query_iff (by decide) c F ε correct

/-- A single finite formula tests the threshold for protocols with no
message length bound. No bound is assumed on the probabilities' denominators. -/
theorem message_query_iff [Nonempty X] (r : ℕ) (F : Table X Y A B) (ε : ℝ)
    (correct : Bool) :
    (query X Y A B (bound X Y A B) r correct).Holds (parameters F ε) ↔
      Feasible F Countable r ε correct := by
  have hk : 0 < bound X Y A B :=
    lt_of_lt_of_le (lt_of_lt_of_le (Fintype.card_pos (α := X)) (le_max_left _ _))
      (Nat.le_add_right _ _)
  rw [query_iff hk]
  simp only [Feasible, compression_iff (le_refl (bound X Y A B))]

end StatisticalRounds.Encoding
