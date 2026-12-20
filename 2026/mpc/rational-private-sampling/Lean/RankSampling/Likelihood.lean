import RankSampling.Tree

/-! Conditional bit probabilities and the likelihood form of transcript privacy. -/
noncomputable section
namespace RankSampling
variable {K A B Z : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- F and G are positive likelihoods of output labels on the two input sets.
H is the likelihood of reaching the current prefix relative to the reference
inputs. The equations in a step are the two chain rules for the prefix.
The probability q of the first child depends only on the speaker's input. -/
inductive Flow (F : A → Z → K) (G : B → Z → K) : ℕ → Law K Z → (A → B → K) → Prop
| leaf (n : ℕ) (z : Z) : Flow F G n (point z) (fun i j => F i z * G j z)
| step {n : ℕ} {p : K} {μ ν : Law K Z} {H L R q : A → B → K}
    (hp : 0 < p) (hp' : p < 1) (pos : ∀ i j, 0 < H i j)
    (prob : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (locality : (∀ i j j', q i j = q i j') ∨ (∀ i i' j, q i j = q i' j))
    (low : ∀ i j, q i j * H i j = p * L i j)
    (high : ∀ i j, (1 - q i j) * H i j = (1 - p) * R i j)
    (hl : Flow F G n μ L) (hr : Flow F G n ν R) :
    Flow F G (n+1) (mix p μ ν) H

variable {F : A → Z → K} {G : B → Z → K} {n : ℕ}
    {μ : Law K Z} {H : A → B → K}

def mass (F : A → Z → K) (G : B → Z → K) (μ : Law K Z) (i : A) (j : B) :=
  μ (fun z => F i z * G j z)

omit [IsStrictOrderedRing K] in
theorem Flow.extra (h : Flow F G n μ H) : Flow F G (n+1) μ H := by
  induction h with
  | leaf _ z => exact leaf _ z
  | step a b c d e f g _ _ u v => exact step a b c d e f g u v

omit [IsStrictOrderedRing K] in
theorem Flow.value (h : Flow F G n μ H) : H = mass F G μ := by
  induction h with
  | leaf _ z => rfl
  | @step n p μ ν H L R q hp hp' pos prob localq l r _ _ u v =>
    subst L R
    funext i j
    change H i j = p * mass F G μ i j + (1-p) * mass F G ν i j
    rw [← l, ← r]
    ring

theorem Flow.sound (h : Flow F G n μ H) (i₀ : A) (j₀ : B)
    (fi : ∀ z, F i₀ z = 1) (gj : ∀ z, G j₀ z = 1) : Tree F G n μ := by
  induction h with
  | leaf _ z => exact .leaf _ z
  | @step n p μ ν H L R q hp hp' pos prob localq l r hl hr u v =>
    have el := hl.value
    have er := hr.value
    have l0 (i j) : L i j = μ (F i) * μ (G j) := by rw [el]; exact u.prod i j
    have r0 (i j) : R i j = ν (F i) * ν (G j) := by rw [er]; exact v.prod i j
    have f0 : F i₀ = fun _ => 1 := funext fi
    have g0 : G j₀ = fun _ => 1 := funext gj
    have hl0 : L i₀ j₀ = 1 := by rw [l0, f0, g0, u.const, one_mul]
    have hr0 : R i₀ j₀ = 1 := by rw [r0, f0, g0, v.const, one_mul]
    have h0 : H i₀ j₀ = 1 := by
      have e := l i₀ j₀
      have e' := r i₀ j₀
      rw [hl0] at e
      rw [hr0] at e'
      linarith only [e, e']
    have q0 : q i₀ j₀ = p := by simpa only [h0, hl0, mul_one] using l i₀ j₀
    have same (i j) (hq : q i j = p) : L i j = R i j := by
      have e := l i j
      have e' := r i j
      rw [hq] at e e'
      exact (mul_left_cancel₀ hp.ne' e).symm.trans (mul_left_cancel₀ (sub_pos.mpr hp').ne' e')
    refine Tree.step hp.le hp'.le u v ?_
    rcases localq with a|b
    · right
      intro j
      have h := same i₀ j ((a i₀ j j₀).trans q0)
      rwa [l0,r0,f0,u.const,v.const,one_mul,one_mul] at h
    · left
      intro i
      have h := same i j₀ ((b i i₀ j₀).trans q0)
      rwa [l0,r0,g0,u.const,v.const,mul_one,mul_one] at h

private theorem positive (h : Tree F G n μ) (f : Z → K)
    (hf : ∀ z, 0 < f z) : 0 < μ f := by
  induction h with
  | leaf _ z => exact hf z
  | @step n p μ ν hp hq _ _ _ ih jh =>
    unfold mix
    rcases hp.eq_or_lt with e|e
    · rw [← e, zero_mul, sub_zero, one_mul, zero_add]
      exact jh
    exact add_pos_of_pos_of_nonneg (mul_pos e ih) (mul_nonneg (sub_nonneg.mpr hq) jh.le)


theorem Tree.flow (h : Tree F G n μ) (hf : ∀ i z, 0 < F i z)
    (hg : ∀ j z, 0 < G j z) : Flow F G n μ (mass F G μ) := by
  induction h with
  | leaf _ z => exact .leaf _ z
  | @step n p μ ν hp hp' u v same l r =>
    rcases hp.eq_or_lt with h0|p0
    · have h : mix p μ ν = ν := by funext g; simp [mix, ← h0]
      rw [h]
      exact r.extra
    rcases hp'.eq_or_lt with h1|p1
    · have h : mix p μ ν = μ := by funext g; simp [mix, h1]
      rw [h]
      exact l.extra
    let H := mass F G (mix p μ ν)
    have hl (i j) : 0 < mass F G μ i j :=
      positive u _ fun z => mul_pos (hf i z) (hg j z)
    have hr (i j) : 0 < mass F G ν i j :=
      positive v _ fun z => mul_pos (hf i z) (hg j z)
    have val (i j) : H i j = p * mass F G μ i j + (1-p) * mass F G ν i j := rfl
    have pos (i j) : 0 < H i j := by
      rw [val]
      exact add_pos (mul_pos p0 (hl i j)) (mul_pos (sub_pos.mpr p1) (hr i j))
    let q := fun i j => p * mass F G μ i j / H i j
    have qeq (i j) : q i j * H i j = p * mass F G μ i j := div_mul_cancel₀ _ (pos i j).ne'
    refine Flow.step (q := q) p0 p1 pos ?_ ?_ qeq ?_ l r
    · intro i j
      refine ⟨div_nonneg (mul_pos p0 (hl i j)).le (pos i j).le, (div_le_iff₀ (pos i j)).mpr ?_⟩
      rw [one_mul, val]
      exact le_add_of_nonneg_right (mul_pos (sub_pos.mpr p1) (hr i j)).le
    · have fact (i j) : mass F G μ i j = μ (F i) * μ (G j) := u.prod i j
      have fact' (i j) : mass F G ν i j = ν (F i) * ν (G j) := v.prod i j
      rcases same with eq | eq
      · right
        intro i i' j
        apply (div_eq_div_iff (pos i j).ne' (pos i' j).ne').mpr
        simp only [val, fact, fact', eq]
        ring
      · left
        intro i j j'
        apply (div_eq_div_iff (pos i j).ne' (pos i j').ne').mpr
        simp only [val, fact, fact', eq]
        ring
    · intro i j
      change (1 - q i j) * H i j = _
      rw [sub_mul, one_mul, qeq, val, add_sub_cancel_left]

/-- At a unit root likelihood this is the exact transcript privacy criterion. -/
theorem compilation (i₀ : A) (j₀ : B)
    (fi : ∀ z, F i₀ z = 1) (gj : ∀ z, G j₀ z = 1)
    (hf : ∀ i z, 0 < F i z) (hg : ∀ j z, 0 < G j z)
    (hx : ∀ i, μ (F i) = 1) (hy : ∀ j, μ (G j) = 1) :
    Flow F G n μ (fun _ _ => 1) ↔ Tree F G n μ := by
  refine ⟨fun h => h.sound i₀ j₀ fi gj, fun h => ?_⟩
  have e : mass F G μ = fun _ _ => 1 := by
    funext i j
    unfold mass
    rw [h.prod, hx, hy, one_mul]
  rw [← e]
  exact h.flow hf hg


/-- Add a reference input and transform each coordinate by an invertible
affine map. Its slope is shared but the offset can depend on the input. -/
def recode (X : A → Z → K) (a : K) (b : A → K) : Option A → Z → K
  | none => fun _ => 1
  | some i => fun z => a * X i z + b i

private theorem coincide {X : A → Z → K} {a : K} {b : A → K}
    {ν : Law K Z} (ha : a ≠ 0)
    (u : μ (fun _ => 1) = 1) (v : ν (fun _ => 1) = 1)
    (e : ∀ i, μ (fun z => a * X i z + b i) = a * μ (X i) + b i)
    (f : ∀ i, ν (fun z => a * X i z + b i) = a * ν (X i) + b i) :
    (∀ i, μ (recode X a b i) = ν (recode X a b i)) ↔ ∀ i, μ (X i) = ν (X i) := by
  constructor
  · intro h i
    have h' := h (some i)
    simp only [recode, e, f] at h'
    exact mul_left_cancel₀ ha (add_right_cancel h')
  · rintro h (_|i)
    · exact u.trans v.symm
    · simp only [recode, e, f, h]

theorem tree_recode {a c : K} {b : A → K} {d : B → K} (ha : a ≠ 0) (hc : c ≠ 0) :
    Tree (recode F a b) (recode G c d) n μ ↔ Tree F G n μ := by
  constructor
  · intro h
    induction h with
    | leaf _ z => exact .leaf _ z
    | step hp hq l r eq u v =>
      refine Tree.step hp hq u v ?_
      exact eq.imp
        (coincide ha (l.const 1) (r.const 1) (fun i => l.affine _ _ _) (fun i => r.affine _ _ _)).mp
        (coincide hc (l.const 1) (r.const 1) (fun i => l.affine _ _ _) (fun i => r.affine _ _ _)).mp
  · intro h
    induction h with
    | leaf _ z => exact .leaf _ z
    | step hp hq l r eq u v =>
      refine Tree.step hp hq u v ?_
      exact eq.imp
        (coincide ha (l.const 1) (r.const 1) (fun i => l.affine _ _ _) (fun i => r.affine _ _ _)).mpr
        (coincide hc (l.const 1) (r.const 1) (fun i => l.affine _ _ _) (fun i => r.affine _ _ _)).mpr

end RankSampling
