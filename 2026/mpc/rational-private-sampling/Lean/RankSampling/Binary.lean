import RankSampling.Likelihood
import RankSampling.Basic

/-! A finite protocol tree with the individual transcripts kept distinct. -/
noncomputable section
open Finset
namespace RankSampling
variable {K A B Z T U : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def branch (q : A → B → K) (w : A → B → T → K) (v : A → B → U → K)
    (i : A) (j : B) : T ⊕ U → K :=
  Sum.elim (fun t => q i j * w i j t) (fun u => (1 - q i j) * v i j u)

/-- The transcript space of a leaf is a singleton. At each bit the
two spaces are tagged by the observed bit. There is no privacy
condition here, and either branch can have zero probability. -/
inductive Binary (K A B Z : Type) [Field K] [LinearOrder K] :
    ℕ → {T : Type} → [Fintype T] → (T → Z) → (A → B → T → K) → Prop
| leaf (n : ℕ) (z : Z) : Binary K A B Z n (fun _ : Unit => z) (fun _ _ _ => 1)
| step {n : ℕ} {T U : Type} [Fintype T] [Fintype U] {l : T → Z} {r : U → Z}
    {w : A → B → T → K} {v : A → B → U → K} {q : A → B → K}
    (prob : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (locality : (∀ i j j', q i j = q i j') ∨ (∀ i i' j, q i j = q i' j))
    (hl : Binary K A B Z n l w) (hr : Binary K A B Z n r v) :
    Binary K A B Z (n+1) (Sum.elim l r) (branch q w v)

variable [Fintype T] [Fintype U] {l : T → Z} {w : A → B → T → K} {n : ℕ}

theorem Binary.probability (h : Binary K A B Z n l w) (i : A) (j : B) :
    Probability (w i j) := by
  induction h with
  | leaf => simp [Probability]
  | @step n T U _ _ l r w v q prob _ _ _ u v' =>
    constructor
    · rintro (t|t)
      · exact mul_nonneg (prob i j).1 (u.1 t)
      · exact mul_nonneg (sub_nonneg.mpr (prob i j).2) (v'.1 t)
    · simp [branch, Fintype.sum_sum_type, ← mul_sum, u.2, v'.2]

def outputLaw (l : T → Z) (w : T → K) : Law K Z := fun f => ∑ t, w t * f (l t)

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem branch_law (l : T → Z) (r : U → Z) (q : A → B → K)
    (w : A → B → T → K) (v : A → B → U → K) (i : A) (j : B) :
    outputLaw (Sum.elim l r) (branch q w v i j) =
    mix (q i j) (outputLaw l (w i j)) (outputLaw r (v i j)) := by
  funext f
  simp only [outputLaw, Fintype.sum_sum_type, branch, Sum.elim_inl, Sum.elim_inr, mix,
    mul_assoc, ← mul_sum]

variable {F : A → Z → K} {G : B → Z → K} {H : A → B → K} {μ : Law K Z}
    {i₀ : A} {j₀ : B}

/-- Multiplying a conditional transcript probability by the current
likelihood gives its prescribed likelihood relative to the reference. -/
def Ratios (F : A → Z → K) (G : B → Z → K) (i₀ : A) (j₀ : B) (H : A → B → K)
    (l : T → Z) (w : A → B → T → K) : Prop :=
  ∀ i j t, H i j * w i j t = F i (l t) * G j (l t) * w i₀ j₀ t

theorem Flow.realize (h : Flow F G n μ H)
    (fi : ∀ z, F i₀ z = 1) (gj : ∀ z, G j₀ z = 1) :
    H i₀ j₀ = 1 ∧ ∃ (T : Type) (_ : Fintype T) (l : T → Z) (w : A → B → T → K),
      Binary K A B Z n l w ∧ outputLaw l (w i₀ j₀) = μ ∧ Ratios F G i₀ j₀ H l w := by
  induction h with
  | leaf n z =>
    refine ⟨by simp [fi, gj], Unit, inferInstance, _, _, .leaf n z, ?_, ?_⟩
    · funext f
      simp [outputLaw, point]
    · intro i j t
      rfl
  | @step n p μ ν H L R q hp hp' pos prob localq low high _ _ u v =>
    obtain ⟨hL,T,_,l,w,hl,el,rl⟩ := u
    obtain ⟨hR,U,_,r,v,hr,er,rr⟩ := v
    have h0 : H i₀ j₀ = 1 := by
      have e := low i₀ j₀
      have e' := high i₀ j₀
      rw [hL] at e
      rw [hR] at e'
      linarith only [e, e']
    have q0 : q i₀ j₀ = p := by simpa only [h0, hL, mul_one] using low i₀ j₀
    refine ⟨h0, T ⊕ U, inferInstance, _, _, .step prob localq hl hr, ?_, ?_⟩
    · rw [branch_law, q0, el, er]
    · rintro i j (t|t)
      · change H i j * (q i j * w i j t) = F i (l t) * G j (l t) * (q i₀ j₀ * w i₀ j₀ t)
        rw [← mul_assoc, mul_comm (H i j), low, mul_assoc, rl, q0]
        ring
      · change H i j * ((1-q i j) * v i j t) = F i (r t) * G j (r t) * ((1-q i₀ j₀) * v i₀ j₀ t)
        rw [← mul_assoc, mul_comm (H i j), high, mul_assoc, rr, q0]
        ring


private theorem edge (bin : Binary K A B Z n l w)
    (hf : ∀ i z, 0 < F i z) (hg : ∀ j z, 0 < G j z)
    (q : A → B → K)
    (rat : ∀ i j t, H i j * (q i j * w i j t) =
      F i (l t) * G j (l t) * (q i₀ j₀ * w i₀ j₀ t)) :
    ∃ L : A → B → K, (∀ i j, 0 < L i j) ∧ (∀ i j, q i j * H i j = q i₀ j₀ * L i j) ∧
      (0 < q i₀ j₀ → Ratios F G i₀ j₀ L l w) := by
  let L := fun i j => ∑ t, F i (l t) * G j (l t) * w i₀ j₀ t
  have eq (i j t) : (q i j * H i j) * w i j t =
      q i₀ j₀ * (F i (l t) * G j (l t) * w i₀ j₀ t) := by
    rw [mul_comm (q i j) (H i j), mul_assoc, rat]
    ring
  have low (i j) : q i j * H i j = q i₀ j₀ * L i j := by
    simpa only [L, ← mul_sum, (bin.probability i j).2, mul_one] using
      sum_congr (s₁ := univ) rfl (fun t _ => eq i j t)
  refine ⟨L, ?_, low, ?_⟩
  · intro i j
    have hw := bin.probability i₀ j₀
    have ht : ∃ t, 0 < w i₀ j₀ t := by
      by_contra! hc
      have e : ∑ t, w i₀ j₀ t ≤ 0 := sum_nonpos fun t _ => hc t
      exact one_pos.not_ge (hw.2 ▸ e)
    obtain ⟨t,ht⟩ := ht
    exact sum_pos' (fun t _ => mul_nonneg (mul_pos (hf i _) (hg j _)).le (hw.1 t))
      ⟨t, mem_univ _, mul_pos (mul_pos (hf i _) (hg j _)) ht⟩
  · intro hp i j t
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc, ← low, eq]

/-- Recover both prefix equations from the transcript probabilities.
An edge absent at the reference input can be deleted without
increasing the budget. -/
theorem Binary.flow (bin : Binary K A B Z n l w)
    (hf : ∀ i z, 0 < F i z) (hg : ∀ j z, 0 < G j z)
    (pos : ∀ i j, 0 < H i j) (rat : Ratios F G i₀ j₀ H l w) :
    Flow F G n (outputLaw l (w i₀ j₀)) H := by
  induction bin generalizing H with
  | leaf n z =>
    have e : H = fun i j => F i z * G j z := by
      funext i j
      simpa only [mul_one] using rat i j ()
    have law : outputLaw (fun _ : Unit => z) (fun _ => (1 : K)) = point z := by
      funext f
      simp [outputLaw, point]
    rw [e,law]
    exact .leaf _ _
  | @step n T U _ _ l r w v q prob localq hl hr u v' =>
    obtain ⟨L,hL,low,rl⟩ := edge (H := H) (i₀ := i₀) (j₀ := j₀) hl hf hg q
      (fun i j t => rat i j (.inl t))
    obtain ⟨R,hR,high,rr⟩ := edge (H := H) (i₀ := i₀) (j₀ := j₀) hr hf hg
      (fun i j => 1 - q i j) (fun i j t => rat i j (.inr t))
    have mean (i j) : H i j = q i₀ j₀ * L i j + (1 - q i₀ j₀) * R i j := by
      rw [← low, ← high]
      ring
    rw [branch_law]
    rcases (prob i₀ j₀).1.eq_or_lt with e | hp
    · have eH : H = R := by funext i j; simpa [← e] using mean i j
      have law : ∀ μ ν : Law K Z, mix (q i₀ j₀) μ ν = ν := by
        intro μ ν; funext f; simp [mix, ← e]
      rw [eH,law]
      exact (v' hR (rr (by simp [← e]))).extra
    rcases (prob i₀ j₀).2.eq_or_lt with e | hp'
    · have eH : H = L := by funext i j; simpa [e] using mean i j
      have law : ∀ μ ν : Law K Z, mix (q i₀ j₀) μ ν = μ := by
        intro μ ν; funext f; simp [mix, e]
      rw [eH,law]
      exact (u hL (rl hp)).extra
    exact .step hp hp' pos prob localq low high (u hL (rl hp)) (v' hR (rr (sub_pos.mpr hp')))

end RankSampling
