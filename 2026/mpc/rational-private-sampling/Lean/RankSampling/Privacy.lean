import RankSampling.Binary

/-! Exact passive simulation on the common-output transcript. -/
noncomputable section
open Finset
namespace RankSampling
variable {K A B Z T : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype T] [Fintype Z] [DecidableEq Z]

/-- The simulated record is drawn using just the first input and the output.
Equality of joint laws enforces correctness as well as conditional privacy. -/
def Sim (C : A → B → Z → K) (V : A → B → Z → T → K) : Prop :=
  ∃ S : A → Z → T → K, (∀ i z, Probability (S i z)) ∧
    ∀ i j z t, V i j z t = C i j z * S i z t

def observed (l : T → Z) (w : A → B → T → K) (i : A) (j : B) (z : Z) (t : T) : K :=
  if l t = z then w i j t else 0

def Private (C : A → B → Z → K) (l : T → Z) (w : A → B → T → K) : Prop :=
  Sim C (observed l w) ∧ Sim (flip C) (flip (observed l w))

def table (p : Z → K) (F : A → Z → K) (G : B → Z → K) (i : A) (j : B) (z : Z) : K :=
  p z * (F i z * G j z)

def expect (p : Z → K) : Law K Z := fun f => ∑ z, p z * f z

variable {l : T → Z} {w : A → B → T → K} {n : ℕ}
  {F : A → Z → K} {G : B → Z → K} {p : Z → K} {i₀ : A} {j₀ : B}

omit [IsStrictOrderedRing K] [Fintype Z] in
/-- The fixed-tree criterion for any strictly positive table.
The multipliers are normalized separately for each output. -/
theorem private_multipliers [Nonempty A] [Nonempty B] {C : A → B → Z → K}
    (hc : ∀ i j z, 0 < C i j z) :
    Private C l w ↔ ∃ c : T → K, (∀ t, 0 ≤ c t) ∧
      (∀ z, (∑ t, if l t = z then c t else 0) = 1) ∧
      ∀ i j t, w i j t = C i j (l t) * c t := by
  constructor
  · rintro ⟨⟨a,ha,ea⟩,⟨b,_,eb⟩⟩
    let i₀ := Classical.arbitrary A
    let j₀ := Classical.arbitrary B
    have eq (i z t) : a i z t = b j₀ z t :=
      mul_left_cancel₀ (hc i j₀ z).ne' ((ea i j₀ z t).symm.trans (eb j₀ i z t))
    refine ⟨fun t => a i₀ (l t) t, fun t => (ha i₀ _).1 t, ?_, ?_⟩
    · intro z
      rw [← (ha i₀ z).2]
      refine sum_congr rfl fun t _ => ?_
      split
      · next e => simp [e]
      · next e =>
        apply mul_left_cancel₀ (hc i₀ j₀ z).ne'
        rw [mul_zero, ← ea]
        simp [observed, e]
    · intro i j t
      dsimp only
      rw [eq, ← eq i]
      simpa [observed] using ea i j (l t) t
  · rintro ⟨c,hc',hs,he⟩
    let s := fun z t => if l t = z then c t else 0
    have hp (z) : Probability (s z) := ⟨fun t => by unfold s; split <;> simp [hc'], hs z⟩
    have e (i j z t) : observed l w i j z t = C i j z * s z t := by
      by_cases h : l t = z <;> simp [s, observed, h, he]
    exact ⟨⟨fun _ => s, fun _ => hp, e⟩, ⟨fun _ => s, fun _ => hp, fun j i => e i j⟩⟩

omit [IsStrictOrderedRing K] in
/-- The two input-dependent simulators force the same transcript multiplier.
No division by the probability of an unused output is needed. -/
theorem Private.ratios (h : Private (table p F G) l w)
    (fi : ∀ z, F i₀ z = 1) (gj : ∀ z, G j₀ z = 1) (hf : ∀ i z, 0 < F i z) :
    outputLaw l (w i₀ j₀) = expect p ∧ Ratios F G i₀ j₀ (fun _ _ => 1) l w := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,_,eb⟩⟩ := h
  have ref (z) : ∑ t, observed l w i₀ j₀ z t = p z := by
    simp only [ea, table, fi, gj, mul_one, ← mul_sum, (ha i₀ z).2]
  constructor
  · funext f
    unfold outputLaw expect
    conv_rhs => arg 2; ext z; rw [← ref z, sum_mul]
    rw [sum_comm]
    simp [observed, ite_mul]
  · intro i j t
    have same : p (l t) * a i (l t) t = w i₀ j₀ t := by
      have e := (ea i j₀ (l t) t).symm.trans (eb j₀ i (l t) t)
      simp only [flip, table, gj, mul_one] at e
      have eq : p (l t) * a i (l t) t = p (l t) * b j₀ (l t) t := by
        apply mul_left_cancel₀ (hf i (l t)).ne'
        simpa only [mul_left_comm (F i (l t)), mul_assoc] using e
      rw [eq]
      simpa [flip, observed, table, fi, gj] using (eb j₀ i₀ (l t) t).symm
    rw [one_mul, ← same]
    have e := ea i j (l t) t
    simp only [observed, ite_true, table] at e
    rw [e]; ring

omit [DecidableEq Z] [Fintype Z] in
/-- Conditional laws of a finite measure. For an event of mass zero,
use any specified probability law on the same space. -/
theorem conditional {u d : T → K} {x : K} (hu : ∀ t, 0 ≤ u t)
    (hs : ∑ t, u t = x) (hd : Probability d) :
    ∃ s : T → K, Probability s ∧ ∀ t, u t = x * s t := by
  subst x
  by_cases he : ∑ t, u t = 0
  · refine ⟨d, hd, fun t => ?_⟩
    rw [he,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun t _ => hu t)).mp he t (mem_univ _)
  · refine ⟨fun t => u t / ∑ r, u r, ⟨fun t => div_nonneg (hu t)
      (sum_nonneg fun r _ => hu r), ?_⟩, fun t => ?_⟩
    · rw [← sum_div, div_self he]
    · exact (mul_div_cancel₀ _ he).symm


/-- One simulator works for either party. It samples a transcript from
the reference law conditional on the output. -/
theorem Ratios.private (h : Ratios F G i₀ j₀ (fun _ _ => 1) l w)
    (bin : Binary K A B Z n l w) (eq : outputLaw l (w i₀ j₀) = expect p) :
    Private (table p F G) l w := by
  have hw := bin.probability i₀ j₀
  have slice (z) : ∑ t, observed l w i₀ j₀ z t = p z := by
    simpa [observed, outputLaw, expect, mul_ite] using
      congrFun eq (fun z' => if z' = z then 1 else 0)
  have nonneg (z : Z) (t) : 0 ≤ observed l w i₀ j₀ z t := by
    unfold observed
    split
    · exact hw.1 t
    · exact le_rfl
  choose s hs he using fun z => conditional (nonneg z) (slice z) hw
  have full (i j z t) : observed l w i j z t = table p F G i j z * s z t := by
    rw [table, mul_right_comm, ← he]
    by_cases e : l t = z
    · subst z
      simpa [observed, mul_comm] using h i j t
    · simp [observed, e]
  exact ⟨⟨fun _ => s, fun _ => hs, full⟩, ⟨fun _ => s, fun _ => hs, fun j i => full i j⟩⟩

/-- Feasibility by public bits with a common leaf label and a simulator
for each party's transcript. -/
def PrivateBits (C : A → B → Z → K) (n : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (l : T → Z) (w : A → B → T → K),
    Binary K A B Z n l w ∧ Private C l w

/-- The prefix equations are equivalent to a binary protocol with
correctness and both transcript simulators. -/
theorem private_iff (fi : ∀ z, F i₀ z = 1) (gj : ∀ z, G j₀ z = 1)
    (hf : ∀ i z, 0 < F i z) (hg : ∀ j z, 0 < G j z) :
    PrivateBits (table p F G) n ↔ Flow F G n (expect p) (fun _ _ => 1) := by
  constructor
  · rintro ⟨T,_,l,w,bin,h⟩
    obtain ⟨eq,rat⟩ := h.ratios fi gj hf
    rw [← eq]
    exact bin.flow hf hg (fun _ _ => one_pos) rat
  · intro h
    obtain ⟨_,T,_,l,w,bin,eq,rat⟩ := h.realize fi gj
    exact ⟨T,_,l,w,bin,rat.private bin eq⟩

end RankSampling
