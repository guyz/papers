module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Powerset
public section

/-! Reference laws of binary protocols and their mixed moments. -/
noncomputable section
open Finset
namespace RankSampling
variable {K A B Z : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A reference law is recorded by the expectations it gives to observables.
The inductive constructors of Tree enforce normalization and positivity. -/
abbrev Law (K Z : Type) := (Z → K) → K

def point (z : Z) : Law K Z := fun f => f z

def mix (p : K) (μ ν : Law K Z) : Law K Z :=
  fun f => p * μ f + (1 - p) * ν f

/-- Binary splitting with at most n transmitted bits. The coordinates of
the nonspeaker have the same conditional means in the two branches. -/
inductive Tree (X : A → Z → K) (Y : B → Z → K) : ℕ → Law K Z → Prop
| leaf (n : ℕ) (z : Z) : Tree X Y n (point z)
| step {n : ℕ} {p : K} {μ ν : Law K Z} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hμ : Tree X Y n μ) (hν : Tree X Y n ν)
    (heq : (∀ i, μ (X i) = ν (X i)) ∨ (∀ j, μ (Y j) = ν (Y j))) :
    Tree X Y (n+1) (mix p μ ν)

namespace Tree
variable {X : A → Z → K} {Y : B → Z → K} {n : ℕ} {μ : Law K Z}

omit [IsStrictOrderedRing K] in
theorem extra (h : Tree X Y n μ) : Tree X Y (n+1) μ := by
  induction h with
  | leaf _ z => exact leaf _ z
  | step hp hq _ _ he hu hv => exact step hp hq hu hv he

omit [IsStrictOrderedRing K] in
theorem weaken {b : ℕ} (h : Tree X Y n μ) (hb : n ≤ b) : Tree X Y b μ := by
  induction hb with
  | refl => exact h
  | step _ ih => exact ih.extra

omit [IsStrictOrderedRing K] in
theorem prod (h : Tree X Y n μ) (i : A) (j : B) :
    μ (fun z => X i z * Y j z) = μ (X i) * μ (Y j) := by
  induction h with
  | leaf _ z => rfl
  | step hp hq _ _ he hu hv =>
    simp only [mix, hu, hv]
    rcases he with he | he
    · rw [he i]
      ring
    · rw [he j]
      ring

omit [IsStrictOrderedRing K] in
theorem const (h : Tree X Y n μ) (c : K) : μ (fun _ => c) = c := by
  induction h with
  | leaf _ z => rfl
  | step hp hq _ _ he hu hv => simp only [mix, hu, hv]; ring

theorem nonneg (h : Tree X Y n μ) {f : Z → K} (hf : ∀ z, 0 ≤ f z) : 0 ≤ μ f := by
  induction h with
  | leaf _ z => exact hf z
  | step hp hq _ _ _ hu hv =>
    exact add_nonneg (mul_nonneg hp hu) (mul_nonneg (sub_nonneg.mpr hq) hv)

omit [IsStrictOrderedRing K] in
theorem lin (h : Tree X Y n μ) (a b : K) (f g : Z → K) :
    μ (fun z => a * f z + b * g z) = a * μ f + b * μ g := by
  induction h with
  | leaf _ z => rfl
  | step hp hq _ _ he hu hv => simp only [mix, hu, hv]; ring

omit [IsStrictOrderedRing K] in
theorem affine (h : Tree X Y n μ) (a b : K) (f : Z → K) :
    μ (fun z => a * f z + b) = a * μ f + b := by
  simpa only [h.const, one_mul] using h.lin a 1 f (fun _ => b)

omit [IsStrictOrderedRing K] in
/-- Every prefix has a representation using at most one label per
leaf. Multiplicities can only reduce the number of distinct labels. -/
theorem support (h : Tree X Y n μ) [DecidableEq Z] :
    ∃ s : Finset Z, s.card ≤ 2^n ∧ ∀ f g : Z → K, (∀ z ∈ s, f z = g z) → μ f = μ g := by
  induction h with
  | leaf n z =>
    exact ⟨{z}, by simp; exact Nat.one_le_pow n _ (by decide), fun _ _ he => he z (by simp)⟩
  | @step n p μ ν hp hq hμ hν he hu hv =>
    obtain ⟨s, hs, h⟩ := hu
    obtain ⟨t, ht, h'⟩ := hv
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [pow_succ]
      exact (card_union_le s t).trans (by omega)
    · intro f g hfg
      simp only [mix, h f g (fun z hz => hfg z (mem_union_left _ hz)),
        h' f g (fun z hz => hfg z (mem_union_right _ hz))]


/-- An event of zero probability can be ignored in pointwise identities. -/
theorem ignore (h : Tree X Y n μ) {e f g : Z → K} (he : ∀ z, 0 ≤ e z)
    (hz : μ e = 0) (hfg : ∀ z, e z = 0 → f z = g z) : μ f = μ g := by
  induction h with
  | leaf n z => exact hfg z hz
  | @step n p μ ν hp hq hμ hν _ hu hv =>
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hp (hμ.nonneg he)) (mul_nonneg (sub_nonneg.mpr hq) (hν.nonneg he))).mp hz
    unfold mix
    apply congrArg₂ (· + ·)
    · rcases mul_eq_zero.mp a with h | h
      · simp [h]
      · rw [hu h]
    · rcases mul_eq_zero.mp b with h | h
      · simp [h]
      · rw [hv h]

end Tree

/-- The expectations under a finite mixture. -/
def average {M : Type} [Fintype M] (p : M → K) (f : M → Law K Z) : Law K Z :=
  fun g => ∑ i, p i * f i g

namespace Tree
variable {X : A → Z → K} {Y : B → Z → K} {n : ℕ} {M : Type}

private theorem partition [DecidableEq M] (s : Finset M) (k : ℕ) (h : s.card ≤ k + k) :
    ∃ t ⊆ s, t.card ≤ k ∧ (s \ t).card ≤ k := by
  by_cases hk : s.card ≤ k
  · exact ⟨s, Subset.rfl, hk, by simp⟩
  obtain ⟨t, hts, ht⟩ := le_card_iff_exists_subset_card.mp (le_of_not_ge hk)
  exact ⟨t, hts, ht.le, by rw [card_sdiff_of_subset hts, ht]; omega⟩

private def part (p : M → K) (f : M → Law K Z) (s : Finset M) : Law K Z :=
  fun g => (∑ i ∈ s, p i * f i g) / (∑ i ∈ s, p i)

omit [IsStrictOrderedRing K] in
private theorem part_val (p : M → K) (f : M → Law K Z) (s : Finset M)
    (hs : 0 < ∑ i ∈ s, p i) (g : Z → K) (c : K) (h : ∀ i, f i g = c) :
    part p f s g = c := by
  simp only [part, h, ← sum_mul]
  exact (div_eq_iff hs.ne').mpr (mul_comm _ _)

private theorem zero_contrib (p : M → K) (f : M → Law K Z) (s : Finset M)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 0) (g : Z → K) :
    ∑ i ∈ s, p i * f i g = 0 := by
  exact sum_eq_zero fun i hi => by
    rw [(sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp hs i hi, zero_mul]

/-- Binary coding of a multiway choice, keeping one side's observations
fixed at every new node. Empty and zero-probability sets need no choices. -/
private theorem choose_aux [DecidableEq M] (p : M → K) (f : M → Law K Z)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, Tree X Y n (f i))
    (hsame : (∃ a : A → K, ∀ x i, f i (X x) = a x) ∨
             (∃ b : B → K, ∀ y i, f i (Y y) = b y))
    {k : ℕ} {s : Finset M} (hsize : s.card ≤ 2^k) (hs : 0 < ∑ i ∈ s, p i) :
    Tree X Y (n+k) (part p f s) := by
  induction k generalizing s with
  | zero =>
    have hne : s.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
      exact lt_irrefl _ hs
    obtain ⟨a, ha⟩ := card_eq_one.mp (Nat.le_antisymm (by simpa using hsize) (card_pos.mpr hne))
    subst s
    rw [sum_singleton] at hs
    have e : part p f {a} = f a := by
      funext g
      simp only [part, sum_singleton]
      exact (div_eq_iff hs.ne').mpr (mul_comm _ _)
    rw [e, Nat.add_zero]
    exact hf a
  | succ k ih =>
    rw [pow_succ, mul_two] at hsize
    obtain ⟨t, ht, hts, hus⟩ := partition s (2^k) hsize
    let u := s \ t
    have hsu : ∑ i ∈ u, p i + ∑ i ∈ t, p i = ∑ i ∈ s, p i := sum_sdiff ht
    have hnum (g : Z → K) : ∑ i ∈ u, p i * f i g + ∑ i ∈ t, p i * f i g =
        ∑ i ∈ s, p i * f i g := sum_sdiff ht
    have pt : 0 ≤ ∑ i ∈ t, p i := sum_nonneg fun _ _ => hp _
    have pu : 0 ≤ ∑ i ∈ u, p i := sum_nonneg fun _ _ => hp _
    rw [Nat.add_succ]
    rcases pt.eq_or_lt with ht0 | pt
    · have e : part p f s = part p f u := by
        funext g
        simp only [part, ← hnum g, ← hsu, zero_contrib p f t hp ht0.symm, ← ht0, add_zero]
      rw [e]
      exact (ih hus (by change 0 < ∑ i ∈ u, p i; linarith)).extra
    rcases pu.eq_or_lt with hu0 | pu
    · have e : part p f s = part p f t := by
        funext g
        simp only [part, ← hnum g, ← hsu, zero_contrib p f u hp hu0.symm, ← hu0, zero_add]
      rw [e]
      exact (ih hts (by linarith)).extra
    let w := (∑ i ∈ u, p i) / (∑ i ∈ s, p i)
    have hpw : 0 ≤ w := div_nonneg pu.le hs.le
    have hqw : w ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
    have he : part p f s = mix w (part p f u) (part p f t) := by
      have hw : 1 - w = (∑ i ∈ t, p i) / (∑ i ∈ s, p i) := by
        dsimp [w]
        rw [sub_div' hs.ne']; congr 1; linarith
      funext g
      simp only [part, mix, hw, ← hnum g]
      unfold w
      field_simp
    rw [he]
    apply step hpw hqw (ih hus pu) (ih hts pt)
    rcases hsame with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl fun x => (part_val p f u pu _ _ (ha x)).trans (part_val p f t pt _ _ (ha x)).symm
    · exact Or.inr fun y => (part_val p f u pu _ _ (hb y)).trans (part_val p f t pt _ _ (hb y)).symm

theorem choose [Fintype M] (p : M → K) (f : M → Law K Z)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, Tree X Y n (f i))
    (hsame : (∃ a : A → K, ∀ x i, f i (X x) = a x) ∨
             (∃ b : B → K, ∀ y i, f i (Y y) = b y))
    {k : ℕ} (hsize : Fintype.card M ≤ 2^k) :
    Tree X Y (n+k) (average p f) := by
  classical
  have h := choose_aux p f hp hf hsame (s := univ) (k := k)
    (by simpa using hsize) (by rw [hp1]; exact one_pos)
  have e : part p f univ = average p f := by funext g; simp [part, hp1, average]
  exact e ▸ h

end Tree
end RankSampling
