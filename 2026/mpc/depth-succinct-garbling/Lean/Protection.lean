import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Integrity of additive shares under adaptive changes

Each protected record consists of a field element x, an independent hidden salt a
and the check value a³ + ax. The adversary changes their sums by d, e and f.
We fix the adversary's coins and all information independent of the salts.
The next query can depend on all previous replies through arbitrary state.
-/

namespace Protection

variable {K : Type*} [Field K]

structure Shift (K : Type*) where
  d : K
  e : K
  f : K
  deriving DecidableEq

def unchanged : Shift K := ⟨0, 0, 0⟩

def tag (x a : K) : K := a ^ 3 + a * x

def valid (x : K) (u : Shift K) (a : K) : Prop :=
  tag (x + u.d) (a + u.e) = tag x a + u.f

variable [CharP K 2]

theorem discrepancy (x : K) (u : Shift K) (a : K) :
    tag (x + u.d) (a + u.e) - (tag x a + u.f) =
      u.e * a ^ 2 + (u.e ^ 2 + u.d) * a + u.e ^ 3 + u.e * x + u.e * u.d + u.f := by
  have h : (2 : K) = 0 := CharTwo.two_eq_zero
  unfold tag
  calc
    _ = u.e * a ^ 2 + (u.e ^ 2 + u.d) * a + u.e ^ 3 + u.e * x + u.e * u.d + u.f
        + 2 * (u.e * a ^ 2 + u.e ^ 2 * a - u.f) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

private theorem two_roots {x a b : K} {u : Shift K}
    (ha : valid x u a) (hb : valid x u b) (hne : a ≠ b) :
    u.e * (a + b) + (u.e ^ 2 + u.d) = 0 := by
  have h : (a - b) * (u.e * (a + b) + (u.e ^ 2 + u.d)) = 0 := by
    calc
      _ = (tag (x + u.d) (a + u.e) - (tag x a + u.f))
          - (tag (x + u.d) (b + u.e) - (tag x b + u.f)) := by
            rw [discrepancy, discrepancy]
            ring
      _ = 0 := by unfold valid at ha hb; rw [ha, hb, sub_self, sub_self, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem three_roots {x a b c : K} {u : Shift K}
    (ha : valid x u a) (hb : valid x u b) (hc : valid x u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : u = unchanged := by
  have h₁ := two_roots ha hb hab
  have h₂ := two_roots ha hc hac
  have h : u.e * (b - c) = 0 := by
    calc
      _ = (u.e * (a + b) + (u.e ^ 2 + u.d)) -
          (u.e * (a + c) + (u.e ^ 2 + u.d)) := by ring
      _ = 0 := by rw [h₁, h₂, sub_self]
  have he := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hbc)
  have hd : u.d = 0 := by simpa [he] using h₁
  have hf : u.f = 0 := by simpa [valid, he, hd] using ha.symm
  exact (show u = ⟨u.d, u.e, u.f⟩ from rfl).trans (by rw [he, hd, hf]; rfl)

variable [DecidableEq K] [Fintype K]

instance (x : K) (u : Shift K) (a : K) : Decidable (valid x u a) := by
  unfold valid
  infer_instance

def badSalts (x : K) (u : Shift K) : Finset K :=
  if u = unchanged then ∅ else Finset.univ.filter (valid x u)

theorem badSalts_card (x : K) (u : Shift K) : (badSalts x u).card ≤ 2 := by
  unfold badSalts
  split
  · simp
  · rename_i h
    by_contra! hlt
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hlt
    exact h (three_roots (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hc).2 hab hac hbc)

/-- Each query names a record, its original payload and the additive change. -/
structure Query (ι K : Type*) where
  record : ι
  value : K
  shift : Shift K

variable {ι S : Type*}

def realAnswer (salt : ι → K) (q : Query ι K) : Bool :=
  decide (valid q.value q.shift (salt q.record))

def idealAnswer (q : Query ι K) : Bool := decide (q.shift = unchanged)

omit [CharP K 2] in
theorem answer_eq (salt : ι → K) (q : Query ι K)
    (h : salt q.record ∉ badSalts q.value q.shift) :
    realAnswer salt q = idealAnswer q := by
  by_cases hu : q.shift = unchanged
  · simp [realAnswer, idealAnswer, hu, valid, unchanged]
  · have hv : ¬valid q.value q.shift (salt q.record) := by
      simpa [badSalts, hu] using h
    simp [realAnswer, idealAnswer, hu, hv]

variable (ask : S → Query ι K) (step : S → Bool → S)

/-- The hidden salts affect the strategy only through the earlier test replies. -/
def answers (oracle : Query ι K → Bool) : ℕ → S → List Bool
  | 0, _ => []
  | n+1, s =>
      let b := oracle (ask s)
      b :: answers oracle n (step s b)

variable [DecidableEq ι]

/-- Follow the path that rejects each change. This path uses no secret salts. -/
def exclusions : ℕ → S → Finset (ι × K)
  | 0, _ => ∅
  | n+1, s =>
      let q := ask s
      ((badSalts q.value q.shift).image (fun a => (q.record, a))) ∪
        exclusions n (step s (idealAnswer q))

theorem exclusions_card (n : ℕ) (s : S) :
    (exclusions ask step n s).card ≤ 2 * n := by
  induction n generalizing s with
  | zero => simp [exclusions]
  | succ n ih =>
    simp only [exclusions]
    apply (Finset.card_union_le _ _).trans
    have h := Finset.card_image_le (f := fun a => ((ask s).record, a))
      (s := badSalts (ask s).value (ask s).shift)
    have hb := h.trans (badSalts_card _ _)
    have ht := ih (step s (idealAnswer (ask s)))
    exact (Nat.add_le_add hb ht).trans (by omega)

omit [CharP K 2] in
theorem agreement (n : ℕ) (s : S) (salt : ι → K)
    (h : ∀ i, (i, salt i) ∉ exclusions ask step n s) :
    answers ask step (realAnswer salt) n s = answers ask step idealAnswer n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [exclusions] at h
    have hhead : salt (ask s).record ∉ badSalts (ask s).value (ask s).shift := by
      intro hm
      exact h (ask s).record (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, hm, rfl⟩))
    have htail := ih (step s (idealAnswer (ask s))) (fun i hi =>
      h i (Finset.mem_union_right _ hi))
    simp only [answers, answer_eq salt (ask s) hhead, htail]

omit [CharP K 2] in
theorem first_accepted_change (n : ℕ) (s : S) (salt : ι → K)
    (h : answers ask step (realAnswer salt) n s ≠ answers ask step idealAnswer n s) :
    ∃ i, (i, salt i) ∈ exclusions ask step n s := by
  by_contra! hn
  exact h (agreement ask step n s salt hn)

variable {Ω : Type*} [DecidableEq Ω]

/-- A uniform finite experiment with uniform marginal salts has discrepancy
probability at most 2n / |K|. The denominator is cleared so the statement also
makes sense for the empty sample space. No independence between salts is needed. -/
theorem adaptive_count (n : ℕ) (s : S) (samples : Finset Ω) (salt : Ω → ι → K)
    (uniform : ∀ i a, (samples.filter (fun w => salt w i = a)).card *
      Fintype.card K = samples.card) :
    (samples.filter (fun w =>
      answers ask step (realAnswer (salt w)) n s ≠ answers ask step idealAnswer n s)).card *
        Fintype.card K ≤ (2 * n) * samples.card := by
  let bad := exclusions ask step n s
  let fibers := fun p : ι × K => samples.filter (fun w => salt w p.1 = p.2)
  have sub : (samples.filter (fun w =>
      answers ask step (realAnswer (salt w)) n s ≠ answers ask step idealAnswer n s))
      ⊆ bad.biUnion fibers := by
    intro w hw
    obtain ⟨hw₀, hw₁⟩ := Finset.mem_filter.mp hw
    obtain ⟨i, hi⟩ := first_accepted_change ask step n s (salt w) hw₁
    exact Finset.mem_biUnion.mpr ⟨(i, salt w i), hi, Finset.mem_filter.mpr ⟨hw₀, rfl⟩⟩
  calc
    _ ≤ (∑ p ∈ bad, (fibers p).card) * Fintype.card K :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = bad.card * samples.card := by
      rw [Finset.sum_mul]
      exact Finset.sum_const_nat (fun p _ => uniform p.1 p.2)
    _ ≤ _ := Nat.mul_le_mul_right _ (exclusions_card ask step n s)

end Protection

#print axioms Protection.discrepancy
#print axioms Protection.three_roots
#print axioms Protection.badSalts_card
#print axioms Protection.answer_eq
#print axioms Protection.exclusions_card
#print axioms Protection.agreement
#print axioms Protection.first_accepted_change
#print axioms Protection.adaptive_count
