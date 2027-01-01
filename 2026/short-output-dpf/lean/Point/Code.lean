import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/- Exact finite code existence.  The proof uses a weighted counting argument
   over all possible inner words, then polynomial evaluation. -/
namespace Point.Code
open Finset
variable {A I : Type} [Fintype A] [DecidableEq I]

def agree (a b : A → I) : ℕ := ∑ j, if a j = b j then 1 else 0
def hd (a b : A → I) : ℕ := ∑ j, if a j = b j then 0 else 1

theorem partition (a b : A → I) : agree a b + hd a b = Fintype.card A := by
  unfold hd agree
  rw [← sum_add_distrib]
  convert (show (∑ _j : A, (1:ℕ)) = Fintype.card A by simp) using 1
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem agree_symm (a b : A → I) : agree a b = agree b a := by
  unfold agree
  apply sum_congr rfl
  intro j _
  by_cases e : a j = b j
  · simp [e]
  · simp [e, Ne.symm e]

variable {Q h s d : ℕ}

theorem weight (a : Fin (4*h) → Fin Q) :
    ∑ x : Fin (4*h) → Fin Q, Q ^ agree a x ≤ (2 * Q) ^ (4*h) := by
  let f := fun (j : Fin (4*h)) (u : Fin Q) => Q ^ (if a j = u then 1 else 0 : ℕ)
  have bound (j : Fin (4*h)) : ∑ u, f j u ≤ 2*Q := by
    calc
      ∑ u, f j u ≤ ∑ u : Fin Q, ((if a j = u then Q else 0) + 1) := by
        apply sum_le_sum
        intro u _
        unfold f
        by_cases e : a j = u <;> simp [e]
      _ = 2*Q := by simp [sum_add_distrib, two_mul]
  calc
    _ = ∑ x : Fin (4*h) → Fin Q, ∏ j, f j (x j) := by
          apply sum_congr rfl
          intro x _
          unfold agree f
          exact (prod_pow_eq_pow_sum _ _ _).symm
    _ = ∏ j, ∑ u, f j u := (Fintype.prod_sum f).symm
    _ ≤ ∏ _j : Fin (4*h), 2*Q :=
          Finset.prod_le_prod (fun j _ => bound j)
    _ = _ := by simp

theorem weightedBudget (hdim : 6 ≤ d) (fit : 3*s ≤ d*h) :
    (2:ℕ)^s * (2 * 2^d)^(4*h) ≤ (2^d)^(4*h) * (2^d)^h := by
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have aux := Nat.mul_le_mul_right h hdim
  omega

theorem extend (S : Finset (Fin (4*h) → Fin Q)) (pos : Q > 0)
    (budget : S.card * (2*Q)^(4*h) < Q^(4*h) * Q^h) :
    ∃ x, ∀ a ∈ S, agree a x < h := by
  have hsum : (∑ x : Fin (4*h) → Fin Q, ∑ a ∈ S, Q ^ agree a x)
              < ∑ _x : Fin (4*h) → Fin Q, Q ^ h := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (fun a (_ : a ∈ S) => weight a))
    simpa using budget
  obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hsum
  refine ⟨x, fun a ha => ?_⟩
  have t := (Finset.single_le_sum (f := fun b => Q ^ agree b x)
    (fun _ _ => Nat.zero_le _) ha).trans_lt hx
  by_contra! bad
  exact t.not_ge (Nat.pow_le_pow_right pos bad)

theorem greedy (k : ℕ) (hdim : 6 ≤ d) (fit : 3*s ≤ d*h) (size : k ≤ 2^s) :
    ∃ S : Finset (Fin (4*h) → Fin (2^d)), S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agree x y < h := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, sk, sep⟩ := ih (by omega)
    have budget := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (show S.card < 2^s by omega) (by positivity)) (weightedBudget hdim fit)
    obtain ⟨x,hx⟩ := extend S (by positivity) budget
    have new : x ∉ S := by
      intro he
      have hxx := hx x he
      simp [agree] at hxx
      omega
    refine ⟨insert x S, by rw [card_insert_of_notMem new, sk], ?_⟩
    intro a ha b hb diff
    rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hbS
    · exact (diff rfl).elim
    · rw [agree_symm]
      exact hx b hbS
    · exact hx a haS
    · exact sep a haS b hbS diff

theorem inner (F : Type) [Fintype F] (cardF : Fintype.card F = 2^s)
    (hdim : 6 ≤ d) (fit : 3*s ≤ d*h) :
    ∃ c : F → Fin (4*h) → Fin (2^d), ∀ x y, x ≠ y → 3*h ≤ hd (c x) (c y) := by
  obtain ⟨S, size, sep⟩ := greedy (2^s) hdim fit le_rfl
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card S by simp [size,cardF])
  refine ⟨fun a => f a, ?_⟩
  intro x y diff
  have sep' := sep (f x) (f x).property (f y) (f y).property
    (fun e => diff (f.injective (Subtype.ext e)))
  have tot := partition (f x).val (f y).val
  rw [Fintype.card_fin] at tot
  dsimp
  omega

open Polynomial

theorem outer {U F : Type} [Fintype U] [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (pos : 1 ≤ n) (size : Fintype.card U ≤ (Fintype.card F)^n) :
    ∃ c : U → F → F, ∀ x y, x ≠ y → agree (c x) (c y) < n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (Fin n → F) by simpa using size)
  let p (x : U) := ofFn n (e x)
  refine ⟨fun x i => (p x).eval i, ?_⟩
  intro x y diff
  have ne : p x - p y ≠ 0 := sub_ne_zero.mpr (fun eq =>
    diff (e.injective (injective_ofFn n eq)))
  have deg : (p x - p y).natDegree < n :=
    (natDegree_sub_le _ _).trans_lt
      (max_lt (ofFn_natDegree_lt pos _) (ofFn_natDegree_lt pos _))
  unfold agree
  rw [← card_filter]
  apply lt_of_le_of_lt _ deg
  apply card_le_degree_of_subset_roots
  intro z hz
  simp only [mem_val, mem_filter, mem_univ, true_and] at hz
  rw [mem_roots ne, IsRoot.def, eval_sub, hz, sub_self]

theorem concatenate {F U : Type} [Fintype F] [DecidableEq F]
    (a : U → F → F) (b : F → Fin (4*h) → Fin Q)
    (sep : ∀ x y, x ≠ y → 3*h ≤ hd (b x) (b y))
    (x y : U) :
    3*h * hd (a x) (a y) ≤ hd (fun i : F × Fin (4*h) => b (a x i.1) i.2)
                                  (fun i => b (a y i.1) i.2) := by
  unfold hd
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases e : a x i = a y i
  · rw [ite_eq_left e, mul_zero]
    exact Nat.zero_le _
  rw [ite_eq_right e, mul_one]
  exact sep _ _ e

/-- Existence of a single family of distance codes for both constructions. -/
theorem code (U : Type) [Fintype U] (size : Fintype.card U ≤ 2^(s * 2^(s-4)))
    (hs : 6 ≤ s) (dim : 6 ≤ d) (fit : 3*s ≤ d*h) :
    ∃ (A : Type) (_ : Fintype A) (c : U → A → Fin (2^d)),
      Fintype.card A = 2^s * (4*h) ∧
      ∀ x y, x ≠ y → 2 * Fintype.card A ≤ 3 * hd (c x) (c y) := by
  classical
  let F := GaloisField 2 s
  let _ : Fintype F := Fintype.ofFinite _
  have cf : Fintype.card F = 2^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (by omega)
  have cf' : Fintype.card F = 16 * 2^(s-4) := by
    rw [cf, show (16:ℕ) = 2^4 by decide, ← pow_add, Nat.add_sub_of_le (show 4 ≤ s by omega)]
  obtain ⟨a,ha⟩ := outer (U := U) (F := F) (n := 2^(s-4)) (Nat.pow_pos (by decide))
    (by rw [cf, ← pow_mul]; exact size)
  obtain ⟨b,hb⟩ := inner F cf dim fit
  refine ⟨F × Fin (4*h), inferInstance, fun x i => b (a x i.1) i.2, ?_, ?_⟩
  · simp [cf]
  intro x y diff
  have hp := partition (a x) (a y)
  have hx := ha x y diff
  rw [cf'] at hp
  have lower : 8 * Fintype.card F ≤ 9 * hd (a x) (a y) := by rw [cf']; omega
  rw [Fintype.card_prod, Fintype.card_fin]
  exact le_trans (by simpa only [mul_comm, mul_left_comm, mul_assoc,
    show 8=2*4 from rfl, show 9=3*3 from rfl] using Nat.mul_le_mul_right h lower)
      (Nat.mul_le_mul_left 3 (concatenate a b hb x y))

end Point.Code
