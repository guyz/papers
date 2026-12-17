module
public import Strong23.Profile

/-! The exact weighted count, clearing denominators before summation. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {J H : Type} [Zero J] [DecidableEq J] [Fintype H]
def fee (b : ℕ) (i : J) := if i = 0 then b else 1
def payment (b : ℕ) (a : Labels H J) :=
  ∏ k, fee b (a k).1 * fee b (a k).2.1 * fee b (a k).2.2

theorem feeTotal (b : ℕ) (f : H → J) :
    (∏ k, fee b (f k)) * b ^ active f = b ^ card H := by
  have eq (i : J) : fee b i * b ^ bit i = b := by
    unfold fee bit
    split <;> simp
  simp only [active, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, eq,
    Finset.prod_const, Finset.card_univ]

theorem allEdges (b : ℕ) (a : Labels H J) :
    payment b a * b ^ weight a = b ^ (3 * card H) := by
  simp only [payment, Finset.prod_mul_distrib, weight, pow_add]
  rw [show 3 * card H = card H + card H + card H by omega, pow_add, pow_add]
  conv_rhs =>
    arg 1
    arg 1
    rw [← feeTotal b (fun k => (a k).1)]
  conv_rhs =>
    arg 1
    arg 2
    rw [← feeTotal b (fun k => (a k).2.1)]
  conv_rhs =>
    arg 2
    rw [← feeTotal b (fun k => (a k).2.2)]
  ring

theorem singleCost (b cut : ℕ) (hb : 0 < b) (a : Labels H J) :
    budget (b ^ 4) cut a * b ^ cut * b ^ (3 * card H) ≤
      (b ^ 4) ^ (4 * card H) * payment b a := by
  by_cases ha : weight a < cut
  · simp [budget, ha]
  rw [budget, ite_eq_right ha, ← allEdges b a, ← pow_mul, ← pow_mul]
  obtain ⟨h₁,h₂⟩ := lossBounds a
  rw [show ∀ l m p q : ℕ, l * m * (p * q) = l * m * q * p by intros; ring,
      ← pow_add, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

variable [Fintype J]
theorem feeSum (b : ℕ) (hb : 0 < b) (hj : card J ≤ 3) :
    ∑ i : J, fee b i ≤ b + 2 := by
  have e (i : J) : fee b i = (if (0 : J) = i then b - 1 else 0) + 1 := by
    by_cases hi : i = 0
    · subst i
      simp [fee, Nat.sub_add_cancel hb]
    · simp [fee, hi, Ne.symm hi]
  simp only [e, Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

variable [DecidableEq H]
theorem countBound (b cut : ℕ) (hb : 0 < b) (hj : card J ≤ 3) :
    (∑ a : Labels H J, budget (b ^ 4) cut a) * b ^ cut * b ^ (3 * card H) ≤
      (b ^ 4) ^ (4 * card H) * (b + 2) ^ (3 * card H) := by
  have h : (∑ a : Labels H J, payment b a) ≤ (b + 2) ^ (3 * card H) := by
    unfold payment Labels
    let e := fun (i : J × J × J) => fee b i.1 * fee b i.2.1 * fee b i.2.2
    have s : (∑ i, e i) = (∑ i : J, fee b i) ^ 3 := by
      simp only [e, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [← Fintype.prod_sum (fun _ : H => e), Finset.prod_const, Finset.card_univ, s,
      ← pow_mul]
    exact Nat.pow_le_pow_left (feeSum b hb hj) _
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => singleCost b cut hb a

end Strong23
