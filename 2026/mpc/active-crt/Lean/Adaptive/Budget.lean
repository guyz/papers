module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
Exact natural-number accounting for the adaptive protocol. Bounds are
multiplied by the size of the tape space, so that no divisions by
probabilities or hypotheses about a nonzero conditional event are needed.
-/
@[expose] public section
namespace CRTActive
open Finset

private theorem square_le_two_pow {k : ℕ} (h : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith [Nat.mul_self_le_mul_self hk]

theorem referenceCharge {n N D lam c s : ℕ} (hD : D ≤ N) (hc : N+2 ≤ 2^c)
    (hs : lam + 2*n + 2*c + 40 ≤ s) :
    2^(lam+2) * (2^n * (n+1) * (D+10)^2) ≤ 2^s := by
  have ha : n + 1 ≤ 2^n := Nat.lt_two_pow_self
  have hb : D + 10 ≤ 2^(c+3) := by
    rw [pow_add]
    norm_num
    omega
  calc
    _ ≤ 2^(lam+2) * (2^n * 2^n * (2^(c+3))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hb _))
    _ = 2^(lam+2+(n+n+(c+3)*2)) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem boundaryCharge {n N lam c s B : ℕ} (hn : 2 ≤ n) (hc : N+2 ≤ 2^c)
    (hs : lam + 2*n + 2*c + 40 ≤ s) (hB : 2*s ≤ B) :
    2^(lam+2) * (2^13 * (N+s)^2 * (n+2)) ≤ 2^B := by
  have ha : n+2 ≤ 2^n := by
    have l : n-1+1 ≤ 2^(n-1) := Nat.lt_two_pow_self
    have p : 2^n = 2^(n-1)*2 := by
      calc
        2^n = 2^(n-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ = _ := pow_succ _ _
    omega
  have hb : N^2 ≤ 2^s := by
    calc
      N^2 ≤ (2^c)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ 2^s := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : s^2 ≤ 2^s := square_le_two_pow (by omega)
  have hu : (N+s)^2 ≤ 2^(s+2) := by
    rw [pow_add]
    norm_num
    nlinarith [sq_nonneg ((N:ℤ) - s)]
  calc
    _ ≤ 2^(lam+2) * (2^13 * 2^(s+2) * 2^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) ha)
    _ = 2^(lam+2+(13+(s+2)+n)) := by rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem cancelCharge {amount rate total x scale : ℕ}
    (pos : 0 < scale) (h : scale * amount ≤ x * total)
    (h' : rate * x ≤ scale) : rate * amount ≤ total := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    scale * (rate * amount) = rate * (scale * amount) := by ring
    _ ≤ rate * (x * total) := Nat.mul_le_mul_left _ h
    _ ≤ scale * total := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h'

theorem adaptiveBudgetHalf {n N D lam c s B total bad bd : ℕ}
    (hn : 2 ≤ n) (hD : D ≤ N) (hc : N+2 ≤ 2^c) (hs : lam + 2*n + 2*c + 40 ≤ s)
    (hB : 2*s ≤ B) (hbad : 2^s * bad ≤ (2^n * (n+1) * (D+10)^2) * total)
    (hbd : 2^B * bd ≤ 2^13 * (N+s)^2 * (n+2) * total) :
    2^(lam+1) * (bad + bd) ≤ total := by
  have u := cancelCharge (by positivity) hbad (referenceCharge hD hc hs)
  have v := cancelCharge (by positivity) hbd (boundaryCharge hn hc hs hB)
  rw [pow_succ, mul_assoc, mul_comm (2 : ℕ) bad, ← mul_assoc] at u
  rw [pow_succ, mul_assoc, mul_comm (2 : ℕ) bd, ← mul_assoc] at v
  rw [mul_add]
  omega

theorem adaptiveBudget {n N D lam c s B total bad bd : ℕ}
    (hn : 2 ≤ n) (hD : D ≤ N) (hc : N+2 ≤ 2^c) (hs : lam + 2*n + 2*c + 40 ≤ s)
    (hB : 2*s ≤ B) (hbad : 2^s * bad ≤ (2^n * (n+1) * (D+10)^2) * total)
    (hbd : 2^B * bd ≤ 2^13 * (N+s)^2 * (n+2) * total) :
    2^lam * (bad + bd) ≤ total := by
  have u := adaptiveBudgetHalf hn hD hc hs hB hbad hbd
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ lam))).trans u

/-- The replay argument can charge a box failure separately on every
disclosure branch and still retain the original error budget. -/
theorem parameterSlack {n b s : ℕ} (hn : 2 ≤ n) (hb : s ≤ b) :
    2*s + 2*n ≤ b+s+n*Nat.clog 2 (n+1) := by
  have hlog : 2 ≤ Nat.clog 2 (n+1) := by
    have h := Nat.clog_mono_right 2 (by omega : 3 ≤ n+1)
    exact (by decide : 2 ≤ Nat.clog 2 3).trans h
  have h := Nat.mul_le_mul_left n hlog
  omega

theorem parameterSlackPrime {n p s : ℕ} (hn : 2 ≤ n) (hp : 2^s < p) :
    2*s + 2*n ≤ Nat.clog 2 p+s+n*Nat.clog 2 (n+1) := by
  apply parameterSlack hn
  by_contra! h
  have he := Nat.le_pow_clog (by decide : 1 < 2) p
  exact hp.not_ge (he.trans (Nat.pow_le_pow_right (by decide) h.le))

theorem adaptiveBudgetActual {n N D lam b total bad bd : ℕ}
    (hn : 2 ≤ n) (hD : D ≤ N)
    (hb : lam + 2*n + 2*Nat.clog 2 (N+2) + 40 ≤ b)
    (hbad : 2^(lam + 2*n + 2*Nat.clog 2 (N+2) + 40) * bad ≤
      (2^n * (n+1) * (D+10)^2) * total)
    (hbd : 2^(b+(lam + 2*n + 2*Nat.clog 2 (N+2) + 40)+n*Nat.clog 2 (n+1)) * bd ≤
      2^13 * (N+(lam + 2*n + 2*Nat.clog 2 (N+2) + 40))^2 * (n+2) * total) :
    2^lam * (bad + bd) ≤ total :=
  adaptiveBudget hn hD (Nat.le_pow_clog (by decide : 1 < 2) (N+2))
    (by exact le_rfl) (by omega) hbad hbd

section Box

/-- Index zero represents the integer -M and the largest index represents M-1. -/
def nearEdge (M r a : ℕ) : Prop := a < r ∨ 2*M ≤ a+r

theorem oneBox {Ω Rest : Type} [Fintype Ω] [Fintype Rest] {M r : ℕ}
    (split : Ω ≃ Fin (2*M) × Rest) (bd : Finset Ω)
    (bad : ∀ x ∈ bd, nearEdge M r (split x).1.val) :
    M * bd.card ≤ r * Fintype.card Ω := by
  classical
  let code : Ω → Bool × ℕ × Rest := fun x =>
    if (split x).1.val < r then (true, (split x).1.val, (split x).2)
    else (false, 2*M-1-(split x).1.val, (split x).2)
  have count : bd.card ≤ ((univ : Finset Bool) ×ˢ (range r ×ˢ (univ : Finset Rest))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      have e := bad x hx
      have l := (split x).1.isLt
      unfold nearEdge at e
      unfold code
      split <;> simp only [mem_coe, mem_product, mem_univ, mem_range, and_true, true_and] <;> omega
    · intro x _ y _ eq
      apply split.injective
      apply Prod.ext
      · apply Fin.ext
        have hx := (split x).1.isLt
        have hy := (split y).1.isLt
        unfold code at eq
        split at eq <;> split at eq <;> simp only [Prod.mk.injEq, Bool.false_eq_true,
          Bool.true_eq_false, false_and, true_and] at eq <;> omega
      · unfold code at eq
        split at eq <;> split at eq <;> simpa using congrArg (fun z => z.2.2) eq
  simp only [card_product, card_univ, Fintype.card_bool, card_range] at count
  rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fin]
  exact (Nat.mul_le_mul_left M count).trans_eq (by ring)

theorem boxUnion {Ω ι : Type} [Fintype Ω] [Fintype ι]
    {Rest : ι → Type} [∀ i, Fintype (Rest i)]
    {n N s B : ℕ} (M : ι → ℕ)
    (pos : ∀ i, 0 < M i) (div : ∀ i, 2^B ∣ M i)
    (split : ∀ i, Ω ≃ Fin (2*M i) × Rest i)
    (number : Fintype.card ι ≤ 2^12 * (N+s)^2)
    (bd : Finset Ω)
    (bad : ∀ x ∈ bd, ∃ i, nearEdge (M i) ((n+1)*(M i/2^B)) ((split i x).1.val)) :
    2^B * bd.card ≤ 2^13 * (N+s)^2 * (n+2) * Fintype.card Ω := by
  classical
  let edge (i : ι) : Finset Ω :=
    univ.filter (fun x => nearEdge (M i) ((n+1)*(M i/2^B)) ((split i x).1.val))
  have e (i : ι) : 2^B * (edge i).card ≤ (n+1) * Fintype.card Ω := by
    have u := oneBox (r := (n+1)*(M i/2^B)) (split i) (edge i)
      (fun _ h => (mem_filter.mp h).2)
    apply Nat.le_of_mul_le_mul_left _ (pos i)
    calc
      M i * (2^B * (edge i).card) = 2^B * (M i * (edge i).card) := by ring
      _ ≤ 2^B * ((n+1)*(M i/2^B)*Fintype.card Ω) := Nat.mul_le_mul_left _ u
      _ = (2^B * (M i/2^B)) * ((n+1) * Fintype.card Ω) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' (div i)]
  have incl : bd ⊆ univ.biUnion edge := by
    intro x hx
    obtain ⟨i,hi⟩ := bad x hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  calc
    _ ≤ 2^B * ∑ i, (edge i).card :=
      Nat.mul_le_mul_left _ ((card_le_card incl).trans card_biUnion_le)
    _ ≤ ∑ _i : ι, (n+1) * Fintype.card Ω := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i _ => e i
    _ = Fintype.card ι * (n+1) * Fintype.card Ω := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (number.trans (Nat.mul_le_mul_right _ (by decide : 2^12 ≤ 2^13))) (by omega))
/-- A single update may depend on the entire current tape. -/
theorem boxStep {M r a : ℕ} {shift : ℤ} (good : ¬nearEdge M r a)
    (small : |shift| ≤ r) :
    -(M:ℤ) ≤ (a:ℤ)-M+shift ∧ (a:ℤ)-M+shift < M := by
  unfold nearEdge at good
  have both := abs_le.mp small
  omega

theorem totalMovement {z : ℕ → ℤ} {u j : ℕ}
    (small : ∀ i < j, |z (i+1)-z i| ≤ u) :
    |z j-z 0| ≤ ((j*u : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (fun i h => small i (by omega))
    calc
      |z (j+1)-z 0| = |z j-z 0 + (z (j+1)-z j)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add prev (small j (by omega))
      _ = _ := by rw [Nat.succ_mul, Nat.cast_add]

/-- An initial point outside the excluded ends stays in its sampling box
at each prefix of a sequence of at most n+1 changes. -/
theorem boxPath {n M L j : ℕ} (a : Fin (2*M)) (z : ℕ → ℤ)
    (start : z 0 = (a.val:ℤ)-M) (good : ¬nearEdge M ((n+1)*(M/L)) a.val)
    (hj : j ≤ n+1) (small : ∀ i < j, |z (i+1)-z i| ≤ ((M/L : ℕ) : ℤ)) :
    -(M:ℤ) ≤ z j ∧ z j < M := by
  have h := (totalMovement small).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right (M/L) hj))
  have g := boxStep good h
  omega

theorem boxRadius {R L a : ℕ} (hR : 0 < R) (hL : 0 < L) (ha : 0 < a) :
    0 < R * L^a ∧ L ∣ R * L^a :=
  ⟨Nat.mul_pos hR (pow_pos hL _), dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _⟩

end Box

section Generation

/-- Number of independent dealer draws for a vector of length u produced
in batches of h outputs from n dealers. -/
def dealerDraws (n h u : ℕ) := n * (u ⌈/⌉ h)

def privatePads (s u : ℕ) := 4*s*(u ⌈/⌉ s)

theorem dealerDraws_le {n h : ℕ} (hh : 0 < h) (hn : n ≤ 2*h) (u : ℕ) :
    dealerDraws n h u ≤ 2*u+n := by
  have hq : u ⌈/⌉ h ≤ u/h+1 := by
    apply (ceilDiv_le_iff_le_mul hh).mpr
    rw [mul_add, mul_one]
    have hm := Nat.mod_lt u hh
    have hs := Nat.div_add_mod u h
    omega
  calc
    _ ≤ n*(u/h+1) := Nat.mul_le_mul_left _ hq
    _ = n*(u/h)+n := by ring
    _ ≤ (2*h)*(u/h)+n := Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
    _ ≤ _ := by rw [mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_div_le u h)) _

theorem privatePads_le (s u : ℕ) : privatePads s u ≤ 4*u+4*s := by
  unfold privatePads
  rw [Nat.ceilDiv_eq_add_pred_div, mul_assoc, ← mul_add]
  exact Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))

/-- Besides input representatives, each gate uses two pairs of low and
high draws and two auxiliary factors. The four private range checks
cover the inputs, the first mask, both factors and the second mask. -/
def integerDraws (n t I g s : ℕ) :=
  I + 6*dealerDraws n (n-t) g +
  dealerDraws n (n-t) (privatePads s I) +
  dealerDraws n (n-t) (privatePads s g) +
  dealerDraws n (n-t) (privatePads s (2*g)) +
  dealerDraws n (n-t) (privatePads s g)

theorem integerDraws_linear {n t I g N s : ℕ} (ht : 2*t < n) (hs : n ≤ s)
    (hN : I+g ≤ N) : integerDraws n t I g s ≤ 44*(N+s) := by
  have line := dealerDraws_le (n := n) (h := n-t) (by omega) (by omega)
  have pad (u : ℕ) : dealerDraws n (n-t) (privatePads s u) ≤ 8*u+8*s+n := by
    have hp := privatePads_le s u
    have hl := line (privatePads s u)
    omega
  have h₁ := pad I
  have h₂ := pad g
  have h₃ := pad (2*g)
  have h₄ := line g
  unfold integerDraws
  omega

theorem integerDraws_le {n t I g N s : ℕ} (ht : 2*t < n) (hs : n ≤ s)
    (hN : I+g ≤ N) : integerDraws n t I g s ≤ 2^12*(N+s)^2 := by
  apply (integerDraws_linear ht hs hN).trans
  have hu : 1 ≤ N+s := by omega
  have hv : 44 ≤ 2^12*(N+s) := by norm_num; omega
  rw [sq, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hv

end Generation
end CRTActive
