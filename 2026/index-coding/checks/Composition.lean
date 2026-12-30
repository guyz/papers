module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Li's odd-cycle shift, followed by its iteration on a tree of restrictions. -/
namespace CyclicComposition
open Finset
abbrev Bit := ZMod 2

def full (n : ℕ) (A : ℕ → Bit) (i : ℕ) := ∏ j ∈ range n, A (i+j)
def oddPart (k : ℕ) (A : ℕ → Bit) (i : ℕ) := ∏ j ∈ range k, A (i+1+2*j)
def form (k : ℕ) (A W : ℕ → Bit) := ∑ i ∈ range (2*k+1), A i * W i * W (i+1)

theorem bit_add : ∀ z : Bit, z + z = 0 := by decide
theorem bit_sq : ∀ z : Bit, z * z = z := by decide

theorem cover (k : ℕ) (A : ℕ → Bit) (i : ℕ) :
    A i * oddPart k A i * oddPart k A (i+1) = full (2*k+1) A i := by
  induction k with
  | zero => simp [oddPart, full]
  | succ k ih =>
    unfold oddPart full at *
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, prod_range_succ, prod_range_succ,
        prod_range_succ, prod_range_succ, ← ih]
    rw [show i+(2*k+1) = i+1+2*k by omega,
        show i+(2*k+1+1) = i+1+1+2*k by omega]
    ring

theorem rotate (k : ℕ) (A : ℕ → Bit) (period : ∀ i, A (i+(2*k+1)) = A i) (i : ℕ) :
    full (2*k+1) A i = full (2*k+1) A 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    unfold full
    conv_lhs => rw [prod_range_succ, show i+1+2*k = i+(2*k+1) by omega, period]
    conv_rhs => rw [prod_range_succ']
    rw [Nat.add_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show i+1+j=i+(j+1) by omega]

theorem adjacent (k : ℕ) (A : ℕ → Bit) (period : ∀ i, A (i+(2*k+1)) = A i) (i : ℕ) :
    A i * oddPart k A i = A (i+1) * oddPart k A (i+1+1) := by
  have eq : oddPart k A i * A i = oddPart k A (i+1+1) * A (i+1) := by
    calc
      _ = oddPart (k+1) A i := by
        unfold oddPart
        rw [prod_range_succ, show i+1+2*k=i+(2*k+1) by omega, period]
      _ = _ := by
        unfold oddPart
        rw [prod_range_succ']
        simp only [Nat.mul_zero, Nat.add_zero,
          show ∀ j : ℕ, i+1+2*(j+1)=i+1+1+1+2*j by intro; omega]

  rw [mul_comm, eq, mul_comm]

theorem odd_shift (k : ℕ) (A W : ℕ → Bit) (e : Bit)
    (ha : ∀ i, A (i+(2*k+1)) = A i) (hw : W (2*k+1) = W 0) :
    form k A (fun i => W i + e * oddPart k A i) =
      form k A W + e * full (2*k+1) A 0 := by
  let L := fun i => e * A i * W i * oddPart k A (i+1)
  have Lend : L (2*k+1) = L 0 := by
    have per : A (2*k+1) = A 0 := by simpa using ha 0
    dsimp only [L]
    rw [per, hw]
    unfold oddPart
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show 2*k+1+1+1+2*j=0+1+1+2*j+(2*k+1) by omega, ha]
  have tel : (∑ i ∈ range (2*k+1), L (i+1)) = ∑ i ∈ range (2*k+1), L i := by
    have h := sum_range_succ L (2*k+1)
    rw [sum_range_succ', Lend] at h
    exact add_right_cancel h
  have step (i : ℕ) :
      A i * (W i + e * oddPart k A i) * (W (i+1) + e * oddPart k A (i+1)) =
      A i * W i * W (i+1) + L i + L (i+1) + e * full (2*k+1) A 0 := by
    have cross : L (i+1) = e * W (i+1) * (A i * oddPart k A i) := by
      rw [adjacent k A ha i]
      dsimp only [L]
      ring
    rw [cross, ← rotate k A ha i, ← cover k A i]
    dsimp only [L]
    conv_rhs => arg 2; rw [← bit_sq e]
    ring
  unfold form
  simp only [step, sum_add_distrib, tel, sum_const, card_range]
  have oc (x : Bit) : (2*k+1) • x = x := by
    rw [add_smul, Nat.mul_comm, mul_smul, two_smul, bit_add, smul_zero, one_smul, zero_add]
  rw [oc]
  rw [add_assoc (∑ i ∈ range (2*k+1), A i * W i * W (i+1)), bit_add, add_zero]

def size (r : ℕ) : ℕ → ℕ
  | 0 => r
  | a+1 => 2 * size r a + 1

def cyclic (n : ℕ) (A : ℕ → Bit) (i : ℕ) := A (i%n)
def restrictOdd (n : ℕ) (A : ℕ → Bit) (i j : ℕ) := cyclic n A (i+1+2*j)

def value (r : ℕ) : ℕ → (ℕ → Bit) → (List ℕ → Bit) → Bit → Bit
  | 0, A, z, e => z [] + e * full r A 0
  | a+1, A, z, e =>
    form (size r a) (cyclic (size r (a+1)) A)
      (fun i => value r a (restrictOdd (size r (a+1)) A i)
        (fun path => z ((i % size r (a+1)) :: path)) e)

theorem iterated_shift (r a : ℕ) (A : ℕ → Bit) (z : List ℕ → Bit) (e : Bit) :
    value r a A z e = value r a A z 0 + e * full (size r a) A 0 := by
  induction a generalizing A z with
  | zero => simp [value, size]
  | succ a ih =>
    let k := size r a
    let n := 2*k+1
    let c := cyclic n A
    let W := fun i => value r a (restrictOdd n A i) (fun p => z ((i%n)::p)) 0
    have ha (i) : c (i+n) = c i := by simp [c,cyclic]
    have hres : restrictOdd n A n = restrictOdd n A 0 := by
      funext j
      change c (n+1+2*j) = c (0+1+2*j)
      rw [show n+1+2*j=0+1+2*j+n by omega,ha]
    have hw : W n = W 0 := by simp [W,hres]
    have hfull : full n c 0 = full n A 0 := by
      unfold full
      apply prod_congr rfl
      intro i hi
      simp [c,cyclic,Nat.mod_eq_of_lt (mem_range.mp hi)]
    have hfun : (fun i => value r a (restrictOdd n A i) (fun p => z ((i%n)::p)) e) =
        fun i => W i + e * oddPart k c i := by
      funext i
      rw [ih]
      simp [W,full,oddPart,k,c,restrictOdd]
    change form k c (fun i => value r a (restrictOdd n A i) (fun p => z ((i%n)::p)) e) =
      form k c W + e * full n A 0
    rw [hfun,odd_shift k c W e ha hw]
    exact congrArg (fun x => form k c W + e * x) hfull
end CyclicComposition
#print axioms CyclicComposition.iterated_shift
