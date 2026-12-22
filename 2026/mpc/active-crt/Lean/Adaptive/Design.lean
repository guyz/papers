module
public import Adaptive.Starts

/-! Instantiating the interactive machines at the CRT parameters. -/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire
open Protocol Finset Parameters

/-- The input to the construction is public. The row assignment is
part of the wiring. There are no assumptions on any execution record. -/
structure Design (γ : Type) [Fintype γ] (lam : ℕ) where
  n : ℕ
  t : ℕ
  inputs : ℕ
  p : ℕ
  N : ℕ
  s : ℕ
  ε : ℝ
  c : ℕ
  β : ℕ → ℕ
  owner : ℕ → Fin n
  king : Fin n
  code : Signals.Code (Concrete.Key γ n t)
  parties : 2 ≤ n
  positive : 0 < ε
  threshold : (t:ℝ) < (1/2-ε)*n
  prime : p.Prime
  bits : s = lam + 2*n + 2*Nat.clog 2 (N+2) + 40
  large : 2^s < p
  primes : ∀ i ∈ range n, (β i).Prime
  distinct : Set.InjOn β (range n)
  different : ∀ i ∈ range n, p ≠ β i
  cap : ∀ i ∈ range n, β i ≤ 2^c
  unique : (code.map Signals.Instruction.key).Nodup
  literals : ∀ o ∈ code, Concrete.literal p o.left ∧ Concrete.literal p o.right
  size : inputs + code.length ≤ N
  groups : Fintype.card γ ≤ code.length ⌈/⌉ (n-t)

namespace Design
variable {γ : Type} {lam : ℕ} [Fintype γ] (a : Design γ lam)

def B := budgetBits a.n a.p a.s
def w := width a.ε a.n a.B a.c

theorem seed : a.n ≤ a.s := by have := a.bits; omega
theorem enough : a.n < a.p :=
  (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) a.seed)).trans a.large

theorem majority : 2*a.t < a.n := by
  have ht := a.threshold
  have e := mul_nonneg a.positive.le (Nat.cast_nonneg (α := ℝ) a.n)
  have h : 2 * (a.t : ℝ) < a.n := by linarith
  exact_mod_cast h

theorem odd : a.p % 2 = 1 :=
  Nat.odd_iff.mp (a.prime.odd_of_ne_two (by have := a.enough; have := a.parties; omega))

def sizes : Sizes Empty where
  n := a.n
  inputs := a.inputs
  B := a.B
  R := 2^(a.t*a.w)
  level i := nomatch i
  hr := Nat.one_le_pow _ _ (by decide)
  hl := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ a.B by have := a.bits; unfold B budgetBits; omega)

def pub : Concrete.Public a.sizes a.s a.t :=
  Concrete.Public.powers (w := a.w) (d := a.sizes) a.parties a.prime a.odd
    ((Nat.sub_le a.n 1).trans_lt a.enough) rfl a.seed a.primes a.distinct a.different a.cap le_rfl

theorem holders (h : Finset ℕ) (sub : h ⊆ range a.n) (count : a.n-a.t ≤ h.card) :
    Checks.Parameters a.pub.q h a.n (a.n-a.t) a.p a.s a.sizes.R (Concrete.level a.sizes) := by
  have hn := a.parties
  have gap := checkParameters (n := a.n) (t := a.t) (by omega) a.seed a.large
    a.positive a.threshold a.primes a.distinct a.cap
    (sdiff_subset : range a.n \ h ⊆ range a.n)
    (by rw [card_sdiff_of_subset sub,card_range]; omega)
  dsimp only at gap
  rw [Finset.sdiff_sdiff_eq_self sub] at gap
  change Checks.Parameters (primePower a.β a.w) h a.n (a.n-a.t) a.p a.s
    ((2^(a.t*a.w) : ℕ) : ℤ) ((2^a.B : ℕ) : ℤ)
  push_cast
  exact gap

theorem lit {v : Circuit.Arg} (small : Concrete.literal a.p v) :
    Concrete.literal (Concrete.level a.sizes) v := by
  cases v with
  | literal z =>
    exact (show |z| ≤ a.p from small).trans
      (show (a.p : ℤ) ≤ ((2^a.B : ℕ) : ℤ) by exact_mod_cast (bitsFit a.n a.p a.s).1)
  | _ => trivial

def protocol : Spec γ a.sizes a.t a.s where
  pub := a.pub
  prime := a.prime
  large := a.large
  majority := a.majority
  params := a.holders (range a.n) Subset.rfl (by rw [card_range]; omega)
  owner := a.owner
  code := a.code
  unique := a.unique
  literals o ho := ⟨a.lit (a.literals _ ho).1,a.lit (a.literals _ ho).2⟩

variable [DecidableEq γ]
def describe : Description lam where
  γ := γ
  d := a.sizes
  t := a.t
  s := a.s
  N := a.N
  spec := a.protocol
  budget := ⟨a.size,a.groups,a.bits⟩
  king := a.king
  gaps h sub count := (a.holders h sub count).gap

end Design
end CRTActive.Hybrid.Wire
