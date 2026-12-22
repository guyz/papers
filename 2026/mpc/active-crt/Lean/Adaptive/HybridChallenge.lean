module
public import Adaptive.HybridCost
public import Adaptive.Coins

/-!
# Direct hybrid verification

Each call to the coin service contributes a uniform block. The suffix
of the last block remains in the tape for inversion. A verification
record must supply actual service verdicts and identify the operands
with the gate list fixed before the challenge.
-/
@[expose] public section
noncomputable section
namespace CRTActive.HybridChallenge
open Checks HybridCost HybridCalls Gates Finset

structure Coins (Ω : Type) (s : ℕ) where
  Rest : Type
  [finite : Fintype Rest]
  lam : ℕ
  positive : 0 < lam
  tape : Ω ≃ Rest × (Fin (s ⌈/⌉ lam) → Coin.Bits lam)

attribute [local instance] Coins.finite

variable {Ω : Type} {s : ℕ}
namespace Coins
variable (u : Coins Ω s)

theorem enough : s ≤ (s ⌈/⌉ u.lam) * u.lam := by
  simpa using Coin.enoughBlocks s (by decide : 0 < 1) u.positive

abbrev Extra := u.Rest × Coin.Bits ((s ⌈/⌉ u.lam) * u.lam - s)

def split : Ω ≃ u.Extra × Coin.Bits s :=
  u.tape.trans ((Equiv.prodCongr (Equiv.refl u.Rest)
    ((Coin.flatten _ _ Bool).trans (Coin.cut u.enough))).trans
    (Equiv.prodAssoc _ _ _).symm)

def prefixBits (w : Ω) : Coin.Bits s :=
  fun i => Coin.flatten _ _ Bool (u.tape w).2 (i.castLE u.enough)

theorem prefix_eq (w : Ω) : u.prefixBits w = (u.split w).2 := by
  funext i
  exact (Coin.cut_prefix u.enough (Coin.flatten _ _ Bool (u.tape w).2) i).symm

theorem rest_eq (w : Ω) : (u.split w).1.1 = (u.tape w).1 := rfl

end Coins

/-- All service checks for one gate. The roster of the last zero call
can be smaller than the one used to authenticate the differences. -/
structure Receipt {q : ℕ → ℕ} {H : Finset ℕ} {n h p : ℕ} {R L : ℤ}
    (_ : Checks.Parameters q H n h p s R L) (g : Gate) (a : ℕ) where
  large : 4 ≤ L
  fieldFits : (p : ℤ) ≤ L
  prep : Frozen n
  prior : H ⊆ prep.honest
  rows : ShortRows
  k : ℕ
  idx : k < n
  submitted : ShortAccepted prep q R L rows
  v : ℤ
  vAux : ℤ
  t : Tape
  read : t = readRow q H n k rows v vAux
  ordinary : ℤ
  auxiliary : ℤ
  d : ℤ
  e : ℤ
  smallX : |g.x| ≤ R*L^18
  smallY : |g.y| ≤ R*L^18
  out : g.z = output ordinary t
  first : g.a = t.a
  second : g.b = t.b
  aux : g.c = auxOutput auxiliary t
  dr : CheckedReply n q H p d
  er : CheckedReply n q H p e
  zr : CheckedReply n q H p ordinary
  cr : CheckedReply n q H p auxiliary
  pre : Frozen n
  final : Frozen n
  preGap : R*L^128 < (modulus q pre.honest : ℤ)
  finalGap : R*L^128 < (modulus q final.honest : ℤ)
  left : ZeroPassed pre q p h (sx a ⟨g.x,g.y⟩ t - d)
  right : ZeroPassed pre q p h (sy ⟨g.x,g.y⟩ t - e)
  last : ZeroPassed final q p h (verification a d e ordinary auxiliary t)

theorem identity {q : ℕ → ℕ} {H : Finset ℕ} {n h p a : ℕ} {R L : ℤ}
    {par : Checks.Parameters q H n h p s R L} {g : Gate}
    (ha : a < 2^s) (r : Receipt par g a) : IdentityAt p g a := by
  have small : |(a:ℤ)| ≤ L := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast ha.le) par.bits
  have growth : Parameters.Growth R L ⟨g.x,g.y⟩ r.t a r.d r.e r.ordinary r.auxiliary := by
    rw [r.read]
    exact (serviceGrowth (x := ⟨g.x,g.y⟩) par.valid r.prior par.r r.large par.growth
      par.gap r.idx r.submitted r.v r.vAux r.smallX r.smallY r.fieldFits small
      r.dr r.er r.zr r.cr).1
  have auth := serviceAuth (par.valid.mono r.pre.subset) par.r r.large r.preGap
    growth r.left r.right
  have zero := serviceResidual (par.valid.mono r.final.subset) par.r r.large r.finalGap
    growth auth r.last
  rw [IdentityAt, residual, r.first, r.second, r.out, r.aux]
  simpa only [Int.cast_natCast] using zero

end CRTActive.HybridChallenge
