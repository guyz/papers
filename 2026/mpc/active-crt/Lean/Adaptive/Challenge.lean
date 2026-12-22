module

public import Adaptive.Checks
public import Adaptive.Coins
public import Adaptive.HybridChallenge

/-!
# Challenges on a fixed-set execution

The broadcast variant exposes the fresh polynomials of one honest dealer as a
factor of the complete tape space. All data blocks and circuit gates
are fixed by the other tapes. Contributions to the honest sums may
also depend on this dealer's evaluations at the exposed points.
The service variant uses direct uniform strings and accepted receipts
from frozen bounds and zero calls on each gate.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Challenge
open Checks Finset

/-- R carries every coin except the fresh polynomial coefficients.
The splitting equivalence can differ from one call to another. -/
structure Source (Ω : Type) (k : ℕ) where
  K : Type
  R : Type
  [field : Field K]
  [finiteK : Fintype K]
  [finiteR : Fintype R]
  t : ℕ
  d : ℕ
  r : ℕ
  l : ℕ
  tape : Ω ≃ Coin.Tape R K r (d+t)
  leaked : Coin.Vec K t
  injective : Function.Injective leaked
  nonzero : ∀ i, leaked i ≠ 0
  honest : Coin.Vec K (d+t)
  distinct : Function.Injective honest
  other : Coin.Tape R K r t → Coin.Batch K r (d+t)
  encode : K ≃ Coin.Bits l
  enough : k ≤ r*(d*l)

attribute [local instance] Source.field Source.finiteK Source.finiteR HybridChallenge.Coins.finite

variable {Ω : Type} {k s D : ℕ}

namespace Source
variable (u : Source Ω k)

abbrev Info := Coin.Tape u.R u.K u.r u.t × Coin.Bits (u.r*(u.d*u.l)-k)

def split : Ω ≃ u.Info × Coin.Bits k :=
  u.tape.trans (Coin.challengeSplit u.leaked u.injective u.nonzero u.honest u.distinct
    u.other u.encode u.enough)

/-- The honest entries of an accepted polynomial word are the actual
aggregate broadcasts. No restriction is placed on the other entries. -/
def Delivered (w : Ω) (bits : Coin.Bits k) : Prop :=
  ∃ word : Coin.Batch u.K u.r (u.d+u.t),
    (∀ j, Coin.evalAt u.honest (word j) = Coin.aggregate u.leaked u.honest u.other (u.tape w) j) ∧
    bits = fun i => Coin.pack u.r u.d u.encode (fun j => Coin.low u.d (word j))
      (i.castLE u.enough)

theorem fixed (w : Ω) : (u.split w).1.1.1 = (u.tape w).1 := by
  exact congrArg Prod.fst (Coin.splitView u.leaked u.injective u.nonzero u.honest u.distinct
    u.other u.encode u.enough (u.tape w))

theorem delivered {w : Ω} {bits : Coin.Bits k} (h : u.Delivered w bits) :
    bits = (u.split w).2 := by
  obtain ⟨word,matched,rfl⟩ := h
  exact Coin.acceptedBits u.leaked u.injective u.nonzero u.honest u.distinct
    u.other u.encode u.enough (u.tape w) word matched

end Source

structure RangeData (s : ℕ) where
  q : ℕ → ℕ
  n : ℕ
  H : Finset ℕ
  valid : Valid q (range n)
  positive : 0 < n
  rows : n ≤ s
  holders : H ⊆ range n
  majority : n ≤ 2 * H.card
  U : ℤ
  B : ℤ
  nonneg : 0 ≤ U
  threshold : 2^s * (2*U) ≤ B

structure GateData (s : ℕ) where
  q : ℕ → ℕ
  H : Finset ℕ
  n : ℕ
  h : ℕ
  p : ℕ
  prime : p.Prime
  R : ℤ
  L : ℤ
  params : Parameters q H n h p s R L

inductive Call (Ω : Type) (s : ℕ) where
  | skip
  | range (u : Source Ω (s+4*s-1)) (c : RangeData s) (blocks : u.R → List (Block × Block))
  | sacrifice (u : Source Ω s) (c : GateData s) (gates : u.R → List Gate)

  | service (u : HybridChallenge.Coins Ω s) (c : GateData s) (gates : u.Rest → List Gate)

namespace Call

def raw : Call Ω s → RawCall Ω s
  | .skip => .skip
  | .range u c blocks => .range
      ⟨u.Info, inferInstance, u.split, fun i => blocks i.1.1, c.q, c.n, c.H, c.valid,
        c.positive, c.rows, c.holders, c.majority, c.U, c.B, c.nonneg, c.threshold⟩
  | .sacrifice u c gates => .sacrifice
      ⟨u.Info, inferInstance, u.split, fun i => gates i.1.1, c.q, c.H, c.n, c.h, c.p, c.prime,
        c.R, c.L, c.params⟩

  | .service u c gates => .sacrifice
      ⟨u.Extra, inferInstance, u.split, fun i => gates i.1, c.q, c.H, c.n, c.h, c.p, c.prime,
        c.R, c.L, c.params⟩

/-- A passed call supplies an accepted challenge and the raw integer
openings under its delivered bits. The choice to pass may depend on the bits. -/
def received : Call Ω s → Ω → Prop
  | .skip, _ => False
  | .range u c blocks, w => ∃ bits, u.Delivered w bits ∧
      ∀ b ∈ blocks (u.tape w).1, WindowAccept c.q c.n s c.H b.1 b.2 c.U (bitSet bits)
  | .sacrifice u c gates, w => ∃ bits, u.Delivered w bits ∧
      ∀ g ∈ gates (u.tape w).1, Verified c.q c.H c.n c.h c.p c.R c.L g (Nat.ofBits bits)

  | .service u c gates, w =>
      ∀ g ∈ gates (u.tape w).1,
        Nonempty (HybridChallenge.Receipt c.params g (Nat.ofBits (u.prefixBits w)))

theorem accepts {a : Call Ω s} {w : Ω} (h : a.received w) : a.raw.accepts w := by
  cases a with
  | skip => exact h
  | range u c blocks =>
    obtain ⟨bits,delivered,openings⟩ := h
    rw [u.delivered delivered, ← u.fixed] at openings
    exact openings
  | sacrifice u c gates =>
    obtain ⟨bits,delivered,openings⟩ := h
    rw [u.delivered delivered, ← u.fixed] at openings
    have : Fact c.p.Prime := ⟨c.prime⟩
    exact fun g hg => verifiedResidual c.params (Nat.ofBits_lt_two_pow _) (openings g hg)
  | service u c gates =>
    change ∀ g ∈ gates (u.tape w).1,
      Nonempty (HybridChallenge.Receipt c.params g (Nat.ofBits (u.prefixBits w))) at h
    rw [u.prefix_eq, ← u.rest_eq] at h
    intro g hg
    obtain ⟨r⟩ := h g hg
    exact HybridChallenge.identity (Nat.ofBits_lt_two_pow _) r

variable (calls : Fin (D+10) → Call Ω s) {passed : Fin (D+10) → Ω → Prop}

/-- Raw vote semantics are needed only up to the first erroneous pass. -/
def Run (passed : Fin (D+10) → Ω → Prop) : Prop :=
  ∀ w i, passed i w → (∀ j < i, passed j w → (calls j).raw.correct w) →
    (calls i).received w

theorem follows (h : Run calls passed) :
    RawCall.Follows (fun i => (calls i).raw) passed :=
  fun w i hi prev => accepts (h w i hi prev)

variable [Fintype Ω]

theorem cover (h : Run calls passed) :
    RawCall.falseAcceptance (fun i => (calls i).raw) passed ⊆
      exceptional (fun i => (calls i).raw.toTrial) :=
  (RawCall.traceCover _ (follows calls h)).trans (RawCall.cover _)

theorem traceBound (h : Run calls passed) :
    2^s * (RawCall.falseAcceptance (fun i => (calls i).raw) passed).card ≤
      (D+10) * Fintype.card Ω :=
  RawCall.traceBound _ (follows calls h)

end Call
end CRTActive.Challenge
