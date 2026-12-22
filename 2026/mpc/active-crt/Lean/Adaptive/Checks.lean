module

public import Adaptive.Ranges
public import Adaptive.Trial
public import Adaptive.Circuit

/-!
# Field checks for arithmetic gates

Receivers reconstruct weighted sums from all senders. An accepted sum
agrees with the evaluation polynomial on the honest holders. This binds
the field values of the two differences and the sacrifice residual.
-/

@[expose] public section
noncomputable section
open Finset Function Polynomial
namespace CRTActive.Checks

variable {q : ℕ → ℕ} {H : Finset ℕ} {n h s p : ℕ} {B U R L : ℤ}

def word (h : ℕ) (W : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ j ∈ range h, W j * (r : ℤ)^j

/-- The recipient may receive arbitrary dishonest entries. Every honest
sender computes its own coordinate of the weighted sum. -/
def ZeroAccept (q : ℕ → ℕ) (H : Finset ℕ) (n h p : ℕ) (U : ℤ) (W : ℕ → ℤ) : Prop :=
  ∀ r ∈ H, ∃ msg : ℕ → ℤ,
    (∀ i ∈ H, (msg i : ZMod (q i)) = (word h W r : ZMod (q i))) ∧
    |decode q (range n) msg| ≤ U ∧
    (decode q (range n) msg : ZMod p) = 0

/-- Computing locally from arbitrary representatives suffices. -/
theorem zeroOfCoordinates (X : Block) (W : ℕ → ℤ)
    (coords : ∀ j < h, ∀ i ∈ H, (X j i : ZMod (q i)) = (W j : ZMod (q i)))
    (ha : ∀ r ∈ H, ∃ msg : ℕ → ℤ,
      (∀ i ∈ H, (msg i : ZMod (q i)) = (word h (fun j => X j i) r : ZMod (q i))) ∧
      |decode q (range n) msg| ≤ U ∧
      (decode q (range n) msg : ZMod p) = 0) :
    ZeroAccept q H n h p U W := by
  intro r hr
  obtain ⟨msg,hm,small,zero⟩ := ha r hr
  refine ⟨msg,?_,small,zero⟩
  intro i hi
  rw [hm i hi, word, word, Int.cast_sum, Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [Int.cast_mul, Int.cast_mul, coords j (mem_range.mp hj) i hi]

theorem wordBound (W : ℕ → ℤ) (bound : ∀ j < h, |W j| ≤ B)
    {r : ℕ} (hr : r < n) :
    |word h W r| ≤ (h : ℤ) * (B * (n : ℤ)^h) := by
  have nr : (r : ℤ) ≤ n := by exact_mod_cast hr.le
  have hn : (1 : ℤ) ≤ n := by omega
  unfold word
  apply le_trans (abs_sum_le_sum_abs _ _)
  have each (j : ℕ) (hj : j ∈ range h) : |W j * (r : ℤ)^j| ≤ B * (n : ℤ)^h := by
    have small := bound j (mem_range.mp hj)
    rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul small ((pow_le_pow_left₀ (by positivity) nr j).trans
      (pow_le_pow_right₀ hn (mem_range.mp hj).le)) (by positivity)
      ((abs_nonneg _).trans small)
  simpa using sum_le_sum each

theorem polynomialZero [Fact p.Prime] (W : ℕ → ℤ) (hh : H ⊆ range n)
    (size : h ≤ H.card) (np : n ≤ p)
    (zero : ∀ r ∈ H, (word h W r : ZMod p) = 0) :
    ∀ j < h, (W j : ZMod p) = 0 := by
  let f : (ZMod p)[X] := ∑ j ∈ range h, C (W j : ZMod p) * X^j
  have inj : Set.InjOn (fun r : ℕ => (r : ZMod p)) H := by
    intro r hr t ht eq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      ((mem_range.mp (hh hr)).trans_le np) ((mem_range.mp (hh ht)).trans_le np)
  have low : f.degree < H.card := by
    rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro j hj
    rw [mem_degreeLT]
    have deg := natDegree_C_mul_le (W j : ZMod p) (X^j)
    rw [natDegree_X_pow] at deg
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast deg.trans_lt ((mem_range.mp hj).trans_le size)
  have z : f = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero H inj low
    intro r hr
    simpa [f, eval_finsetSum, word] using zero r hr
  intro j hj
  have coeff : f.coeff j = 0 := by simp [z]
  unfold f at coeff
  rw [finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr hj)] at coeff
  · simpa [coeff_C_mul, coeff_X_pow] using coeff
  · intro k _ ne
    simp [coeff_X_pow, Ne.symm ne]

theorem zeroCheck [Fact p.Prime] (valid : Valid q (range n)) (hh : H ⊆ range n)
    (size : h ≤ H.card) (np : n ≤ p)
    (gap : 2 * U < (modulus q H : ℤ)) (fit : (h : ℤ) * (B * (n : ℤ)^h) ≤ U)
    (W : ℕ → ℤ) (bound : ∀ j < h, |W j| ≤ B)
    (ha : ZeroAccept q H n h p U W) : ∀ j < h, (W j : ZMod p) = 0 := by
  apply polynomialZero W hh size np
  intro r hr
  obtain ⟨msg,honest,small,zero⟩ := ha r hr
  have agree := openedUnique valid hh msg gap small
    ((wordBound W bound (mem_range.mp (hh hr))).trans fit) honest
  rwa [agree] at zero


structure Scale (R L : ℤ) : Prop where
  r : 1 ≤ R
  l : 2 ≤ L

structure Parameters (q : ℕ → ℕ) (H : Finset ℕ) (n h p s : ℕ) (R L : ℤ) :
    Prop extends Scale R L where
  valid : Valid q (range n)
  holders : H ⊆ range n
  size : h ≤ H.card
  positive : 0 < n
  points : n ≤ p
  challenges : 2^s ≤ p
  bits : (2 : ℤ)^s ≤ L
  count : (n : ℤ) ≤ L
  growth : (n : ℤ)^n ≤ L
  gap : R * L^128 < (modulus q H : ℤ)

theorem Scale.r0 (v : Scale R L) : 0 ≤ R := le_trans zero_le_one v.r

theorem Scale.l0 (v : Scale R L) : 0 ≤ L := le_trans (by decide : (0 : ℤ) ≤ 2) v.l

theorem Scale.l1 (v : Scale R L) : 1 ≤ L := le_trans (by decide : (1 : ℤ) ≤ 2) v.l

theorem Scale.increase (v : Scale R L) {a b : ℕ} (le : a ≤ b) :
    R * L^a ≤ R * L^b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v.l1 le) v.r0

theorem Scale.double (v : Scale R L) (a : ℕ) : 2 * (R * L^a) ≤ R * L^(a+1) := by
  have pos := mul_nonneg v.r0 (pow_nonneg v.l0 a)
  refine (mul_le_mul_of_nonneg_right v.l pos).trans_eq ?_
  ring

def Small (R L : ℤ) (a : ℕ) (x : ℤ) : Prop := |x| ≤ R * L^a

namespace Small
variable {a b : ℕ} {x y : ℤ}

theorem ofUnscaled (v : Scale R L) (hx : |x| ≤ L^a) : Small R L a x :=
  hx.trans (le_mul_of_one_le_left (pow_nonneg v.l0 a) v.r)

theorem weaken (hx : Small R L a x) (v : Scale R L) (le : a ≤ b) : Small R L b x :=
  le_trans hx (v.increase le)

theorem add (hx : Small R L a x) (hy : Small R L a y) (v : Scale R L) :
    Small R L (a+1) (x+y) := by
  apply (abs_add_le _ _).trans
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul]
  exact v.double a

theorem sub (hx : Small R L a x) (hy : Small R L a y) (v : Scale R L) :
    Small R L (a+1) (x-y) := by
  apply (abs_sub _ _).trans
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul]
  exact v.double a

theorem scalar (hy : Small R L b y) (hx : |x| ≤ L^a) : Small R L (a+b) (x*y) := by
  unfold Small
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq ?_
  ring

end Small

theorem Parameters.gapAt (v : Parameters q H n h p s R L) {a : ℕ} (ha : a < 128) :
    2 * (R * L^a) < (modulus q H : ℤ) :=
  lt_of_le_of_lt ((v.double a).trans (v.increase ha)) v.gap

theorem Parameters.fit (v : Parameters q H n h p s R L) :
    (h : ℤ) * (R * L^35 * (n : ℤ)^h) ≤ R * L^40 := by
  have hle := v.size.trans ((card_le_card v.holders).trans_eq (card_range _))
  have hsmall : (h : ℤ) ≤ L := (Int.ofNat_le.mpr hle).trans v.count
  have power : (n : ℤ)^h ≤ L :=
    (pow_le_pow_right₀ (by exact_mod_cast v.positive : (1 : ℤ) ≤ n) hle).trans v.growth
  have pos := mul_nonneg v.r0 (pow_nonneg v.l0 35)
  calc
    _ ≤ L * (R * L^35 * L) :=
      mul_le_mul hsmall (mul_le_mul_of_nonneg_left power pos)
        (mul_nonneg pos (by positivity)) v.l0
    _ = R * L^37 := by ring
    _ ≤ _ := v.increase (by decide)

/-- The data for one gate and its auxiliary product are fixed before
the common public challenge is drawn. -/
structure Gate where
  x : ℤ
  y : ℤ
  z : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

structure Bounded (R L : ℤ) (g : Gate) : Prop where
  x : Small R L 18 g.x
  y : Small R L 18 g.y
  z : Small R L 16 g.z
  a : Small R L 24 g.a
  b : Small R L 24 g.b
  c : Small R L 25 g.c

theorem boundedReduction {u d : ℤ} {a : ℕ} (v : Scale R L) (ha : 4 ≤ a)
    (hu : Small R L a u) (hd : |d| ≤ L^4) : Small R L (a+1) (d-u) :=
  ((Small.ofUnscaled v hd).weaken v ha).sub hu v

theorem boundedGate {x y a b u uAux d₀ dAux : ℤ} (v : Scale R L)
    (hx : Small R L 18 x) (hy : Small R L 18 y)
    (hu : Small R L 15 u) (hd : |d₀| ≤ L^4)
    (ha : Small R L 24 a) (hb : Small R L 24 b)
    (huAux : Small R L 24 uAux) (hdAux : |dAux| ≤ L^4) :
    Bounded R L ⟨x,y,d₀-u,a,b,dAux-uAux⟩ :=
  ⟨hx,hy,boundedReduction v (by decide) hu hd,ha,hb,
    boundedReduction v (by decide) huAux hdAux⟩

theorem differencesBound {g : Gate} {u d e : ℤ}
    (v : Scale R L) (bg : Bounded R L g)
    (hu : |u| ≤ L) (hd : |d| ≤ L^4) (he : |e| ≤ L^4) :
    Small R L 31 (u*g.x-g.a-d) ∧ Small R L 31 (g.y-g.b-e) := by
  have mx := bg.x.scalar (show |u| ≤ L^1 by simpa using hu)
  have sx := (mx.weaken v (by decide : 1+18 ≤ 24)).sub bg.a v
  have sy := (bg.y.weaken v (by decide : 18 ≤ 24)).sub bg.b v
  exact ⟨(sx.sub ((Small.ofUnscaled v hd).weaken v (by decide)) v).weaken v (by decide),
    (sy.sub ((Small.ofUnscaled v he).weaken v (by decide)) v).weaken v (by decide)⟩

theorem residualBound {g : Gate} {u d e : ℤ}
    (v : Scale R L) (bg : Bounded R L g)
    (hu : |u| ≤ L) (hd : |d| ≤ L^4) (he : |e| ≤ L^4) :
    Small R L 31 (check d e g.a g.b g.c g.z u) := by
  have de := (Small.ofUnscaled v he).scalar hd
  have left := (de.weaken v (by decide : 4+4 ≤ 28)).add (bg.b.scalar hd) v
  have right := (bg.a.scalar he).add (bg.c.weaken v (by decide)) v
  have uz := bg.z.scalar (show |u| ≤ L^1 by simpa using hu)
  rw [check, add_assoc (d * e + d * g.b)]
  exact (left.add right v).sub (uz.weaken v (by decide)) v


/-- The king's two replies can depend arbitrarily on the challenge.
Their range tests have already succeeded on the sound prefix. -/
structure Reply (R L : ℤ) (g : Gate) (d e : ℤ) : Prop where
  fixed : Bounded R L g
  left : |d| ≤ L^4
  right : |e| ≤ L^4

/-- Classify each coordinate sent to a field-zero test. The two
preliminary differences may be in different blocks. -/
inductive Entry (R L u : ℤ) : ℤ → Prop where
  | padding : Entry R L u 0
  | left {g : Gate} {d e : ℤ} (b : Reply R L g d e) : Entry R L u (u*g.x-g.a-d)
  | right {g : Gate} {d e : ℤ} (b : Reply R L g d e) : Entry R L u (g.y-g.b-e)
  | residual {g : Gate} {d e : ℤ} (b : Reply R L g d e) :
    Entry R L u (check d e g.a g.b g.c g.z u)

theorem Entry.bound (v : Scale R L) {u x : ℤ} (hu : |u| ≤ L) (hx : Entry R L u x) :
    Small R L 35 x := by
  cases hx with
  | padding =>
    rw [Small, abs_zero]
    exact mul_nonneg v.r0 (pow_nonneg v.l0 _)
  | left b =>
    exact (differencesBound v b.fixed hu b.left b.right).1.weaken v (by decide)
  | right b =>
    exact (differencesBound v b.fixed hu b.left b.right).2.weaken v (by decide)
  | residual b =>
    exact (residualBound v b.fixed hu b.left b.right).weaken v (by decide)

/-- The indicated coordinate occurs in a full block that passed the
receiver tests. The other entries may originate from different gates. -/
def CheckedEntry (q : ℕ → ℕ) (H : Finset ℕ) (n h p : ℕ) (R L u x : ℤ) : Prop :=
  ∃ W : ℕ → ℤ, (∀ j < h, Entry R L u (W j)) ∧
    ZeroAccept q H n h p (R * L^40) W ∧ ∃ j < h, W j = x

theorem entryZero [Fact p.Prime] (v : Parameters q H n h p s R L)
    {u x : ℤ} (hu : |u| ≤ L) (ha : CheckedEntry q H n h p R L u x) :
    (x : ZMod p) = 0 := by
  obtain ⟨W,hw,hz,j,hj,rfl⟩ := ha
  exact zeroCheck v.valid v.holders v.size v.points (v.gapAt (by decide)) v.fit W
    (fun k hk => (hw k hk).bound v.toScale hu) hz j hj

def Verified (q : ℕ → ℕ) (H : Finset ℕ) (n h p : ℕ) (R L : ℤ)
    (g : Gate) (u : ℕ) : Prop :=
  ∃ d e : ℤ, Reply R L g d e ∧
    CheckedEntry q H n h p R L u (u*g.x-g.a-d) ∧
    CheckedEntry q H n h p R L u (g.y-g.b-e) ∧
    CheckedEntry q H n h p R L u (check d e g.a g.b g.c g.z u)

theorem verifiedResidual [Fact p.Prime] (v : Parameters q H n h p s R L)
    {g : Gate} {u : ℕ} (hu : u < 2^s) (ha : Verified q H n h p R L g u) :
    check ((u : ZMod p)*g.x-g.a) (g.y-g.b) g.a g.b g.c g.z (u : ZMod p) = 0 := by
  have small : |(u : ℤ)| ≤ L := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hu.le) v.bits
  obtain ⟨d,e,_,left,right,fin⟩ := ha
  have le := entryZero v small left
  have ri := entryZero v small right
  have res := entryZero v small fin
  rw [Int.cast_sub, sub_eq_zero] at le ri
  push_cast at le ri
  unfold check at res ⊢
  push_cast at res
  rwa [le,ri]

def Incorrect (p : ℕ) (g : Gate) : Prop :=
  (g.z : ZMod p) ≠ (g.x : ZMod p) * (g.y : ZMod p)

/-- Both channel openings and direct zero-service invocations imply
this same equation. The counting argument uses only this consequence. -/
def IdentityAt (p : ℕ) (g : Gate) (u : ℕ) : Prop :=
  check ((u : ZMod p)*g.x-g.a) (g.y-g.b) g.a g.b g.c g.z (u : ZMod p) = 0

theorem sacrificeCount [Fact p.Prime] (v : Parameters q H n h p s R L)
    {g : Gate} (bad : Incorrect p g) (hits : Finset ℕ)
    (seeds : ∀ u ∈ hits, u < 2^s)
    (accept : ∀ u ∈ hits, IdentityAt p g u) :
    2^s * hits.card ≤ (range (2^s)).card := by
  have one : hits.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have eq := uniqueChallenge _ _ _ _ _ _ _ _ bad
      (accept a ha) (accept b hb)
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      ((seeds a ha).trans_le v.challenges) ((seeds b hb).trans_le v.challenges)
  rw [card_range]
  simpa using Nat.mul_le_mul_left (2^s) one

/-- One common challenge suffices. For each nonempty fiber of tapes
with the same outside information, choose any fixed wrong gate verified
on every bad tape in that fiber. -/
theorem sacrificeTrial {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fact p.Prime] (v : Parameters q H n h p s R L)
    (split : Ω ≃ I × (Fin s → Bool)) (bad : Finset Ω)
    (fixed : ∀ w ∈ bad, ∃ g : Gate, Incorrect p g ∧
      ∀ x ∈ bad, (split x).1 = (split w).1 →
        IdentityAt p g (Nat.ofBits (split x).2)) :
    2^s * bad.card ≤ Fintype.card Ω := by
  apply equivCount split
  intro i
  let b := bad.filter fun w => (split w).1 = i
  let seeds := b.image fun w => (split w).2
  by_cases empty : b = ∅
  · change 2^s * (b.image _).card ≤ _
    simp [empty]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨wb,wi⟩ := mem_filter.mp hw
  obtain ⟨g,hg,acc⟩ := fixed w wb
  have sound := sacrificeCount v hg (seeds.image Nat.ofBits)
    (by
      intro u hu
      obtain ⟨d,_,rfl⟩ := mem_image.mp hu
      exact Nat.ofBits_lt_two_pow d)
    (by
      intro u hu
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨xb,xi⟩ := mem_filter.mp hx
      exact acc x xb (xi.trans wi.symm))
  rw [card_image_of_injective _ ofBits_injective, card_range] at sound
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact sound



section Calls
variable {Ω : Type} {D : ℕ}

/-- Select the first offending entry from a list fixed before the seed. -/
theorem firstBad {β : Type*} (l : List β) (ok : β → Prop) (wrong : ¬∀ b ∈ l, ok b) :
    ∃ before b after, l = before ++ b :: after ∧ (∀ x ∈ before, ok x) ∧ ¬ok b := by
  induction l with
  | nil => simp at wrong
  | cons b bs ih =>
    by_cases good : ok b
    · have tail : ¬∀ x ∈ bs, ok x := fun hg => wrong (List.forall_mem_cons.mpr ⟨good,hg⟩)
      obtain ⟨pre,x,post,rfl,hpre,bad⟩ := ih tail
      exact ⟨b::pre,x,post,rfl, List.forall_mem_cons.mpr ⟨good,hpre⟩,bad⟩
    · exact ⟨[],b,bs,rfl,by simp,good⟩

/-- A range call has a common threshold U and claimed bound B.
The list of pairs consists of data blocks and their pads. -/
structure RangeCall (Ω : Type) (s : ℕ) where
  I : Type
  finite : Fintype I
  split : Ω ≃ I × (Fin (s+4*s-1) → Bool)
  blocks : I → List (Block × Block)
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

namespace RangeCall
variable (c : RangeCall Ω s)

def within (b : Block × Block) : Prop := ∀ j < s, |lifts c.q c.H b.1 j| ≤ c.B

def accepts (w : Ω) : Prop :=
  ∀ b ∈ c.blocks (c.split w).1,
    WindowAccept c.q c.n s c.H b.1 b.2 c.U (bitSet (c.split w).2)

def correct (w : Ω) : Prop := ∀ b ∈ c.blocks (c.split w).1, c.within b

theorem rate [Fintype Ω] (bad : Finset Ω)
    (err : ∀ w ∈ bad, c.accepts w ∧ ¬c.correct w) :
    2^s * bad.card ≤ Fintype.card Ω := by
  classical
  let _ := c.finite
  apply rangeTrial c.valid c.positive c.rows c.holders c.majority c.nonneg c.split
  intro w hw
  obtain ⟨pre,b,post,hlist,_,wrong⟩ :=
    firstBad (c.blocks (c.split w).1) c.within (err w hw).2
  unfold within at wrong
  push Not at wrong
  obtain ⟨j,hj,hx⟩ := wrong
  refine ⟨b.1,b.2,⟨j,hj,c.threshold.trans_lt hx⟩,?_⟩
  intro v hv same
  apply (err v hv).1 b
  rw [same,hlist]
  simp

end RangeCall

/-- Verification uses one challenge for a fixed list of gates. A
verification tape enters the event only if the earlier ranges hold. -/
structure SacrificeCall (Ω : Type) (s : ℕ) where
  I : Type
  finite : Fintype I
  split : Ω ≃ I × (Fin s → Bool)
  gates : I → List Gate
  q : ℕ → ℕ
  H : Finset ℕ
  n : ℕ
  h : ℕ
  p : ℕ
  prime : p.Prime
  R : ℤ
  L : ℤ
  params : Parameters q H n h p s R L

namespace SacrificeCall
variable (c : SacrificeCall Ω s)

def accepts (w : Ω) : Prop :=
  ∀ g ∈ c.gates (c.split w).1,
    IdentityAt c.p g (Nat.ofBits (c.split w).2)

def correct (w : Ω) : Prop :=
  ∀ g ∈ c.gates (c.split w).1, (g.z : ZMod c.p) = (g.x : ZMod c.p) * (g.y : ZMod c.p)

theorem rate [Fintype Ω] (bad : Finset Ω)
    (err : ∀ w ∈ bad, c.accepts w ∧ ¬c.correct w) :
    2^s * bad.card ≤ Fintype.card Ω := by
  classical
  let _ := c.finite
  have : Fact c.p.Prime := ⟨c.prime⟩
  apply sacrificeTrial c.params c.split
  intro w hw
  obtain ⟨pre,g,post,hlist,_,wrong⟩ := firstBad (c.gates (c.split w).1)
    (fun g => (g.z : ZMod c.p) = (g.x : ZMod c.p) * (g.y : ZMod c.p)) (err w hw).2
  refine ⟨g,wrong,?_⟩
  intro v hv same
  apply (err v hv).1 g
  rw [same,hlist]
  simp

end SacrificeCall

inductive RawCall (Ω : Type) (s : ℕ) where
  | skip
  | range (c : RangeCall Ω s)
  | sacrifice (c : SacrificeCall Ω s)

namespace RawCall

def accepts : RawCall Ω s → Ω → Prop
  | .skip => fun _ => False
  | .range c => c.accepts
  | .sacrifice c => c.accepts

def correct : RawCall Ω s → Ω → Prop
  | .skip => fun _ => True
  | .range c => c.correct
  | .sacrifice c => c.correct

variable [Fintype Ω]

open scoped Classical in
/-- This event includes every raw accepting opening for an incorrect
conclusion, even if the adversary would choose to abort that execution. -/
def bad (c : RawCall Ω s) : Finset Ω :=
  univ.filter fun w => c.accepts w ∧ ¬c.correct w

theorem mem_bad {c : RawCall Ω s} {w : Ω} : w ∈ c.bad ↔ c.accepts w ∧ ¬c.correct w := by
  classical
  simp [bad]

def toTrial (c : RawCall Ω s) : Trial Ω s where
  bad := c.bad
  rate := by
    cases c with
    | skip => simp [bad, accepts]
    | range c => exact c.rate _ fun _ h => mem_bad.mp h
    | sacrifice c => exact c.rate _ fun _ h => mem_bad.mp h

variable (raw : Fin (D+10) → RawCall Ω s)

open scoped Classical in
def failure : Finset Ω :=
  univ.filter fun w => ∃ i, (raw i).accepts w ∧ ¬(raw i).correct w

theorem mem_failure {w : Ω} :
    w ∈ failure raw ↔ ∃ i, (raw i).accepts w ∧ ¬(raw i).correct w := by
  classical
  simp [failure]

theorem cover : failure raw ⊆ exceptional (fun i => (raw i).toTrial) := by
  classical
  intro w hw
  obtain ⟨i,hacc,hbad⟩ := (mem_failure raw).mp hw
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_bad.mpr ⟨hacc,hbad⟩⟩

theorem bound : 2^s * (failure raw).card ≤ (D+10)*Fintype.card Ω :=
  (Nat.mul_le_mul_left _ (card_le_card (cover raw))).trans (fixedBound _)

theorem sound {w : Ω} (hw : w ∉ failure raw) (i : Fin (D+10)) (ha : (raw i).accepts w) :
    (raw i).correct w :=
  Classical.byContradiction fun err => hw ((mem_failure raw).mpr ⟨i,ha,err⟩)


/-- A fixed-set run records which calls passed their final vote. Every
passing call on a sound prefix supplies the raw openings for that call.
In particular, a sacrifice only needs the earlier bounds on sound prefixes. -/
def Follows (passed : Fin (D+10) → Ω → Prop) : Prop :=
  ∀ w i, passed i w → (∀ j < i, passed j w → (raw j).correct w) → (raw i).accepts w

open scoped Classical in
def falseAcceptance (passed : Fin (D+10) → Ω → Prop) : Finset Ω :=
  univ.filter fun w => ∃ i, passed i w ∧ ¬(raw i).correct w

theorem traceCover {passed : Fin (D+10) → Ω → Prop} (follows : Follows raw passed) :
    falseAcceptance raw passed ⊆ failure raw := by
  classical
  intro w hw
  obtain ⟨i,hi⟩ := (mem_filter.mp hw).2
  let wrong := univ.filter fun j => passed j w ∧ ¬(raw j).correct w
  have ne : wrong.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := wrong.min' ne
  have hk : passed k w ∧ ¬(raw k).correct w := (mem_filter.mp (wrong.min'_mem ne)).2
  refine (mem_failure raw).mpr ⟨k,follows w k hk.1 ?_,hk.2⟩
  intro j hj hpassed
  by_contra hbad
  have mem : j ∈ wrong := mem_filter.mpr ⟨mem_univ _,hpassed,hbad⟩
  exact (not_le_of_gt hj) (wrong.min'_le j mem)

theorem traceBound {passed : Fin (D+10) → Ω → Prop} (follows : Follows raw passed) :
    2^s * (falseAcceptance raw passed).card ≤ (D+10)*Fintype.card Ω :=
  (Nat.mul_le_mul_left _ (card_le_card (traceCover raw follows))).trans (bound raw)

end RawCall
end Calls

section Applications

/-- The shift after preliminary checks needs these two equations even
on a prefix aborting before the final field-zero test. -/
theorem authenticated [Fact p.Prime] (v : Parameters q H n h p s R L)
    {x : Gates.Factors} {t : Gates.Tape} {u : ℕ} {d e : ℤ} (hu : u < 2^s)
    (left : CheckedEntry q H n h p R L u (Gates.sx u x t - d))
    (right : CheckedEntry q H n h p R L u (Gates.sy x t - e)) :
    Gates.Authenticated p (.checked u d e) x t := by
  have small : |(u : ℤ)| ≤ L := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hu.le) v.bits
  have one := entryZero v small left
  have two := entryZero v small right
  rw [Int.cast_sub, sub_eq_zero] at one two
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ p).mp one.symm,
    (ZMod.intCast_eq_intCast_iff _ _ p).mp two.symm⟩

theorem smallFits {Q : ℤ} {a : ℕ} {x : ℤ} (v : Scale R L) (gap : R * L^128 < Q)
    (low : a < 128) (small : Small R L a x) : 2 * |x| < Q :=
  lt_of_le_of_lt ((mul_le_mul_of_nonneg_left small (by decide : (0 : ℤ) ≤ 2)).trans
    ((v.double a).trans (v.increase low))) gap

/-- The deadline uses all recipients still honest at that instant.
Once that lift is bounded, later corruptions cannot affect extraction. -/
theorem deadlineBinding {K : Finset ℕ} (valid : Valid q H) (sub : K ⊆ H)
    (v : Scale R L) (gap : R * L^128 < (modulus q K : ℤ)) (msg : ℕ → ℤ)
    (accepted : |decode q H msg| ≤ R * L^15) :
    decode q K msg = decode q H msg :=
  shrink valid sub msg (smallFits v gap (by decide : 15 < 128) accepted)

theorem honestInputBound {x ξ : ℤ} (v : Scale R L) (pl : (p : ℤ) ≤ L)
    (hx : |x| ≤ p) (rnd : |ξ| ≤ R * L^5) : Small R L 7 (x + p*ξ) := by
  have first := Small.ofUnscaled v (show |x| ≤ L^1 by simpa using hx.trans pl)
  have mul := Small.scalar (show Small R L 5 ξ from rnd)
    (show |(p : ℤ)| ≤ L^1 by simpa using pl)
  exact (first.weaken v (by decide : 1 ≤ 6)).add mul v

/-- A sender corrupted after its irrevocable input send is bound to
the field element it actually submitted. -/
theorem honestInput {x ξ : ℤ} (valid : Valid q H)
    (v : Scale R L) (gap : R * L^128 < (modulus q H : ℤ)) (pl : (p : ℤ) ≤ L)
    (hx : |x| ≤ p) (rnd : |ξ| ≤ R * L^5) (msg : ℕ → ℤ)
    (sent : ∀ i ∈ H, (msg i : ZMod (q i)) = ((x + p*ξ : ℤ) : ZMod (q i))) :
    decode q H msg = x + p*ξ ∧ (decode q H msg : ZMod p) = (x : ZMod p) := by
  have eq := decodeUnique valid msg
    (smallFits v gap (by decide : 7 < 128) (honestInputBound v pl hx rnd)) sent
  exact ⟨eq, by simp [eq]⟩

/-- Honest generation of a mask scales the interval by at most L.
This applies separately to every complete or partial output group. -/
theorem honestMoment {X : ℕ → ℤ} {k : ℕ} (hk : k < n)
    (growth : (n : ℤ)^n ≤ L) (bound : ∀ i < n, |X i| ≤ B) :
    |Masks.moment (range n) X k| ≤ L * B := by
  have pos := (abs_nonneg _).trans (bound k hk)
  have each (i : ℕ) (hi : i ∈ range n) : |(i : ℤ)^k * X i| ≤ (n : ℤ)^k * B := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ i)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (mem_range.mp hi).le) _) (bound i (mem_range.mp hi))
      (abs_nonneg _) (by positivity)
  have power : (n : ℤ)^(k+1) ≤ L :=
    (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ n) hk).trans growth
  unfold Masks.moment
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum each) ?_)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_right power pos

theorem Scale.square (v : Scale R L) : Scale (R^2) L :=
  ⟨one_le_pow₀ v.r, v.l⟩

/-- A double mask formed from dealers u and w has the same field
residue in both components. Its large component fits in the stated scale. -/
theorem honestPair {u w : ℕ → ℤ} {k : ℕ} (v : Scale R L) (hk : k < n)
    (growth : (n : ℤ)^n ≤ L) (pl : (p : ℤ) ≤ L)
    (lo : ∀ i < n, |u i| ≤ R * L^14)
    (hi : ∀ i < n, |w i| ≤ R^2 * L^64) :
    let U := Masks.moment (range n) u k
    let V := Masks.moment (range n) (fun i => u i + p*w i) k
    |V| ≤ R^2 * L^67 ∧ (V : ZMod p) = (U : ZMod p) := by
  intro U V
  let W := Masks.moment (range n) w k
  have eq : V = U + p * W := by
    dsimp only [V,U,W,Masks.moment]
    rw [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have low : Small (R^2) L 15 U := by
    have small : |U| ≤ R * L^15 := (honestMoment hk growth lo).trans_eq (by ring)
    exact small.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [v.r] : R ≤ R^2) (pow_nonneg v.l0 _))
  have high : Small (R^2) L 65 W := (honestMoment hk growth hi).trans_eq (by ring)
  have scaled := high.scalar (show |(p : ℤ)| ≤ L^1 by simpa using pl)
  rw [eq]
  exact ⟨(low.weaken v.square (by decide : 15 ≤ 66)).add scaled v.square, by simp⟩

/-- Honest full CRT reduction of a masked product recovers the field
product after subtraction of the small mask. -/
theorem honestReduction {x y u z : ℤ} (valid : Valid q (range n)) (v : Scale R L)
    (gap : R^2 * L^128 < (modulus q (range n) : ℤ))
    (hx : |x| ≤ R * L^24) (hy : |y| ≤ R * L^24)
    (hz : |z| ≤ R^2 * L^67) (matchMasks : (z : ZMod p) = (u : ZMod p))
    (msg : ℕ → ℤ) (sent : ∀ i ∈ range n,
      (msg i : ZMod (q i)) = ((x*y+z : ℤ) : ZMod (q i))) :
    decode q (range n) msg = x*y+z ∧
      ((Masks.centered p (decode q (range n) msg) - u : ℤ) : ZMod p) =
        (x : ZMod p) * (y : ZMod p) := by
  have prod : Small (R^2) L 48 (x*y) := by
    rw [Small, abs_mul]
    refine (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq ?_
    ring
  have sum := (prod.weaken v.square (by decide : 48 ≤ 67)).add hz v.square
  have eq := decodeUnique valid msg (smallFits v.square gap (by decide : 68 < 128) sum) sent
  refine ⟨eq,?_⟩
  rw [eq, Int.cast_sub, (ZMod.intCast_eq_intCast_iff _ _ p).mpr (Masks.centeredMod _ _),
    Int.cast_add, Int.cast_mul, matchMasks, add_sub_cancel_right]


theorem privateWindowBound {a : ℕ} {x : ℕ → ℤ} {z : ℤ} (v : Scale R L) (hs : (s : ℤ) ≤ L)
    (data : ∀ j < s, |x j| ≤ R * L^a) (pad : |z| ≤ R * L^(a+5))
    (c : Finset ℕ) (i : ℕ) :
    |z + Masks.window s c x i| ≤ R * L^(a+6) := by
  have pos := mul_nonneg v.r0 (pow_nonneg v.l0 a)
  have small : Small R L (a+1) (Masks.window s c x i) := by
    have le := Masks.padBound pos data c i
    rw [Masks.padMove, abs_neg] at le
    exact (le.trans (mul_le_mul_of_nonneg_right hs pos)).trans_eq (by ring)
  exact Small.add pad (small.weaken v (by omega)) v

theorem reductionWindowBound {x : ℕ → ℤ} (hs : (s : ℤ) ≤ L)
    (data : ∀ j < s, |x j| ≤ L) (c : Finset ℕ) (i : ℕ) :
    |Masks.window s c x i| ≤ L^2 := by
  have pos := (Int.natCast_nonneg _).trans hs
  have le := Masks.padBound pos data c i
  rw [Masks.padMove, abs_neg] at le
  exact (le.trans (mul_le_mul_of_nonneg_right hs pos)).trans_eq (by ring)

/-- Any vector of honest local residues reconstructs the true row.
The same argument applies with the private and unpadded thresholds. -/
theorem honestWindow (valid : Valid q (range n)) (gap : 2 * U < (modulus q (range n) : ℤ))
    (X Z : Block) (x z : ℕ → ℤ) (c : Finset ℕ)
    (data : ∀ j < s, ∀ i < n, (X j i : ZMod (q i)) = (x j : ZMod (q i)))
    (pads : ∀ r < 4*s, ∀ i < n, (Z r i : ZMod (q i)) = (z r : ZMod (q i)))
    (fit : ∀ r < 4*s, |z r + Masks.window s c x r| ≤ U) :
    WindowAccept q n s (range n) X Z U c := by
  intro r hr
  have hr' := mem_range.mp (mem_filter.mp hr).1
  let msg (i : ℕ) := Z r i + Masks.window s c (fun j => X j i) r
  refine ⟨msg,fun _ _ => rfl,?_⟩
  have matchesRow : ∀ i ∈ range n, (msg i : ZMod (q i)) =
      ((z r + Masks.window s c x r : ℤ) : ZMod (q i)) := by
    intro i hi
    unfold msg Masks.window
    rw [Int.cast_add, Int.cast_add, pads r hr' i (mem_range.mp hi), Int.cast_sum, Int.cast_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [term]
    split
    · exact data j (mem_range.mp hj) i (mem_range.mp hi)
    · rfl
  rw [decodeUnique valid msg (by have := fit r hr'; omega) matchesRow]
  exact fit r hr'

theorem honestZero (v : Parameters q (range n) n h p s R L)
    (W : ℕ → ℤ) (bound : ∀ j < h, |W j| ≤ R * L^35)
    (field : ∀ j < h, (W j : ZMod p) = 0) :
    ZeroAccept q (range n) n h p (R * L^40) W := by
  intro r hr
  let msg := fun _ : ℕ => word h W r
  have fits := (wordBound W bound (mem_range.mp hr)).trans v.fit
  have small := smallFits v.toScale v.gap (by decide : 40 < 128) fits
  refine ⟨msg,fun _ _ => rfl,?_⟩
  rw [decodeUnique v.valid msg small (fun _ _ => rfl)]
  refine ⟨fits,?_⟩
  rw [word, Int.cast_sum]
  apply sum_eq_zero
  intro i hi
  rw [Int.cast_mul, field i (mem_range.mp hi), zero_mul]

theorem honestSacrifice {g : Gate} (u : ℤ)
    (main : (g.z : ZMod p) = (g.x : ZMod p) * (g.y : ZMod p))
    (aux : (g.c : ZMod p) = (g.a : ZMod p) * (g.b : ZMod p)) :
    let d := Masks.centered p (u*g.x-g.a)
    let e := Masks.centered p (g.y-g.b)
    ((u*g.x-g.a-d : ℤ) : ZMod p) = 0 ∧ ((g.y-g.b-e : ℤ) : ZMod p) = 0 ∧
      (check d e g.a g.b g.c g.z u : ZMod p) = 0 := by
  intro d e
  have hd : (d : ZMod p) = ((u*g.x-g.a : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr (Masks.centeredMod _ _)
  have he : (e : ZMod p) = ((g.y-g.b : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr (Masks.centeredMod _ _)
  refine ⟨by rw [Int.cast_sub,hd,sub_self], by rw [Int.cast_sub,he,sub_self],?_⟩
  unfold check
  push_cast at hd he ⊢
  rw [hd,he,main,aux]
  ring


open Circuit in
def gateOf (x : Wires) (c : Cell) : Gate :=
  ⟨(args c.op x).x, (args c.op x).y, wire c, c.tape.a, c.tape.b,
   Gates.auxOutput c.op.auxReply c.tape⟩

def gateList (x : Circuit.Wires) : List Circuit.Cell → List Gate
  | [] => []
  | c :: cs => gateOf x c :: gateList (Circuit.extend c x) cs

theorem circuitCorrect (x : Circuit.Wires) (cs : List Circuit.Cell)
    (checked : ∀ g ∈ gateList x cs, (g.z : ZMod p) = (g.x : ZMod p) * (g.y : ZMod p)) :
    Circuit.correct p x cs := by
  induction cs generalizing x with
  | nil => trivial
  | cons c cs ih =>
    rw [gateList, List.forall_mem_cons] at checked
    rw [Circuit.correct]
    refine ⟨(ZMod.intCast_eq_intCast_iff _ _ p).mp ?_,ih _ checked.2⟩
    rw [Circuit.eval, Gates.product, Int.cast_mul]
    exact checked.1

/-- Transfer fixed-set soundness to a circuit evaluation, with wire
values read in program order. Initial representatives need only agree
with the intended inputs in the field. -/
theorem acceptedCircuit {Ω : Type} [Fintype Ω] {D : ℕ} (raw : Fin (D+10) → RawCall Ω s)
    {w : Ω} (hw : w ∉ RawCall.failure raw) (i : Fin (D+10))
    (ver : SacrificeCall Ω s) (slot : raw i = .sacrifice ver)
    (ha : ver.accepts w) (x y : Circuit.Wires) (cs : List Circuit.Cell)
    (layout : ver.gates (ver.split w).1 = gateList x cs) (inputs : Circuit.agrees ver.p x y) :
    Circuit.agrees ver.p (Circuit.actual x cs) (Circuit.compute y (cs.map Circuit.Cell.op)) := by
  apply Circuit.evaluate cs inputs
  apply circuitCorrect
  have correct : ver.correct w := by
    have ok := RawCall.sound raw hw i
    rw [slot] at ok
    exact ok ha
  rw [← layout]
  exact correct

/-- A checked stage records the king's actual replies and the raw
preliminary openings for the two differences. Other stages need none. -/
def Preliminary (q : ℕ → ℕ) (H : Finset ℕ) (n h p s : ℕ) (R L : ℤ)
    (x : Circuit.Wires) : List Circuit.Cell → Prop
  | [] => True
  | c::cs =>
    (∀ a d e, c.op.stage = .checked a d e → ∃ u < 2^s, a = (u : ℕ) ∧
      CheckedEntry q H n h p R L a (Gates.sx a (Circuit.args c.op x) c.tape - d) ∧
      CheckedEntry q H n h p R L a (Gates.sy (Circuit.args c.op x) c.tape - e)) ∧
    Preliminary q H n h p s R L (Circuit.extend c x) cs

theorem circuitAuthenticated [Fact p.Prime] (v : Parameters q H n h p s R L)
    (x : Circuit.Wires) (cs : List Circuit.Cell) (ha : Preliminary q H n h p s R L x cs) :
    Circuit.authenticated p x cs := by
  induction cs generalizing x with
  | nil => trivial
  | cons c cs ih =>
    rw [Preliminary] at ha
    rw [Circuit.authenticated]
    refine ⟨?_,ih _ ha.2⟩
    cases eq : c.op.stage with
    | unused | reduced | challenged => trivial
    | checked a d e =>
      obtain ⟨u,hu,rfl,hx,hy⟩ := ha.1 a d e eq
      exact authenticated v hu hx hy

end Applications
end CRTActive.Checks
