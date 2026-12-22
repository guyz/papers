module

public import Adaptive.Parameters
public import Adaptive.Budget
public import Adaptive.HybridCalls

/-!
# Singleton bound calls and communication in the hybrid

The two parameters of a bound call are the same number B₀. A raw
contribution is checked before taking moments. Accepted contributions
are interpreted by centered CRT on the roster frozen at the call.
The bit accounting charges ideal-service submissions, specified leakage
to a single adversary and delivery to all parties. It does not count an
implementation of those services by a different channel protocol.
-/
@[expose] public section
namespace CRTActive.HybridCost
open Finset Parameters Gates

section Integers
variable {R L p ξ x y z B : ℤ} {a n k : ℕ}

/-- Numerical acceptance test before any optional veto, with one item
and equal data and pad bounds. -/
def accepts (B₀ x : ℤ) : Prop := |x| ≤ 2 * (B₀ * 1 + B₀)

theorem singleton (B₀ x : ℤ) : accepts B₀ x ↔ |x| ≤ 4 * B₀ := by
  unfold accepts
  rw [show 2 * (B₀ * 1 + B₀) = 4 * B₀ by ring]

theorem acceptsSmall (h : |x| ≤ B) : accepts B x := by
  rw [singleton]
  have := abs_nonneg x
  omega

theorem rawSlack (hr : 1 ≤ R) (hl : 4 ≤ L) (h : accepts (R*L^a) x) :
    |x| ≤ R*L^(a+1) := by
  rw [singleton] at h
  rw [pow_succ,← mul_assoc R,mul_comm _ L]
  exact h.trans (mul_le_mul_of_nonneg_right hl (by positivity))

/-- The input test is on the submitted integer, including the factor p.
The quotient draw itself has the smaller radius R L⁵. -/
theorem honestInput (hr : 1 ≤ R) (hl : 4 ≤ L) (hp : 0 < p) (pl : p ≤ L)
    (hx : 2*|x| < p) (hξ : |ξ| ≤ R*L^5) :
    |x+p*ξ| ≤ R*L^7 ∧ accepts (R*L^7) (x+p*ξ) := by
  have small := Parameters.honestInput hr (by omega : 2 ≤ L)
    (show |p| ≤ L by rwa [abs_of_pos hp]) (show |x| ≤ L by omega) hξ
  exact ⟨small,acceptsSmall small⟩

theorem inputSlack (hr : 1 ≤ R) (hl : 4 ≤ L) (h : accepts (R*L^7) x) :
    |x| ≤ R*L^8 ∧ |x| ≤ R*L^15 ∧ |x| ≤ R*L^16 := by
  have u := rawSlack hr hl h
  exact ⟨u,u.trans (grow (by omega) (by omega) (by decide)),
    u.trans (grow (by omega) (by omega) (by decide))⟩

theorem replySlack (hl : 4 ≤ L) (pl : p ≤ L) (h : accepts p z) :
    |z| ≤ L^2 ∧ |z| ≤ L^4 := by
  have low : |z| ≤ L^2 := by
    rw [pow_two]
    have hz := (singleton _ _).mp h
    have := abs_nonneg z
    exact hz.trans (mul_le_mul hl pl (by omega) (by omega))
  exact ⟨low,low.trans (pow_le_pow_right₀ (by omega) (by decide))⟩

theorem honestReply (hp : 0 < p) (odd : p % 2 = 1) (d : ℤ) :
    accepts p (Masks.centered p d) := by
  apply acceptsSmall
  have := Masks.centeredBound hp odd d
  omega

theorem rowSlack (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (hk : k < n) {u : ℕ → ℤ} (h : ∀ j < n, accepts (R*L^a) (u j)) :
    |Masks.moment (range n) u k| ≤ R*L^(a+2) :=
  generated hk (by omega) (by omega) size (fun j hj => rawSlack hr hl (h j hj))

theorem ordinaryRow (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (hk : k < n) {u : ℕ → ℤ} (h : ∀ j < n, accepts (R*L^5) (u j)) :
    |Masks.moment (range n) u k| ≤ R*L^7 ∧ |Masks.moment (range n) u k| ≤ R*L^15 := by
  have low := rowSlack hr hl size hk h
  exact ⟨low,low.trans (grow (by omega) (by omega) (by decide))⟩

theorem auxiliaryRow (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (hk : k < n) {u : ℕ → ℤ} (h : ∀ j < n, accepts (R*L^14) (u j)) :
    |Masks.moment (range n) u k| ≤ R*L^16 ∧ |Masks.moment (range n) u k| ≤ R*L^24 := by
  have low := rowSlack hr hl size hk h
  exact ⟨low,low.trans (grow (by omega) (by omega) (by decide))⟩

/-- Each raw column may have inconsistent local coordinates. -/
abbrev Contributions := ℕ → ℕ → ℤ

def localRow (n k : ℕ) (u : Contributions) (i : ℕ) : ℤ :=
  Masks.moment (range n) (fun j => u j i) k

noncomputable def column (q : ℕ → ℕ) (H : Finset ℕ) (u : Contributions) (j : ℕ) :=
  Checks.decode q H (u j)

variable {q : ℕ → ℕ} {H K : Finset ℕ}

/-- Applying E locally and decoding on any later honest subset recovers
the moment of the originally checked integers. -/
theorem decodeRow (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (gap : R*L^128 < (Checks.modulus q K : ℤ)) (hk : k < n) (ha : a+2 < 128)
    {u : Contributions} (h : ∀ j < n, accepts (R*L^a) (column q H u j)) :
    Checks.decode q K (localRow n k u) = Masks.moment (range n) (column q H u) k ∧
    |Checks.decode q K (localRow n k u)| ≤ R*L^(a+2) := by
  have bd := rowSlack hr hl size hk h
  have eq : Checks.decode q K (localRow n k u) = Masks.moment (range n) (column q H u) k := by
    apply Checks.decodeUnique (valid.mono sub) _
      (centeredSmall (by omega) (by omega) gap bd ha)
    intro i hi
    simp only [localRow,Masks.moment,Int.cast_sum,Int.cast_mul,column,
      Checks.decodeAt valid _ (sub hi)]
  exact ⟨eq,eq.symm ▸ bd⟩

theorem shrinkRaw (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q K : ℤ))
    {msg : ℕ → ℤ} (ha : a+1 < 128)
    (h : accepts (R*L^a) (Checks.decode q H msg)) :
    Checks.decode q K msg = Checks.decode q H msg :=
  Checks.shrink valid sub msg (centeredSmall (by omega) (by omega) gap (rawSlack hr hl h) ha)

theorem shrinkReply (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q K : ℤ))
    (pl : p ≤ L) {msg : ℕ → ℤ} (h : accepts p (Checks.decode q H msg)) :
    Checks.decode q K msg = Checks.decode q H msg :=
  Checks.shrink valid sub msg (centeredSmall (by omega) (by omega) gap
    (unitScale hr (replySlack hl pl h).1) (by decide))

/-- Only the four short contributions are checked. The two large
components of a mask pair remain arbitrary in the following bounds. -/
structure ShortRows where
  u : Contributions
  a : Contributions
  b : Contributions
  uAux : Contributions

structure Passed (q : ℕ → ℕ) (H : Finset ℕ) (n : ℕ) (R L : ℤ) (w : ShortRows) : Prop where
  u : ∀ j < n, accepts (R*L^5) (column q H w.u j)
  a : ∀ j < n, accepts (R*L^14) (column q H w.a j)
  b : ∀ j < n, accepts (R*L^14) (column q H w.b j)
  uAux : ∀ j < n, accepts (R*L^14) (column q H w.uAux j)

noncomputable def readRow (q : ℕ → ℕ) (K : Finset ℕ) (n k : ℕ)
    (w : ShortRows) (v vAux : ℤ) : Tape :=
  ⟨Checks.decode q K (localRow n k w.u), v,
   Checks.decode q K (localRow n k w.a), Checks.decode q K (localRow n k w.b),
   Checks.decode q K (localRow n k w.uAux), vAux⟩

/-- The growth and replay hypotheses for an arbitrary checked gate.
The accepted reductions are the four replies d₀, the auxiliary reply,
d and e. No correctness assumption on the multiplication is used. -/
theorem gateGrowth (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (gap : R*L^128 < (Checks.modulus q K : ℤ)) (hk : k < n)
    {w : ShortRows} (h : Passed q H n R L w) (v vAux : ℤ)
    {f : Factors} (hx : |f.x| ≤ R*L^18) (hy : |f.y| ≤ R*L^18)
    {α d e reply auxReply : ℤ} (pl : p ≤ L) (hα : |α| ≤ L)
    (hd : accepts p d) (he : accepts p e) (hd₀ : accepts p reply) (hc : accepts p auxReply) :
    let t := readRow q K n k w v vAux
    Growth R L f t α d e reply auxReply ∧
    (Stage.checked α d e).controlled R L f t ∧
    Checks.Bounded R L ⟨f.x,f.y,output reply t,t.a,t.b,auxOutput auxReply t⟩ := by
  intro t
  have h₂ : 2 ≤ L := by omega
  have h₀ : 0 ≤ R := by omega
  have hu : |t.u| ≤ R*L^15 :=
    (decodeRow valid sub hr hl size gap hk (by decide) h.u).2.trans (grow h₀ h₂ (by decide))
  have ha : |t.a| ≤ R*L^24 :=
    (decodeRow valid sub hr hl size gap hk (by decide) h.a).2.trans (grow h₀ h₂ (by decide))
  have hb : |t.b| ≤ R*L^24 :=
    (decodeRow valid sub hr hl size gap hk (by decide) h.b).2.trans (grow h₀ h₂ (by decide))
  have hu' : |t.uAux| ≤ R*L^24 :=
    (decodeRow valid sub hr hl size gap hk (by decide) h.uAux).2.trans (grow h₀ h₂ (by decide))
  have hd' := (replySlack hl pl hd).2
  have he' := (replySlack hl pl he).2
  have hd₀' := (replySlack hl pl hd₀).2
  have hc' := (replySlack hl pl hc).2
  exact ⟨growthTable hr h₂ hx hy hu ha hb hu' hα hd' he' hd₀' hc',
    ⟨⟨hx,hy⟩,⟨ha,hb⟩,hα,hd',he'⟩,
    Checks.boundedGate ⟨hr,h₂⟩ hx hy hu hd₀' ha hb hu' hc'⟩

/-- In the ideal zero test the whole reconstructed sharing is disclosed.
The accepted differences yield exactly the field identities for replay. -/
theorem zeroOpening (valid : Checks.Valid q H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q H : ℤ))
    {msg : ℕ → ℤ} (small : |z| ≤ R*L^31)
    (shares : ∀ i ∈ H, (msg i : ZMod (q i)) = (z : ZMod (q i))) :
    Checks.decode q H msg = z :=
  Checks.decodeUnique valid _ (centeredSmall (by omega) (by omega) gap small (by decide)) shares

theorem preliminary (valid : Checks.Valid q H)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q H : ℤ))
    {α d e reply auxReply : ℤ} {t : Tape} {f : Factors}
    (growth : Growth R L f t α d e reply auxReply) {x y : ℕ → ℤ}
    (left : ∀ i ∈ H, (x i : ZMod (q i)) = ((sx α f t - d : ℤ) : ZMod (q i)))
    (right : ∀ i ∈ H, (y i : ZMod (q i)) = ((sy f t - e : ℤ) : ZMod (q i)))
    (passX : p ∣ Checks.decode q H x) (passY : p ∣ Checks.decode q H y) :
    Authenticated p (.checked α d e) f t := by
  rw [zeroOpening valid hr hl gap growth.leftCheck left] at passX
  rw [zeroOpening valid hr hl gap growth.rightCheck right] at passY
  exact ⟨Int.modEq_iff_dvd.mpr passX, Int.modEq_iff_dvd.mpr passY⟩

end Integers

section Counts
variable {n t g I o s lam W h : ℕ}

/-- Number of occupied and zero-padded slots when the batch size is h. -/
def padded (h u : ℕ) := h * (u ⌈/⌉ h)

theorem paddedBounds (hh : 0 < h) (u : ℕ) : u ≤ padded h u ∧ padded h u ≤ u+h := by
  have q : u ⌈/⌉ h ≤ u/h+1 := by
    apply (ceilDiv_le_iff_le_mul hh).mpr
    rw [mul_add,mul_one]
    have rem := Nat.mod_lt u hh
    have eq := Nat.div_add_mod u h
    omega
  unfold padded
  refine ⟨(ceilDiv_le_iff_le_mul hh).mp le_rfl, (Nat.mul_le_mul_left h q).trans ?_⟩
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le u h) h

/-- Inputs, four short columns per dealer group, and four king replies
per gate. The high mask integers are never bound-checked. -/
def boundCalls (n t I g : ℕ) := I + 4 * dealerDraws n (n-t) g + 4*g

/-- The preliminary list is a single list of 2g entries. The next
list checks all g residuals. The last list checks one veto per party. -/
def zeroSlots (h n g : ℕ) := padded h (2*g) + padded h g + padded h n

theorem boundCalls_le (ht : 2*t < n) :
    boundCalls n t I g ≤ I + 12*g + 4*n := by
  have h := dealerDraws_le (n := n) (h := n-t) (by omega) (by omega) g
  unfold boundCalls
  omega

theorem zeroSlots_le (hh : 0 < h) : zeroSlots h n g ≤ 3*g+n+3*h := by
  have f := paddedBounds hh
  unfold zeroSlots
  have := f (2*g)
  have := f g
  have := f n
  omega

/-- A full private vector uses at most W = nw bits. The schedule
allocates one vector per input, six per dealer in each group, four
pairs of openings and replies, n vectors per output and n veto vectors. -/
def privateVectors (n t I g o : ℕ) :=
  I + 6 * dealerDraws n (n-t) g + 8*g + n*o + n

theorem privateVectors_le (ht : 2*t < n) :
    privateVectors n t I g o ≤ I + 20*g + 7*n + n*o := by
  have h := dealerDraws_le (n := n) (h := n-t) (by omega) (by omega) g
  unfold privateVectors
  omega

/-- Each parallel coin call sends lam bits once to the adversary and
once per party. It has space for the veto and n verdict bits. -/
def coinBits (n s lam : ℕ) := (s ⌈/⌉ lam) * ((n+1)*lam + (n+1))

theorem coinBits_le (hn : 0 < n) (hlam : 0 < lam) (hs : lam ≤ s) :
    coinBits n s lam ≤ 8*n*s := by
  have le : padded lam s ≤ 2*s := (paddedBounds hlam s).2.trans (by omega)
  have block : (n+1)*lam + (n+1) ≤ 4*n*lam := by
    have h₁ : n+1 ≤ (n+1)*lam := Nat.le_mul_of_pos_right _ hlam
    have h₂ : (n+1)*lam ≤ 2*n*lam := Nat.mul_le_mul_right _ (by omega)
    rw [show 4*n*lam = 2*(2*n*lam) by ring]
    omega
  unfold coinBits
  calc
    _ ≤ (s ⌈/⌉ lam) * (4*n*lam) := Nat.mul_le_mul_left _ block
    _ = (4*n)*padded lam s := by unfold padded; ring
    _ ≤ (4*n)*(2*s) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

/-- Budget per singleton bound call. The three W-bit slots cover
submissions, the optional disclosure for a corrupt owner and the
recovered coordinates at corrupt parties. A zero check has only the
submissions and a complete sharing disclosed once. Charging a verdict
per zero-check slot overcounts the one verdict per batch. -/
def boundBits (n W : ℕ) := 3*W+n+1
def zeroBits (n W : ℕ) := 2*W+n+1

/-- A conservative fixed-length bit budget. In addition to all private
and ideal-service traffic, reserve one public parameter vector per party
and two constant vectors per gate. Call types determine the thresholds. -/
def traffic (n t I g o s lam W : ℕ) : ℕ :=
  privateVectors n t I g o * W +
  boundCalls n t I g * boundBits n W +
  zeroSlots (n-t) n g * zeroBits n W +
  coinBits n s lam + (n+2*g)*W

theorem traffic_le (ht : 2*t < n) (hlam : 0 < lam) (hs : lam ≤ s)
    (nw : n ≤ W) (sw : s ≤ W) :
    traffic n t I g o s lam W ≤ (6*I+94*g+52*n+n*o)*W := by
  have b : boundBits n W ≤ 5*W := by unfold boundBits; omega
  have z : zeroBits n W ≤ 4*W := by unfold zeroBits; omega
  have zz : zeroSlots (n-t) n g ≤ 3*g+4*n :=
    (zeroSlots_le (show 0 < n-t by omega)).trans (by omega)
  have c : coinBits n s lam ≤ 8*n*W :=
    (coinBits_le (by omega) hlam hs).trans (Nat.mul_le_mul_left _ sw)
  unfold traffic
  calc
    _ ≤ (I+20*g+7*n+n*o)*W + (I+12*g+4*n)*(5*W) + (3*g+4*n)*(4*W) +
        8*n*W + (n+2*g)*W :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (privateVectors_le ht))
          (Nat.mul_le_mul (boundCalls_le ht) b)) (Nat.mul_le_mul zz z)) c) _
    _ = _ := by ring

theorem publicOutputTraffic (ht : 2*t < n) (ho : 1 ≤ o)
    (hlam : 0 < lam) (hs : lam ≤ s) (nw : n ≤ W) (sw : s ≤ W) :
    traffic n t I g o s lam W ≤ 94*(I+g+n*o)*W := by
  refine (traffic_le ht hlam hs nw sw).trans (Nat.mul_le_mul_right _ ?_)
  have : n ≤ n*o := Nat.le_mul_of_pos_right _ ho
  omega

end Counts

section Widths
variable {n t B c s lam I g o p : ℕ} {ε : ℝ}

/-- The ceiling in the chosen width adds less than one bit per residue. -/
theorem widthUpper (hn : 0 < n) (he : 0 < ε) :
    ε * ((n * width ε n B c : ℕ) : ℝ) < 256*(B:ℝ) + (n:ℝ)*((c:ℝ)+ε) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have cap : (width ε n B c : ℝ) < (256*(B:ℝ)/n + c)/ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  calc
    _ = (width ε n B c:ℝ)*ε*n := by rw [Nat.cast_mul]; ring
    _ < ((256*(B:ℝ)/n + c)/ε + 1)*ε*n :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right cap he) hp
    _ = _ := by
      rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul,add_mul,add_mul,div_mul_cancel₀ _ hp.ne']
      ring

/-- The lower bound also pays for control bits, challenges and the
public field modulus. The theorem does not require a prime density
estimate for the base primes. -/
theorem widthLower (hn : 0 < n) (hB : 0 < B) (he : 0 < ε)
    (ht : (t:ℝ) < (1/2-ε)*n) :
    n ≤ n * width ε n B c ∧ B ≤ n * width ε n B c := by
  have h := widthGap (c := c) hn hB he ht
  have positive : 0 < n * width ε n B c := by omega
  have hw : 0 < width ε n B c := Nat.pos_of_mul_pos_left positive
  exact ⟨Nat.le_mul_of_pos_right _ hw,by omega⟩

theorem widthRatio (hn : 0 < n) (hB : 0 < B) (he : 0 < ε)
    (ht : (t:ℝ) < (1/2-ε)*n) (nb : n ≤ B) {κ : ℕ} (hc : n*c ≤ κ*B) :
    B ≤ n * width ε n B c ∧
    ε * ((n * width ε n B c : ℕ) : ℝ) < (257+(κ:ℝ))*(B:ℝ) := by
  have up : (n:ℝ)*c ≤ (κ:ℝ)*B := by exact_mod_cast hc
  have hnb : (n:ℝ) ≤ B := by exact_mod_cast nb
  have nt : 0 ≤ (t:ℝ) := by positivity
  refine ⟨(widthLower hn hB he ht).2, (widthUpper hn he).trans_le ?_⟩
  linarith

/-- A finite bit inequality for the hybrid with at least one public
output. Here c is the maximum bit length of the supplied prime bases.
The factor κ accounts explicitly for the size of those bases. -/
theorem hybridBits (hn : 0 < n) (he : 0 < ε) (ht : (t:ℝ) < (1/2-ε)*n)
    (ho : 1 ≤ o) (hlam : 0 < lam) (ls : lam ≤ s) (ns : n ≤ s)
    {κ : ℕ} (hc : n*c ≤ κ*budgetBits n p s) :
    let B := budgetBits n p s
    let W := n * width ε n B c
    ε * (traffic n t I g o s lam W : ℝ) ≤
      (94:ℝ)*(I+g+n*o : ℕ)*(257+(κ:ℝ))*B := by
  intro B W
  have sb : s ≤ B := by unfold B budgetBits; omega
  have hB : 0 < B := hn.trans_le (ns.trans sb)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 2*t < n := by
    have u : 2*(t:ℝ) < n := by linarith [mul_pos he hn']
    exact_mod_cast u
  have lower := widthLower (c := c) hn hB he ht
  have upper := (widthRatio hn hB he ht (ns.trans sb) hc).2
  have bits := publicOutputTraffic (I := I) (g := g) ht' ho hlam ls lower.1 (sb.trans lower.2)
  have cast : (traffic n t I g o s lam W:ℝ) ≤ 94*(I+g+n*o : ℕ)*(W:ℝ) := by
    exact_mod_cast bits
  calc
    _ ≤ ε*(94*(I+g+n*o : ℕ)*(W:ℝ)) := mul_le_mul_of_nonneg_left cast he.le
    _ = 94*(I+g+n*o : ℕ)*(ε*(W:ℝ)) := by ring
    _ ≤ 94*(I+g+n*o : ℕ)*((257+(κ:ℝ))*B) :=
      mul_le_mul_of_nonneg_left upper.le (by positivity)
    _ = _ := by ring

end Widths

section Services
open HybridCalls
variable {n k h : ℕ} {q : ℕ → ℕ} {K : Finset ℕ} {f : Frozen n}
variable {R L p x B : ℤ}

/-- A successful singleton invocation fixes the same bounded lift on
every later honest subset satisfying the modulus gap. -/
theorem acceptedAt (valid : Checks.Valid q f.honest) (sub : K ⊆ f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q K : ℤ))
    {a owner : ℕ} {veto : Bool} {msg : Packet} (ha : a+1 < 128)
    (pass : (bounds f q owner (R*L^a) msg).answer veto = true) :
    Checks.decode q K msg = Checks.decode q f.honest msg ∧
    |Checks.decode q K msg| ≤ R*L^(a+1) := by
  have h := (singleton _ _).mpr (boundsPass.mp pass).1
  have eq := shrinkRaw valid sub hr hl gap ha h
  exact ⟨eq,eq.symm ▸ rawSlack hr hl h⟩

theorem inputAt (valid : Checks.Valid q f.honest) (sub : K ⊆ f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q K : ℤ))
    {owner : ℕ} {veto : Bool} {msg : Packet}
    (pass : (bounds f q owner (R*L^7) msg).answer veto = true) :
    Checks.decode q K msg = Checks.decode q f.honest msg ∧
    |Checks.decode q K msg| ≤ R*L^8 :=
  acceptedAt valid sub hr hl gap (by decide) pass

/-- The input service accepts a legitimate sharing in the absence of
a veto, including a changed quotient that still fits its sampling box. -/
theorem inputComplete (valid : Checks.Valid q f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    (hp : 0 < p) (pl : p ≤ L) (hx : 2*|x| < p) {ξ : ℤ} (hξ : |ξ| ≤ R*L^5)
    (owner : ℕ) {msg : Packet} (sent : Agree q f.honest msg (fun _ => x+p*ξ)) :
    (bounds f q owner (R*L^7) msg).answer false = true := by
  obtain ⟨bd,ok⟩ := honestInput hr hl hp pl hx hξ
  apply boundsPass.mpr
  rw [Checks.decodeUnique valid msg
    (centeredSmall (by omega) (by omega) gap bd (by decide)) sent]
  exact ⟨(singleton _ _).mp ok,rfl⟩

/-- Different calls need not use identical rosters. The recipient set
K used to read the replies is contained in each frozen roster. -/
def CheckedReply (n : ℕ) (q : ℕ → ℕ) (K : Finset ℕ) (p d : ℤ) : Prop :=
  ∃ (roster : Frozen n) (king : ℕ) (msg : Packet) (veto : Bool),
    K ⊆ roster.honest ∧ (bounds roster q king p msg).answer veto = true ∧
    d = Checks.decode q K msg

theorem checkedReply (valid : Checks.Valid q (range n))
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q K : ℤ))
    (pl : p ≤ L) (h : CheckedReply n q K p x) : accepts p x := by
  obtain ⟨r,king,msg,veto,sub,pass,rfl⟩ := h
  have low := (singleton _ _).mpr (boundsPass.mp pass).1
  rw [shrinkReply (valid.mono r.subset) sub hr hl gap pl low]
  exact low

/-- Successful bounds calls on all short dealer columns in the common
preprocessing phase. The four arrays of service replies can differ. -/
def ShortAccepted (f : Frozen n) (q : ℕ → ℕ) (R L : ℤ) (w : ShortRows) : Prop :=
  ∀ j < n, ∃ v₁ v₂ v₃ v₄,
    (bounds f q j (R*L^5) (w.u j)).answer v₁ = true ∧
    (bounds f q j (R*L^14) (w.a j)).answer v₂ = true ∧
    (bounds f q j (R*L^14) (w.b j)).answer v₃ = true ∧
    (bounds f q j (R*L^14) (w.uAux j)).answer v₄ = true

theorem shortPassed {w : ShortRows} (h : ShortAccepted f q R L w) :
    Passed q f.honest n R L w := by
  constructor <;> intro j hj <;>
    obtain ⟨_,_,_,_,hu,ha,hb,hc⟩ := h j hj
  · exact (singleton _ _).mpr (boundsPass.mp hu).1
  · exact (singleton _ _).mpr (boundsPass.mp ha).1
  · exact (singleton _ _).mpr (boundsPass.mp hb).1
  · exact (singleton _ _).mpr (boundsPass.mp hc).1

theorem serviceGrowth (valid : Checks.Valid q (range n)) (sub : K ⊆ f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (size : (n:ℤ)^n ≤ L)
    (gap : R*L^128 < (Checks.modulus q K : ℤ)) (hk : k < n)
    {w : ShortRows} (passed : ShortAccepted f q R L w) (v vAux : ℤ)
    {x : Factors} (hx : |x.x| ≤ R*L^18) (hy : |x.y| ≤ R*L^18)
    {α d e reply auxReply : ℤ} (pl : p ≤ L) (hα : |α| ≤ L)
    (hd : CheckedReply n q K p d) (he : CheckedReply n q K p e)
    (hd₀ : CheckedReply n q K p reply) (hc : CheckedReply n q K p auxReply) :
    let t := readRow q K n k w v vAux
    Growth R L x t α d e reply auxReply ∧
    (Stage.checked α d e).controlled R L x t ∧
    Checks.Bounded R L ⟨x.x,x.y,output reply t,t.a,t.b,auxOutput auxReply t⟩ :=
  gateGrowth (valid.mono f.subset) sub hr hl size gap hk (shortPassed passed) v vAux hx hy pl hα
    (checkedReply valid hr hl gap pl hd) (checkedReply valid hr hl gap pl he)
    (checkedReply valid hr hl gap pl hd₀) (checkedReply valid hr hl gap pl hc)

end Services

section Verification
open HybridCalls
variable {n h p : ℕ} {q : ℕ → ℕ} {f : Frozen n}
variable {R L α d e reply auxReply : ℤ} {x : Factors} {t : Tape}

/-- One entry of a possibly padded zero batch. The two preliminary
entries may be in different batches of the concatenated list. -/
def ZeroPassed (f : Frozen n) (q : ℕ → ℕ) (p h : ℕ) (z : ℤ) : Prop :=
  ∃ (msgs : Batch h) (i : Fin h) (veto : Bool),
    Agree q f.honest (msgs i) (fun _ => z) ∧
    (zero f q p msgs).answer veto = true

theorem zeroSmall (valid : Checks.Valid q f.honest) (hr : 1 ≤ R) (hl : 4 ≤ L)
    (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    {z : ℤ} (small : |z| ≤ R*L^31) (h : ZeroPassed f q p h z) :
    (z : ZMod p) = 0 := by
  obtain ⟨msgs,i,veto,shares,pass⟩ := h
  exact zeroCoordinate valid (centeredSmall (by omega) (by omega) gap small (by decide))
    shares pass

theorem serviceAuth (valid : Checks.Valid q f.honest) (hr : 1 ≤ R) (hl : 4 ≤ L)
    (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    (growth : Growth R L x t α d e reply auxReply)
    (left : ZeroPassed f q p h (sx α x t - d)) (right : ZeroPassed f q p h (sy x t - e)) :
    Authenticated p (.checked α d e) x t := by
  have a := zeroSmall valid hr hl gap growth.leftCheck left
  have b := zeroSmall valid hr hl gap growth.rightCheck right
  rw [Int.cast_sub,sub_eq_zero] at a b
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ p).mp a.symm,
    (ZMod.intCast_eq_intCast_iff _ _ p).mp b.symm⟩

/-- The last call may be made on a smaller roster. Its accepted
residual satisfies the same field identity used in the challenge proof. -/
theorem serviceResidual (valid : Checks.Valid q f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    (growth : Growth R L x t α d e reply auxReply)
    (auth : Authenticated p (.checked α d e) x t)
    (last : ZeroPassed f q p h (verification α d e reply auxReply t)) :
    ((auxOutput auxReply t : ZMod p) - t.a*t.b) -
      α*((output reply t : ZMod p) - x.x*x.y) = 0 := by
  obtain ⟨hd,he⟩ := auth
  have w := zeroSmall valid hr hl gap growth.last last
  have eq := residual (x.x : ZMod p) x.y (output reply t) t.a t.b (auxOutput auxReply t) α
  rw [← eq]
  unfold verification check at w
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul] at w
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr hd,(ZMod.intCast_eq_intCast_iff _ _ p).mpr he] at w
  simp only [sx,sy,Int.cast_sub,Int.cast_mul] at w
  exact w

end Verification

section Ratios
variable {n t s lam c p I G o κ μ d : ℕ} {ε : ℝ}

/-- The published B and R meet the arithmetic requirements of the
singleton estimates. This uses no asymptotic assumption on p. -/
theorem arithmeticScale (hn : 2 ≤ n) (hs : n ≤ s) (hp : 0 < p) (w t : ℕ) :
    let L := (2:ℤ)^budgetBits n p s
    let R := (2:ℤ)^(t*w)
    1 ≤ R ∧ 4 ≤ L ∧ (p:ℤ) ≤ L ∧ (2:ℤ)^s ≤ L ∧ (n:ℤ)^n ≤ L := by
  intro L R
  have h : 2 ≤ budgetBits n p s := by unfold budgetBits; omega
  have pn : n^n ≤ 2^budgetBits n p s :=
    (Nat.le_mul_of_pos_right _ hp).trans (powersFit n p s)
  have hl : 4 ≤ 2^budgetBits n p s :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h
  unfold L R
  exact ⟨one_le_pow₀ (by decide),by exact_mod_cast hl,by exact_mod_cast (bitsFit n p s).1,
    by exact_mod_cast (bitsFit n p s).2,by exact_mod_cast pn⟩

/-- An explicit version of the comparison in field elements. Assume
c ≤ κ ceil(log₂(n+1)), s+n ceil(log₂(n+1)) ≤ μ ceil(log₂ p),
and I + n o ≤ d G. The two parameters κ and μ and the input/output
ratio d occur in the constant, with no depth term. -/
theorem fieldUnits (hn : 0 < n) (he : 0 < ε) (ht : (t:ℝ) < (1/2-ε)*n)
    (ho : 1 ≤ o) (hlam : 0 < lam) (ls : lam ≤ s) (ns : n ≤ s)
    (hc : c ≤ κ*Nat.clog 2 (n+1))
    (hb : s + n*Nat.clog 2 (n+1) ≤ μ*Nat.clog 2 p)
    (io : I+n*o ≤ d*G) :
    let W := n * width ε n (budgetBits n p s) c
    ε * (traffic n t I (G+o) o s lam W : ℝ) ≤
      94*(1+2*(d:ℝ))*(257+(κ:ℝ))*(1+(μ:ℝ))*G*Nat.clog 2 p := by
  intro W
  have hcap : n*c ≤ κ*budgetBits n p s := by
    apply (Nat.mul_le_mul_left n hc).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold budgetBits; omega)
  have hbits : budgetBits n p s ≤ (1+μ)*Nat.clog 2 p := by
    rw [add_mul,one_mul]
    unfold budgetBits
    omega
  have hcount : I+(G+o)+n*o ≤ (1+2*d)*G := by
    have pos : o ≤ n*o := Nat.le_mul_of_pos_left _ hn
    rw [add_mul,one_mul,mul_assoc]
    omega
  have a : ((I+(G+o)+n*o:ℕ):ℝ) ≤ (1+2*(d:ℝ))*G := by exact_mod_cast hcount
  have b : (budgetBits n p s:ℝ) ≤ (1+(μ:ℝ))*Nat.clog 2 p := by exact_mod_cast hbits
  apply (hybridBits (I := I) (g := G+o) hn he ht ho hlam ls ns hcap).trans
  calc
    _ ≤ 94*((1+2*(d:ℝ))*G)*(257+(κ:ℝ))*((1+(μ:ℝ))*Nat.clog 2 p) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity))
        (by positivity)) b (by positivity) (by positivity)
    _ = _ := by ring

end Ratios

section Complete
open HybridCalls
variable {n : ℕ} {f : Frozen n} {q : ℕ → ℕ} {R L p z : ℤ} {a : ℕ}

theorem shortComplete (valid : Checks.Valid q f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    (ha : a < 128) (hz : |z| ≤ R*L^a) (owner : ℕ) {msg : Packet}
    (shares : Agree q f.honest msg (fun _ => z)) :
    (bounds f q owner (R*L^a) msg).answer false = true := by
  apply boundsPass.mpr
  rw [Checks.decodeUnique valid msg
    (centeredSmall (by omega) (by omega) gap hz ha) shares]
  exact ⟨(singleton _ _).mp (acceptsSmall hz),rfl⟩

theorem replyComplete (valid : Checks.Valid q f.honest)
    (hr : 1 ≤ R) (hl : 4 ≤ L) (gap : R*L^128 < (Checks.modulus q f.honest : ℤ))
    (hp : 0 < p) (odd : p % 2 = 1) (pl : p ≤ L)
    (king : ℕ) (d : ℤ) {msg : Packet}
    (shares : Agree q f.honest msg (fun _ => Masks.centered p d)) :
    (bounds f q king p msg).answer false = true := by
  have h := honestReply hp odd d
  have bd := unitScale hr (replySlack hl pl h).1
  apply boundsPass.mpr
  rw [Checks.decodeUnique valid msg
    (centeredSmall (by omega) (by omega) gap bd (by decide)) shares]
  exact ⟨(singleton _ _).mp h,rfl⟩

end Complete

/-- The general bit budget retains the n setup term even for an empty
output list. The coefficient cap c ≤ κ ceil(log₂(n+1)) is explicit. -/
theorem allOutputs {n t s lam c p I G o κ : ℕ} {ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (ht : (t:ℝ) < (1/2-ε)*n)
    (hlam : 0 < lam) (ls : lam ≤ s) (ns : n ≤ s)
    (hc : c ≤ κ*Nat.clog 2 (n+1)) :
    let N := 1+I+G+o
    let B := budgetBits n p s
    let W := n * width ε n B c
    ε * (traffic n t I (G+o) o s lam W : ℝ) ≤
      (94:ℝ)*(N+n+n*o : ℕ)*(257+(κ:ℝ))*B := by
  intro N B W
  have hcap : n*c ≤ κ*B := by
    apply (Nat.mul_le_mul_left n hc).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold B budgetBits; omega)
  have sb : s ≤ B := by unfold B budgetBits; omega
  have hB : 0 < B := hn.trans_le (ns.trans sb)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 2*t < n := by
    have u : 2*(t:ℝ) < n := by linarith [mul_pos he hn']
    exact_mod_cast u
  have lower := widthLower (c := c) hn hB he ht
  have upper := (widthRatio hn hB he ht (ns.trans sb) hcap).2
  have bits : traffic n t I (G+o) o s lam W ≤ 94*(N+n+n*o)*W := by
    apply (traffic_le ht' hlam ls lower.1 (sb.trans lower.2)).trans
    exact Nat.mul_le_mul_right _ (by unfold N; omega)
  have cast : (traffic n t I (G+o) o s lam W:ℝ) ≤ 94*(N+n+n*o : ℕ)*(W:ℝ) := by
    exact_mod_cast bits
  calc
    _ ≤ ε*(94*(N+n+n*o : ℕ)*(W:ℝ)) := mul_le_mul_of_nonneg_left cast he.le
    _ = 94*(N+n+n*o : ℕ)*(ε*(W:ℝ)) := by ring
    _ ≤ 94*(N+n+n*o : ℕ)*((257+(κ:ℝ))*B) :=
      mul_le_mul_of_nonneg_left upper.le (by positivity)
    _ = _ := by ring

end CRTActive.HybridCost
