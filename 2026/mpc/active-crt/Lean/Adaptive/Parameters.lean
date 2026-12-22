module

public import Adaptive.Gates
public import Adaptive.Checks
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Factorial

/-!
Quantitative estimates for the adaptive proof. The CRT estimates use the
specified ceiling for the residue width and powers of the supplied bases.
Small arithmetic is estimated over the integers. The replay estimate uses
the old checked bound and a displacement bound only, so it also applies
immediately before the first failed recheck.
-/
@[expose] public section
namespace CRTActive.Parameters
open Finset Checks Gates

section Width
variable {n t B c w p b s : ℕ} {ε : ℝ}

/-- The public bit width chosen in the protocol. -/
noncomputable def width (ε : ℝ) (n B c : ℕ) : ℕ :=
  ⌈(256*(B:ℝ)/n + c)/ε⌉₊

theorem widthGap (hn : 0 < n) (hB : 0 < B) (he : 0 < ε)
    (ht : (t:ℝ) < (1/2-ε)*n) :
    2*(t*width ε n B c)+128*B+n*c < n*width ε n B c := by
  let u := width ε n B c
  have h : 256*(B:ℝ)/n + c ≤ (u:ℝ)*ε :=
    (div_le_iff₀ he).mp (Nat.le_ceil _)
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have hw : 256*(B:ℝ)+(n:ℝ)*c ≤ (u:ℝ)*ε*n := by
    have h' := mul_le_mul_of_nonneg_right h np.le
    rw [add_mul, div_mul_cancel₀ _ np.ne', mul_comm (c:ℝ)] at h'
    exact h'
  have ts : 2*(t:ℝ)+2*ε*n ≤ n := by linarith
  have bound : 2*((t:ℝ)*u)+128*(B:ℝ)+(n:ℝ)*c < (n:ℝ)*u := by
    nlinarith [mul_le_mul_of_nonneg_right ts (Nat.cast_nonneg u)]
  exact_mod_cast bound

def primePower (β : ℕ → ℕ) (w i : ℕ) : ℕ := β i ^ Nat.log (β i) (2^w)

theorem primePower_bounds {β : ℕ → ℕ} {i : ℕ} (hb : 1 < β i) (hc : β i ≤ 2^c) :
    primePower β w i ≤ 2^w ∧ 2^w < primePower β w i * 2^c := by
  refine ⟨Nat.pow_log_le_self _ (by positivity), ?_⟩
  have h := Nat.lt_pow_succ_log_self hb (2^w)
  rw [pow_succ] at h
  exact h.trans_le (Nat.mul_le_mul_left _ hc)

theorem modulusBounds {β : ℕ → ℕ} {A : Finset ℕ}
    (hb : ∀ i ∈ A, 1 < β i ∧ β i ≤ 2^c) :
    modulus (primePower β w) A ≤ 2^(A.card*w) ∧
    2^(A.card*w) ≤ modulus (primePower β w) A * 2^(A.card*c) := by
  have hm (i : ℕ) (hi : i ∈ A) := primePower_bounds (w := w) (hb i hi).1 (hb i hi).2
  unfold modulus
  rw [mul_comm _ w, pow_mul, mul_comm _ c, pow_mul, ← prod_const, ← prod_const,
    ← prod_mul_distrib]
  exact ⟨prod_le_prod (fun i h => (hm i h).1), prod_le_prod (fun i h => (hm i h).2.le)⟩

theorem modulusLower {β : ℕ → ℕ} {A : Finset ℕ} {u : ℕ}
    (hb : ∀ i ∈ A, 1 < β i ∧ β i ≤ 2^c)
    (gap : u + A.card*c < A.card*w) :
    2^u < modulus (primePower β w) A := by
  apply Nat.lt_of_mul_lt_mul_right
  have h := (modulusBounds (w := w) hb).2
  exact lt_of_eq_of_lt (pow_add 2 u (A.card*c)).symm
    ((Nat.pow_lt_pow_right (by decide) gap).trans_le h)

/-- Simultaneous bounds for the corrupted product, the complementary
product and the product over all recipients. -/
theorem crtGap {β : ℕ → ℕ} {T : Finset ℕ}
    (hn : 0 < n) (hB : 0 < B) (he : 0 < ε) (ht : (t:ℝ) < (1/2-ε)*n)
    (hb : ∀ i ∈ range n, 1 < β i ∧ β i ≤ 2^c)
    (sub : T ⊆ range n) (size : T.card ≤ t) :
    let w := width ε n B c
    let q := primePower β w
    let R := 2^(t*w)
    let L := 2^B
    modulus q T ≤ R ∧ R*L^128 < modulus q (range n \ T) ∧
      R^2*L^128 < modulus q (range n) := by
  let w := width ε n B c
  have gap : 2*(t*w)+128*B+n*c < n*w := widthGap hn hB he ht
  have hh : (range n \ T).card = n - T.card := by
    rw [card_sdiff_of_subset sub, card_range]
  refine ⟨((modulusBounds (w := w) (fun i hi => hb i (sub hi))).1).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ size)), ?_, ?_⟩
  · rw [← pow_mul, ← pow_add]
    apply modulusLower (c := c) (fun i hi => hb i (mem_sdiff.mp hi).1)
    rw [hh, mul_comm B 128]
    have pa := Nat.mul_le_mul_right w (show n ≤ t+(n-T.card) by omega)
    have pc := Nat.mul_le_mul_right c (Nat.sub_le n T.card)
    rw [add_mul] at pa
    change t*w+128*B+(n-T.card)*c < (n-T.card)*w
    omega
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    apply modulusLower hb
    rw [card_range, mul_comm B 128, mul_comm _ 2]
    exact gap

def budgetBits (n p s : ℕ) := Nat.clog 2 p + s + n*Nat.clog 2 (n+1)

theorem powersFit (n p s : ℕ) : n^n * p ≤ 2^budgetBits n p s := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  calc
    _ ≤ (2^Nat.clog 2 (n+1))^n * 2^Nat.clog 2 p :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (Nat.le_pow_clog (by decide) p)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, mul_comm _ n]
      exact Nat.pow_le_pow_right (by decide) (by unfold budgetBits; omega)

theorem factorialFit (n p s : ℕ) : (n-1).factorial * p ≤ 2^budgetBits n p s :=
  (Nat.mul_le_mul_right _ ((Nat.factorial_le (Nat.sub_le n 1)).trans
    (Nat.factorial_le_pow n))).trans (powersFit n p s)

theorem rowFit {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1))
    (hp : 0 < p) (s : ℕ) : Masks.rowNorm m S ≤ (2:ℤ)^budgetBits (m+1) p s := by
  have hc : S.card ≤ m+1 := (card_le_card hs).trans_eq (card_range _)
  have h : S.card * (m+1)^(S.card-1) ≤ 2^budgetBits (m+1) p s := by
    calc
      _ ≤ (m+1)*(m+1)^m :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (m+1)^(m+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := (Nat.le_mul_of_pos_right _ hp).trans (powersFit _ _ _)
  unfold Masks.rowNorm
  exact_mod_cast h

theorem bitsFit (n p s : ℕ) :
    p ≤ 2^budgetBits n p s ∧ 2^s ≤ 2^budgetBits n p s :=
  ⟨(Nat.le_pow_clog (by decide : 1 < 2) p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold budgetBits; omega)),
   Nat.pow_le_pow_right (by decide) (by unfold budgetBits; omega)⟩

theorem scale {m P R : ℕ} (hp : 0 < p) (odd : p % 2 = 1) (hs : 1 ≤ s)
    (pos : 0 < P) (le : P ≤ R) :
    Gates.Scale p (P * (m.factorial:ℤ)) R ((2:ℤ)^budgetBits (m+1) p s) := by
  have h := factorialFit (m+1) p s
  rw [Nat.add_sub_cancel] at h
  have hL : 2 ≤ 2^budgetBits (m+1) p s :=
    (show 2^1 ≤ 2^s from Nat.pow_le_pow_right (by decide) hs).trans (bitsFit _ _ _).2
  have hR : 1 ≤ R := by omega
  have hO : (p:ℤ) % 2 = 1 := by omega
  refine ⟨by exact_mod_cast hp, hO, by positivity, by exact_mod_cast hR, by exact_mod_cast hL, ?_⟩
  rw [mul_assoc]
  exact_mod_cast Nat.mul_le_mul le h

end Width

section Coprime
variable {n p m w : ℕ} {β : ℕ → ℕ} {A : Finset ℕ}

theorem validPowers (prime : ∀ i ∈ A, (β i).Prime) (distinct : Set.InjOn β A) :
    Checks.Valid (primePower β w) A := by
  constructor
  · intro i hi
    exact pow_ne_zero _ (prime i hi).ne_zero
  · intro i hi j hj ne
    have co := (Nat.coprime_primes (prime i hi) (prime j hj)).mpr
      (fun eq => ne (distinct hi hj eq))
    exact co.pow _ _

theorem availableLift (hp : p.Prime) (larger : m < p)
    (prime : ∀ i ∈ A, (β i).Prime) (other : ∀ i ∈ A, p ≠ β i) :
    IsCoprime (p:ℤ) ((modulus (primePower β w) A:ℤ) * m.factorial) := by
  rw [← Int.natCast_mul, Nat.isCoprime_iff_coprime]
  apply Nat.Coprime.mul_right _ (hp.coprime_factorial_of_lt larger)
  exact Nat.coprime_prod_right_iff.mpr fun i hi =>
    ((Nat.coprime_primes hp (prime i hi)).mpr (other i hi)).pow_right _

end Coprime

section Small
variable {R L x y z : ℤ} {a b c : ℕ}

theorem grow (hr : 0 ≤ R) (hl : 2 ≤ L) (h : a ≤ b) :
    R*L^a ≤ R*L^b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) h) hr

theorem sumScale (hr : 0 ≤ R) (hl : 2 ≤ L) (ha : a < c) (hb : b < c) :
    R*L^a + R*L^b ≤ R*L^c := by
  calc
    _ ≤ R*L^(c-1) + R*L^(c-1) := add_le_add (grow hr hl (by omega)) (grow hr hl (by omega))
    _ ≤ R*L^(c-1+1) := by
      rw [← two_mul, pow_succ, ← mul_assoc R, mul_comm _ L]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ c)]

theorem addScale (hr : 0 ≤ R) (hl : 2 ≤ L) (hx : |x| ≤ R*L^a) (hy : |y| ≤ R*L^b)
    (ha : a < c) (hb : b < c) : |x+y| ≤ R*L^c :=
  (abs_add_le _ _).trans ((add_le_add hx hy).trans (sumScale hr hl ha hb))

theorem subScale (hr : 0 ≤ R) (hl : 2 ≤ L) (hx : |x| ≤ R*L^a) (hy : |y| ≤ R*L^b)
    (ha : a < c) (hb : b < c) : |x-y| ≤ R*L^c :=
  (abs_sub _ _).trans ((add_le_add hx hy).trans (sumScale hr hl ha hb))

theorem mulScale (hx : |x| ≤ L^a) (hy : |y| ≤ R*L^b) :
    |x*y| ≤ R*L^(a+b) := by
  rw [abs_mul, pow_add, ← mul_assoc R, mul_comm R, mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem unitScale (hr : 1 ≤ R) (hx : |x| ≤ L^a) : |x| ≤ R*L^a :=
  hx.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hx) hr)

theorem productScale (hx : |x| ≤ R*L^a) (hy : |y| ≤ R*L^b) :
    |x*y| ≤ R^2*L^(a+b) := by
  rw [abs_mul, pow_add, sq, mul_mul_mul_comm]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Local addition and subtraction are applied only to existing wires
and the result is reduced at the current gate. -/
theorem factors (hr : 1 ≤ R) (hl : 2 ≤ L) (hx : |x| ≤ R*L^16) (hy : |y| ≤ R*L^16) :
    |x+y| ≤ R*L^18 ∧ |x-y| ≤ R*L^18 :=
  ⟨addScale (by omega) hl hx hy (by decide) (by decide),
   subScale (by omega) hl hx hy (by decide) (by decide)⟩

/-- A checked reduction gives a fresh wire bound independent of the
depth of the preceding gate. -/
theorem wire (hr : 1 ≤ R) (hl : 2 ≤ L) (hx : |x| ≤ L^4) (hy : |y| ≤ R*L^15) :
    |x-y| ≤ R*L^16 :=
  subScale (by omega) hl (unitScale hr hx) hy (by decide) (by decide)

structure Growth (R L : ℤ) (v : Factors) (t : Tape) (α d e reply auxReply : ℤ) : Prop where
  main : |output reply t| ≤ R*L^16
  aux : |auxOutput auxReply t| ≤ R*L^25
  left : |sx α v t| ≤ R*L^25
  right : |sy v t| ≤ R*L^25
  leftCheck : |sx α v t - d| ≤ R*L^31
  rightCheck : |sy v t - e| ≤ R*L^31
  last : |verification α d e reply auxReply t| ≤ R*L^31

theorem growthTable (hr : 1 ≤ R) (hl : 2 ≤ L) {v : Factors} {t : Tape}
    {α d e reply auxReply : ℤ}
    (hx : |v.x| ≤ R*L^18) (hy : |v.y| ≤ R*L^18) (hu : |t.u| ≤ R*L^15)
    (ha : |t.a| ≤ R*L^24) (hb : |t.b| ≤ R*L^24) (haux : |t.uAux| ≤ R*L^24)
    (hα : |α| ≤ L) (hd : |d| ≤ L^4) (he : |e| ≤ L^4)
    (hrep : |reply| ≤ L^4) (hrep' : |auxReply| ≤ L^4) :
    Growth R L v t α d e reply auxReply := by
  have r : 0 ≤ R := by omega
  have aa : |α| ≤ L^1 := by simpa
  have hz : |output reply t| ≤ R*L^16 := wire hr hl hrep hu
  have hc : |auxOutput auxReply t| ≤ R*L^25 :=
    subScale r hl (unitScale hr hrep') haux (by decide) (by decide)
  have hleft : |sx α v t| ≤ R*L^25 :=
    subScale r hl (mulScale aa hx) ha (by decide) (by decide)
  have hright : |sy v t| ≤ R*L^25 := subScale r hl hy hb (by decide) (by decide)
  refine ⟨hz, hc, hleft, hright,
    subScale r hl hleft (unitScale hr hd) (by decide) (by decide),
    subScale r hl hright (unitScale hr he) (by decide) (by decide), ?_⟩
  have h₁ : |d*e + d*t.b| ≤ R*L^29 :=
    addScale r hl (mulScale hd (unitScale hr he)) (mulScale hd hb) (by decide) (by decide)
  have h₂ : |e*t.a + auxOutput auxReply t| ≤ R*L^29 :=
    addScale r hl (mulScale he ha) hc (by decide) (by decide)
  have h₃ : |(d*e + d*t.b) + (e*t.a + auxOutput auxReply t)| ≤ R*L^30 :=
    addScale r hl h₁ h₂ (by decide) (by decide)
  unfold verification check
  rw [add_assoc (d*e+d*t.b)]
  exact subScale r hl h₃ (mulScale aa hz) (by decide) (by decide)

theorem centeredSmall {Q : ℤ} (hr : 0 ≤ R) (hl : 2 ≤ L)
    (gap : R*L^128 < Q) (hx : |x| ≤ R*L^a) (ha : a < 128) : 2*|x| < Q := by
  rw [two_mul]
  exact ((add_le_add hx hx).trans (sumScale hr hl ha ha)).trans_lt gap

theorem replaySize (hr : 1 ≤ R) (hl : 2 ≤ L)
    (old : |x| ≤ R*L^a) (change : |y| ≤ R*L^b)
    (ha : a ≤ 31) (hb : b ≤ 9) : |x+y| ≤ R*L^40 :=
  addScale (by omega) hl old change (by omega) (by omega)

/-- This conclusion still holds if the new set's range check is about
to fail. It requires a checked bound only on the old set. -/
theorem replayBeforeRecheck {q : ℕ → ℕ} {H K : Finset ℕ}
    (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (gap : R*L^128 < (modulus q K : ℤ))
    {old new : ℕ → ℤ} {δ : ℤ}
    (size : |decode q H old| ≤ R*L^a) (change : |δ| ≤ R*L^b)
    (ha : a ≤ 31) (hb : b ≤ 9)
    (shift : ∀ i ∈ K, (new i : ZMod (q i)) = (old i : ZMod (q i)) + (δ : ZMod (q i))) :
    decode q K new = decode q H old + δ :=
  translatedShrink valid sub old new δ
    (centeredSmall (by omega) hl gap (replaySize hr hl size change ha hb) (by decide)) shift

theorem releaseSize (hr : 1 ≤ R) (hl : 2 ≤ L)
    (old : |x| ≤ R*L^16) (correction : |y| ≤ R*L) : |x+y| ≤ R*L^18 :=
  addScale (by omega) hl old (show |y| ≤ R*L^1 by simpa) (by decide) (by decide)

theorem releaseCorrect {n p : ℕ} {q : ℕ → ℕ} {H : Finset ℕ}
    (valid : Checks.Valid q (range n)) (sub : H ⊆ range n)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (gap : R*L^128 < (modulus q H : ℤ))
    (old : |x| ≤ R*L^16) (correction : |y| ≤ R*L)
    (msg : ℕ → ℤ) (accept : |decode q (range n) msg| ≤ R*L^18)
    (honest : ∀ i ∈ H, (msg i : ZMod (q i)) = (x : ZMod (q i)) + (y : ZMod (q i)))
    (answer : ZMod p) (program : (y : ZMod p) = answer - (x : ZMod p)) :
    (decode q (range n) msg : ZMod p) = answer := by
  have h : 2*(R*L^18) < (modulus q H : ℤ) := by
    rw [two_mul]
    exact (sumScale (by omega) hl (by decide : 18 < 128) (by decide)).trans_lt gap
  exact outputUnique valid sub msg h accept (releaseSize hr hl old correction) honest answer program

end Small

section Actual

/-- The hypotheses consumed by the field-zero and sacrifice proofs
follow from the chosen widths, threshold and distinct prime bases. -/
theorem checkParameters {n t s c p : ℕ} {ε : ℝ} {β : ℕ → ℕ} {T : Finset ℕ}
    (hn : 0 < n) (hs : n ≤ s) (hp : 2^s < p)
    (he : 0 < ε) (ht : (t:ℝ) < (1/2-ε)*n)
    (prime : ∀ i ∈ range n, (β i).Prime) (distinct : Set.InjOn β (range n))
    (size : ∀ i ∈ range n, β i ≤ 2^c)
    (sub : T ⊆ range n) (small : T.card ≤ t) :
    let B := budgetBits n p s
    let w := width ε n B c
    Checks.Parameters (primePower β w) (range n \ T) n (n-t) p s
      ((2:ℤ)^(t*w)) ((2:ℤ)^B) := by
  let B := budgetBits n p s
  let w := width ε n B c
  have hB : 0 < B := by unfold B budgetBits; omega
  have g := (crtGap hn hB he ht
    (fun i hi => ⟨(prime i hi).one_lt, size i hi⟩) sub small).2.1
  have l := bitsFit n p s
  have ns := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have np : n ≤ p := (ns.trans hp).le
  have nl : n ≤ 2^B := np.trans l.1
  have gl : n^n ≤ 2^B := (Nat.le_mul_of_pos_right _
    (show 0 < p from hn.trans_le np)).trans (powersFit n p s)
  have ll : 2^1 ≤ 2^B := Nat.pow_le_pow_right (by decide) (show 1 ≤ B from hB)
  have rr : 1 ≤ 2^(t*w) := Nat.one_le_pow _ _ (by decide)
  refine ⟨⟨by exact_mod_cast rr, by exact_mod_cast ll⟩,
    validPowers prime distinct, sdiff_subset, ?_, hn, np, hp.le,
    by exact_mod_cast l.2, by exact_mod_cast nl, by exact_mod_cast gl, ?_⟩
  · rw [card_sdiff_of_subset sub, card_range]
    omega
  · exact_mod_cast g

end Actual

section Honest
variable {R L p x y u w : ℤ} {n k s a : ℕ}

/-- The row sum of the rectangular evaluation matrix is at most n^n. -/
theorem momentBound {M : ℤ} {v : ℕ → ℤ} (hk : k < n)
    (small : ∀ i < n, |v i| ≤ M) :
    |Masks.moment (range n) v k| ≤ (n:ℤ)^n * M := by
  unfold Masks.moment
  apply le_trans (abs_sum_le_sum_abs _ _)
  have each (i : ℕ) (hi : i ∈ range n) : |(i:ℤ)^k * v i| ≤ (n:ℤ)^(n-1)*M := by
    have h := mem_range.mp hi
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (i:ℤ)^k by positivity)]
    apply mul_le_mul _ (small i h) (abs_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (show (i:ℤ) ≤ n by omega) _).trans
      (pow_le_pow_right₀ (by omega) (by omega))
  have hl := sum_le_card_nsmul _ _ _ each
  rw [card_range, nsmul_eq_mul, ← mul_assoc, mul_comm (n:ℤ), ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ n by omega)] at hl
  exact hl

theorem generated {v : ℕ → ℤ} (hk : k < n) (hr : 0 ≤ R) (hl : 2 ≤ L)
    (size : (n:ℤ)^n ≤ L) (small : ∀ i < n, |v i| ≤ R*L^a) :
    |Masks.moment (range n) v k| ≤ R*L^(a+1) := by
  apply (momentBound hk small).trans
  rw [pow_succ, ← mul_assoc R, mul_comm _ L]
  exact mul_le_mul_of_nonneg_right size (by positivity)

theorem sentMoment (A : Finset ℕ) (t : Masks.PairTape) (p : ℤ) (k : ℕ) :
    Masks.moment A (Masks.sent p t) k =
      Masks.moment A t.1 k + p*Masks.moment A t.2 k := by
  unfold Masks.moment Masks.sent
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem honestInput {ξ : ℤ} (hr : 1 ≤ R) (hl : 2 ≤ L)
    (hp : |p| ≤ L) (hx : |x| ≤ L) (hξ : |ξ| ≤ R*L^5) : |x+p*ξ| ≤ R*L^7 :=
  addScale (by omega) hl (unitScale hr (show |x| ≤ L^1 by simpa))
    (mulScale (show |p| ≤ L^1 by simpa) hξ) (by decide) (by decide)

/-- All private range checks use one fresh generated mask per row.
The prover only needs a bound on the coordinate sent by each dealer. -/
theorem honestPrivateRow {v pad : ℕ → ℤ} (hk : k < n)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (size : (n:ℤ)^n ≤ L) (len : (s:ℤ) ≤ L)
    (data : ∀ i < s, |v i| ≤ R*L^a) (draw : ∀ i < n, |pad i| ≤ R*L^(a+4))
    (seed : Finset ℕ) (i : ℕ) :
    |Masks.moment (range n) pad k + Masks.window s seed v i| ≤ R*L^(a+6) := by
  have h := Masks.padBound (by positivity) data seed i
  rw [Masks.padMove, abs_neg] at h
  have v' : |Masks.window s seed v i| ≤ R*L^(a+1) := by
    rw [pow_succ, ← mul_assoc R, mul_comm _ L]
    exact h.trans (mul_le_mul_of_nonneg_right len (by positivity))
  exact addScale (by omega) hl (generated hk (by omega) hl size draw) v' (by omega) (by omega)

theorem honestReductionRow {v : ℕ → ℤ} (hl : 2 ≤ L) (len : (s:ℤ) ≤ L)
    (data : ∀ i < s, |v i| ≤ L) (seed : Finset ℕ) (i : ℕ) :
    |Masks.window s seed v i| ≤ L^2 := by
  have h := Masks.padBound (by omega) data seed i
  rw [Masks.padMove, abs_neg] at h
  rw [sq]
  exact h.trans (mul_le_mul_of_nonneg_right len (by omega))

theorem transport {Q : ℤ} (hr : 1 ≤ R) (hl : 2 ≤ L) (hp : |p| ≤ L)
    (gap : R^2*L^128 < Q) (hx : |x| ≤ R*L^24) (hy : |y| ≤ R*L^24)
    (hu : |u| ≤ R*L^15) (hw : |w| ≤ R^2*L^65) :
    |u+p*w| ≤ R^2*L^67 ∧ |x*y| ≤ R^2*L^48 ∧ 2*|x*y+(u+p*w)| < Q := by
  have hu' : |u| ≤ R^2*L^15 := by
    rw [sq]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by omega) hr)
      (by positivity))
  have hv : |u+p*w| ≤ R^2*L^67 := addScale (by positivity) hl hu'
    (mulScale (show |p| ≤ L^1 by simpa) hw) (by decide) (by decide)
  have hxy : |x*y| ≤ R^2*L^48 := productScale hx hy
  have sum : |x*y+(u+p*w)| ≤ R^2*L^68 :=
    addScale (by positivity) hl hxy hv (by decide) (by decide)
  exact ⟨hv,hxy,centeredSmall (by positivity) hl gap sum (by decide)⟩

/-- Reconstruction from the honest residues cannot wrap. Subtracting
the low mask after the king centers the result gives the product modulo p. -/
theorem honestProduct {q : ℕ → ℕ} (valid : Checks.Valid q (range n))
    (hr : 1 ≤ R) (hl : 2 ≤ L) (hp : |p| ≤ L)
    (gap : R^2*L^128 < (modulus q (range n):ℤ))
    (size : (n:ℤ)^n ≤ L) (hk : k < n)
    (hx : |x| ≤ R*L^24) (hy : |y| ≤ R*L^24)
    (t : Masks.PairTape) (hu : ∀ i < n, |t.1 i| ≤ R*L^14)
    (hw : ∀ i < n, |t.2 i| ≤ R^2*L^64)
    (msg : ℕ → ℤ) (sends : ∀ i ∈ range n,
      (msg i : ZMod (q i)) = ((x*y + Masks.moment (range n) (Masks.sent p t) k:ℤ) : ZMod (q i))) :
    Masks.centered p (decode q (range n) msg) - Masks.moment (range n) t.1 k ≡ x*y [ZMOD p] := by
  have low := generated hk (by omega) hl size hu
  have high := generated hk (by positivity) hl size hw
  have h := (transport hr hl hp gap hx hy low high).2.2
  rw [sentMoment] at sends
  rw [decodeUnique valid msg h sends]
  apply ((Masks.centeredMod p _).sub_right _).trans
  rw [Int.modEq_iff_dvd]
  exact ⟨-Masks.moment (range n) t.2 k, by ring⟩

end Honest

section Radius
variable {R L M : ℤ} {a b : ℕ}

theorem radius (hr : 0 ≤ R) (hl : 2 ≤ L) (h : M ≤ R*L^a) (hab : a < b) :
    M ≤ (R*L^b)/L := by
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < L)).mpr
  apply (mul_le_mul_of_nonneg_right h (by omega : 0 ≤ L)).trans
  rw [mul_assoc, ← pow_succ]
  exact grow hr hl hab

theorem radiusNat {r B : ℕ} (hB : 1 ≤ B)
    (h : M ≤ (r:ℤ)*((2:ℤ)^B)^a) (hab : a < b) :
    M ≤ ((r*(2^B)^b / 2^B : ℕ) : ℤ) := by
  rw [Int.natCast_ediv, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Nat.cast_ofNat]
  exact radius (by positivity)
    (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hB)) h hab

theorem dealerRadii {u v : Dealers} {i : ℕ} (hr : 1 ≤ R) (hl : 2 ≤ L)
    (h : DealerBounds R L u v i) :
    |v.main.1 i - u.main.1 i| ≤ (R*L^5)/L ∧
    |v.main.2 i - u.main.2 i| ≤ (R^2*L^64)/L ∧
    |v.aux.1 i - u.aux.1 i| ≤ (R*L^14)/L ∧
    |v.aux.2 i - u.aux.2 i| ≤ (R^2*L^64)/L ∧
    |v.a i - u.a i| ≤ (R*L^14)/L ∧ |v.b i - u.b i| ≤ (R*L^14)/L :=
  ⟨radius (by omega) hl h.main (by decide), radius (by positivity) hl h.mainQuotient (by decide),
    radius (by omega) hl h.aux (by decide), radius (by positivity) hl h.auxQuotient (by decide),
    radius (by omega) hl h.a (by decide), radius (by omega) hl h.b (by decide)⟩

end Radius
section Offset
variable {q : ℕ → ℕ} {H K A S : Finset ℕ} {R L P z z' : ℤ} {a b d k m : ℕ}
    {old new other u v : ℕ → ℤ}

/-- A checked total and a small honest contribution force a unique
integer offset for the other dealers. No bound on their sent residues
or on their separately reconstructed contribution is assumed. -/
theorem fixedOffset (valid : Checks.Valid q H)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (gap : R*L^128 < (modulus q H : ℤ))
    (checked : |decode q H old| ≤ R*L^a) (honest : |z| ≤ R*L^b)
    (ha : a ≤ 31) (hb : b ≤ 31)
    (parts : ∀ i ∈ H, (old i : ZMod (q i)) = (z : ZMod (q i)) + (other i : ZMod (q i))) :
    decode q H old = z + decode q H other := by
  have bd : |decode q H old-z| ≤ R*L^32 :=
    subScale (by omega) hl checked honest (by omega) (by omega)
  have eq : decode q H other = decode q H old-z := by
    apply decodeUnique valid other
      (centeredSmall (by omega) hl gap bd (by decide))
    intro i hi
    rw [Int.cast_sub, decodeAt valid old hi, parts i hi]
    ring
  omega

/-- Both decompositions use exactly the original offset. In particular
the translated total needs no range bound on the incoming branch. The
case K = H is used by the inverse before any recheck. -/
theorem fixedOffsetReplay (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (gap : R*L^128 < (modulus q H : ℤ))
    (later : R*L^128 < (modulus q K : ℤ))
    (checked : |decode q H old| ≤ R*L^a) (honest : |z| ≤ R*L^b)
    (move : |z'-z| ≤ R*L^d) (ha : a ≤ 31) (hb : b ≤ 31) (hd : d ≤ 9)
    (parts : ∀ i ∈ H, (old i : ZMod (q i)) = (z : ZMod (q i)) + (other i : ZMod (q i)))
    (fixed : ∀ i ∈ K, (new i : ZMod (q i)) = (z' : ZMod (q i)) + (other i : ZMod (q i))) :
    decode q H old = z + decode q H other ∧
    decode q K other = decode q H other ∧
    decode q K new = z' + decode q H other := by
  have first := fixedOffset valid hr hl gap checked honest ha hb parts
  have bd : |decode q H other| ≤ R*L^32 := by
    rw [show decode q H other = decode q H old-z by omega]
    exact subScale (by omega) hl checked honest (by omega) (by omega)
  have shift (i : ℕ) (hi : i ∈ K) :
      (new i : ZMod (q i)) = (old i : ZMod (q i)) + ((z'-z:ℤ) : ZMod (q i)) := by
    rw [parts i (sub hi), fixed i hi, Int.cast_sub]
    ring
  refine ⟨first, shrink valid sub other (centeredSmall (by omega) hl later bd (by decide)), ?_⟩
  rw [replayBeforeRecheck valid sub hr hl later checked move ha hd shift, first]
  ring

/-- Restrict the honest moment to the dealers outside the old corrupt
set. The bound still follows from their independent draw radii. -/
theorem generatedSubset {n : ℕ} (sub : A ⊆ range n) (hk : k < n)
    (hr : 0 ≤ R) (hl : 2 ≤ L) (size : (n:ℤ)^n ≤ L)
    (small : ∀ i ∈ A, |u i| ≤ R*L^b) :
    |Masks.moment A u k| ≤ R*L^(b+1) := by
  let f (i : ℕ) := if i ∈ A then u i else 0
  have eq : Masks.moment A u k = Masks.moment (range n) f k := by
    unfold Masks.moment
    rw [← sum_subset sub (by intro i _ hi; simp [f, hi])]
    exact sum_congr rfl fun i hi => by simp [f, hi]
  rw [eq]
  apply generated hk hr hl size
  intro i _
  unfold f
  split
  · exact small i ‹i ∈ A›
  · rw [abs_zero]; positivity

/-- Specialization to the exact dealer solve. A is the fixed set of
unexposed dealers, S is its interpolation subset, and other is the
coordinate contribution already fixed in the old prefix. -/
theorem solvedOffsetReplay (valid : Checks.Valid q H) (sub : K ⊆ H)
    (hr : 1 ≤ R) (hl : 2 ≤ L) (gap : R*L^128 < (modulus q H : ℤ))
    (later : R*L^128 < (modulus q K : ℤ))
    (hs : S ⊆ range (m+1)) (hsa : S ⊆ A) (hA : A ⊆ range (m+1))
    (hk : k < S.card) (size : ((m:ℤ)+1)^(m+1) ≤ L)
    (multiple : Masks.multiple m S P v)
    (checked : |decode q H old| ≤ R*L^a) (draws : ∀ i ∈ A, |u i| ≤ R*L^b)
    (move : |v k| ≤ R*L^d) (ha : a ≤ 31) (hb : b ≤ 30) (hd : d ≤ 9)
    (parts : ∀ i ∈ H, (old i : ZMod (q i)) =
      (Masks.moment A u k : ZMod (q i)) + (other i : ZMod (q i)))
    (fixed : ∀ i ∈ K, (new i : ZMod (q i)) =
      (Masks.moment A (u + Masks.solve m S P v) k : ZMod (q i)) + (other i : ZMod (q i))) :
    decode q H old = Masks.moment A u k + decode q H other ∧
    decode q K other = decode q H other ∧
    decode q K new = Masks.moment A (u + Masks.solve m S P v) k + decode q H other := by
  have kn := hk.trans_le ((card_le_card hs).trans_eq (card_range _))
  have h := generatedSubset hA kn (show 0 ≤ R by omega) hl (by simpa using size) draws
  refine fixedOffsetReplay valid sub hr hl gap later checked h ?_ ha (by omega) hd parts fixed
  rw [Masks.singleExact hs hsa multiple u k hk, add_sub_cancel_left]
  exact move

end Offset
end CRTActive.Parameters
