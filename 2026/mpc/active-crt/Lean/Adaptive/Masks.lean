module

public import Core
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Deterministic changes to CRT dealer tapes

An ordinary coordinate is an integer. The prime modulus is p, the product
of the exposed moduli is P, and the common multiple D is P times m!.
Translations act on unrestricted integers. Bounds on changes allow the
caller to restrict these inverses to the sampling intervals.
-/
@[expose] public section
namespace CRTActive.Masks
open Finset
noncomputable section

/-- Signed representative with a deterministic choice at the half point. -/
def centered (p x : ℤ) : ℤ := if 2 * (x % p) < p then x % p else x % p - p

theorem centeredMod (p x : ℤ) : centered p x ≡ x [ZMOD p] := by
  unfold centered
  change (if _ then _ else _) % p = x % p
  split <;> simp

theorem centeredBound {p : ℤ} (hp : 0 < p) (odd : p % 2 = 1) (x : ℤ) :
    2 * |centered p x| < p := by
  have h₁ := Int.emod_nonneg x hp.ne'
  have h₂ := Int.emod_lt_of_pos x hp
  unfold centered
  split <;> rw [abs_eq_max_neg] <;> omega

theorem smallEqual {q x y : ℤ} (hx : 2 * |x| < q) (hy : 2 * |y| < q)
    (he : x ≡ y [ZMOD q]) : x = y := by
  by_contra h
  have hd := Int.modEq_iff_dvd.mp he
  have hpos := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
  have := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd)
  have := abs_sub y x
  omega

theorem centeredNeg {p : ℤ} (hp : 0 < p) (odd : p % 2 = 1) (x : ℤ) :
    centered p (-x) = -centered p x := by
  apply smallEqual (centeredBound hp odd (-x))
  · rw [abs_neg]
    exact centeredBound hp odd x
  · exact (centeredMod p (-x)).trans (centeredMod p x).neg.symm

/-- The extended Euclidean algorithm supplies the inverse in the field. -/
def signedLift (p D a : ℤ) : ℤ := D * centered p (Int.gcdA D p * a)

theorem liftDvd (p D a : ℤ) : D ∣ signedLift p D a := dvd_mul_right _ _

theorem liftMod {p D : ℤ} (cop : IsCoprime p D) (a : ℤ) :
    signedLift p D a ≡ a [ZMOD p] := by
  have h : Int.gcd D p = 1 := by
    rw [Int.gcd_eq_natAbs]
    exact Nat.coprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mp cop.symm)
  have e := Int.gcd_eq_gcd_ab D p
  rw [h, Nat.cast_one] at e
  refine ((centeredMod p (Int.gcdA D p * a)).mul_left D).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨Int.gcdB D p * a, by nth_rw 1 [← mul_one a]; rw [e]; ring⟩

theorem liftNeg {p : ℤ} (hp : 0 < p) (odd : p % 2 = 1) (D a : ℤ) :
    signedLift p D (-a) = -signedLift p D a := by
  simp only [signedLift, mul_neg, centeredNeg hp odd]

theorem liftBound {p D : ℤ} (hp : 0 < p) (odd : p % 2 = 1) (hd : 0 < D) (a : ℤ) :
    2 * |signedLift p D a| < D * p := by
  rw [signedLift, abs_mul, abs_of_pos hd, mul_left_comm]
  exact mul_lt_mul_of_pos_left (centeredBound hp odd _) hd

/-- Translation of the dealer's quotient in x + pξ.
Here x and y are the actual integer representatives used by the dealers. -/
def translateInput (p D x y ξ : ℤ) : ℤ := ξ + (signedLift p D (y-x) - (y-x)) / p

theorem inputDvd {p D : ℤ} (cop : IsCoprime p D) (d : ℤ) :
    p ∣ signedLift p D d - d :=
  Int.modEq_iff_dvd.mp (liftMod cop d).symm

theorem inputExact {p D : ℤ} (cop : IsCoprime p D) (x y ξ : ℤ) :
    y + p * translateInput p D x y ξ = x + p * ξ + signedLift p D (y-x) := by
  rw [translateInput, mul_add, Int.mul_ediv_cancel' (inputDvd cop _)]
  ring

theorem inputInvisible {p D q : ℤ} (cop : IsCoprime p D) (hq : q ∣ D) (x y ξ : ℤ) :
    x + p * ξ ≡ y + p * translateInput p D x y ξ [ZMOD q] := by
  rw [inputExact cop, Int.modEq_iff_dvd, add_sub_cancel_left]
  exact hq.trans (liftDvd _ _ _)

theorem replayInput {p D : ℤ} (hp : 0 < p) (odd : p % 2 = 1) (cop : IsCoprime p D)
    (x y ξ : ℤ) :
    translateInput p D y x (translateInput p D x y ξ) = ξ := by
  apply mul_left_cancel₀ hp.ne'
  apply add_left_cancel (a := x)
  rw [inputExact cop, inputExact cop, show x-y = -(y-x) by ring, liftNeg hp odd]
  ring

theorem absQuotient (x d : ℤ) : |x / d| ≤ |x| := by
  have h : ((x/d).natAbs : ℤ) ≤ x.natAbs := by
    exact_mod_cast Int.natAbs_ediv_le_natAbs x d
  simpa only [Int.natCast_natAbs] using h

theorem inputBound {p D x y : ℤ} (hp : 0 < p) (odd : p % 2 = 1)
    (hd : 0 < D) (hx : 2 * |x| < p) (hy : 2 * |y| < p) (ξ : ℤ) :
    |translateInput p D x y ξ - ξ| ≤ D * p + p := by
  rw [translateInput, add_sub_cancel_left]
  apply le_trans (absQuotient _ _)
  have hs := abs_sub (signedLift p D (y-x)) (y-x)
  have ht := abs_sub y x
  have := abs_nonneg (signedLift p D (y-x))
  have := liftBound hp odd hd (y-x)
  omega

/-- Corrections programmed at release. The row product grows from D to D'
at a disclosure. The target y need not be the dummy output. -/
def terminalMove (p D D' y old new : ℤ) : ℤ :=
  signedLift p D (y-old) - signedLift p D' (y-new)

theorem terminalMod {p D D' : ℤ} (c : IsCoprime p D) (c' : IsCoprime p D')
    (y old new : ℤ) :
    terminalMove p D D' y old new ≡ new - old [ZMOD p] := by
  rw [terminalMove, show new-old = (y-old)-(y-new) by ring]
  exact (liftMod c _).sub (liftMod c' _)

theorem terminalDvd {D D' : ℤ} (hd : D ∣ D') (p y old new : ℤ) :
    D ∣ terminalMove p D D' y old new :=
  dvd_sub (liftDvd _ _ _) (hd.trans (liftDvd _ _ _))

theorem terminalVisible (p D D' y old new z : ℤ) :
    z + terminalMove p D D' y old new + signedLift p D' (y-new) =
      z + signedLift p D (y-old) := by
  unfold terminalMove
  ring

theorem terminalReverse (p D D' y old new : ℤ) :
    terminalMove p D' D y new old = -terminalMove p D D' y old new := by
  unfold terminalMove
  ring

theorem terminalBound {p D D' M : ℤ} (hp : 0 < p) (odd : p % 2 = 1)
    (hd : 0 < D) (hd' : 0 < D') (u : D*p ≤ M) (u' : D'*p ≤ M)
    (y old new : ℤ) :
    |terminalMove p D D' y old new| ≤ M := by
  unfold terminalMove
  have := liftBound hp odd hd (y-old)
  have := liftBound hp odd hd' (y-new)
  have := abs_sub (signedLift p D (y-old)) (signedLift p D' (y-new))
  omega

theorem terminalFinal {p y new D : ℤ} (hp : 0 < p) (odd : p % 2 = 1)
    (h : new ≡ y [ZMOD p]) :
    signedLift p D (y-new) = 0 := by
  have hs : p ∣ centered p (Int.gcdA D p * (y-new)) := by
    have hc := Int.modEq_iff_dvd.mp (centeredMod p (Int.gcdA D p * (y-new))).symm
    have hu := dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h) (Int.gcdA D p)
    simpa using dvd_add hc hu
  have hu := centeredBound hp odd (Int.gcdA D p * (y-new))
  unfold signedLift
  by_cases he : centered p (Int.gcdA D p * (y-new)) = 0
  · rw [he,mul_zero]
  · have := Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr hs)
    omega


/-- Row k of the rectangular Vandermonde matrix applied to all dealers A. -/
def moment (A : Finset ℕ) (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ A, (i : ℤ)^k * v i

def multiple (m : ℕ) (S : Finset ℕ) (P : ℤ) (v : ℕ → ℤ) : Prop :=
  ∀ k < S.card, P * m.factorial ∣ v k

/-- The selected dealers S implement the shift v. All others keep their tapes. -/
def solve (m : ℕ) (S : Finset ℕ) (P : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i ∈ S then
    P * ∑ r ∈ range S.card, (basisZ m S i).coeff r * (v r / (P * m.factorial))
  else 0

section Rows
variable {m : ℕ} {S A : Finset ℕ} {p P : ℤ} {v : ℕ → ℤ}

theorem solveOutside (h : i ∉ S) : solve m S P v i = 0 := by simp [solve, h]

theorem solveDvd (m : ℕ) (S : Finset ℕ) (P : ℤ) (v : ℕ → ℤ) (i : ℕ) :
    P ∣ solve m S P v i := by
  unfold solve
  split
  · exact dvd_mul_right _ _
  · exact dvd_zero _

theorem momentSolve (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (hv : multiple m S P v) (k : ℕ) (hk : k < S.card) :
    moment A (solve m S P v) k = v k := by
  unfold moment
  rw [← sum_subset ha (by intro i _ hi; rw [solveOutside hi, mul_zero])]
  refine Eq.trans ?_ ((liftVector hs hk P (fun j => v j / (P * m.factorial))).trans
    (Int.mul_ediv_cancel' (hv k hk)))
  exact sum_congr rfl (fun i hi => by simp [solve,hi])

theorem momentAdd (A : Finset ℕ) (x y : ℕ → ℤ) (k : ℕ) :
    moment A (x+y) k = moment A x k + moment A y k := by
  simp only [moment, Pi.add_apply, mul_add, sum_add_distrib]

theorem solveNeg (hv : multiple m S P v) :
    solve m S P (-v) = -solve m S P v := by
  funext i
  simp only [solve, Pi.neg_apply]
  split
  · rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl (fun j hj => by
      rw [Int.neg_ediv_of_dvd (hv j (mem_range.mp hj)), mul_neg])
  · exact neg_zero.symm

theorem replaySingle (hv : multiple m S P v) (x : ℕ → ℤ) :
    x + solve m S P v + solve m S P (-v) = x := by
  rw [solveNeg hv, add_neg_cancel_right]

theorem singleExact (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (hv : multiple m S P v) (x : ℕ → ℤ) (k : ℕ) (hk : k < S.card) :
    moment A (x + solve m S P v) k = moment A x k + v k := by
  rw [momentAdd, momentSolve hs ha hv k hk]

/-- The factorial from the basis bound cancels the denominator in the lift. -/
theorem solveBound {M : ℤ} (hs : S ⊆ range (m+1))
    (hv : multiple m S P v) (hm : 0 ≤ M) (b : ∀ k < S.card, |v k| ≤ M) (i : ℕ) :
    |solve m S P v i| ≤ S.card * (((m : ℤ)+1)^(S.card-1) * M) := by
  by_cases hi : i ∈ S
  · rw [solve, ite_eq_left hi, Finset.mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    have u (r : ℕ) (hr : r ∈ range S.card) :
        |P * ((basisZ m S i).coeff r * (v r / (P * m.factorial)))| ≤
          ((m : ℤ)+1)^(S.card-1) * M := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |P| * (m.factorial * ((m : ℤ)+1)^(S.card-1) * |v r / (P * m.factorial)|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (coefficientBound hs hi r) (abs_nonneg _)) (abs_nonneg _)
        _ = ((m : ℤ)+1)^(S.card-1) * |P * m.factorial * (v r / (P * m.factorial))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m.factorial : (0 : ℤ) ≤ m.factorial)]
          ring
        _ ≤ _ := by
          rw [Int.mul_ediv_cancel' (hv r (mem_range.mp hr))]
          exact mul_le_mul_of_nonneg_left (b r (mem_range.mp hr)) (by positivity)
    simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ u
  · rw [solveOutside hi, abs_zero]
    positivity


variable {lo hi : ℕ → ℤ}

/-- Conditions imposed on the two target row shifts. -/
structure Feasible (m : ℕ) (S : Finset ℕ) (p P : ℤ) (lo hi : ℕ → ℤ) : Prop where
  low : multiple m S P lo
  high : multiple m S P hi
  congr : ∀ k < S.card, lo k ≡ hi k [ZMOD p]

theorem quotientDvd (cop : IsCoprime p (P * m.factorial))
    (h : Feasible m S p P lo hi) (i : ℕ) :
    p ∣ solve m S P hi i - solve m S P lo i := by
  unfold solve
  split
  · rw [← mul_sub, ← sum_sub_distrib]
    apply dvd_mul_of_dvd_right
    apply dvd_sum
    intro r hr
    have hr' := mem_range.mp hr
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    apply cop.dvd_of_dvd_mul_left
    rw [mul_sub, Int.mul_ediv_cancel' (h.high r hr'), Int.mul_ediv_cancel' (h.low r hr')]
    exact (h.congr r hr').dvd
  · simp

abbrev PairTape := (ℕ → ℤ) × (ℕ → ℤ)

/-- The sent high integer is the low one plus p times the dealer's quotient. -/
def sent (p : ℤ) (t : PairTape) : ℕ → ℤ := fun i => t.1 i + p * t.2 i

def translatePair (m : ℕ) (S : Finset ℕ) (p P : ℤ) (lo hi : ℕ → ℤ)
    (t : PairTape) : PairTape :=
  (t.1 + solve m S P lo, t.2 + fun i => (solve m S P hi i - solve m S P lo i) / p)

theorem pairOutside (t : PairTape) (h : i ∉ S) :
    (translatePair m S p P lo hi t).1 i = t.1 i ∧
      (translatePair m S p P lo hi t).2 i = t.2 i := by
  simp [translatePair,solveOutside h]

theorem pairSent (cop : IsCoprime p (P * m.factorial))
    (h : Feasible m S p P lo hi) (t : PairTape) :
    sent p (translatePair m S p P lo hi t) = sent p t + solve m S P hi := by
  funext i
  simp only [sent, translatePair, Pi.add_apply, mul_add,
    Int.mul_ediv_cancel' (quotientDvd cop h i)]
  ring

theorem singleInvisible {q : ℤ} (hq : q ∣ P) (x : ℕ → ℤ) (i : ℕ) :
    x i ≡ (x + solve m S P v) i [ZMOD q] := by
  rw [Int.modEq_iff_dvd, Pi.add_apply, add_sub_cancel_left]
  exact hq.trans (solveDvd _ _ _ _ _)

theorem pairInvisible {q : ℤ} (hq : q ∣ P) (cop : IsCoprime p (P * m.factorial))
    (h : Feasible m S p P lo hi) (t : PairTape) (i : ℕ) :
    t.1 i ≡ (translatePair m S p P lo hi t).1 i [ZMOD q] ∧
      sent p t i ≡ sent p (translatePair m S p P lo hi t) i [ZMOD q] := by
  rw [pairSent cop h]
  exact ⟨singleInvisible hq _ _, singleInvisible hq _ _⟩

theorem pairExact (hs : S ⊆ range (m+1)) (ha : S ⊆ A)
    (cop : IsCoprime p (P * m.factorial)) (h : Feasible m S p P lo hi)
    (t : PairTape) (k : ℕ) (hk : k < S.card) :
    moment A (translatePair m S p P lo hi t).1 k = moment A t.1 k + lo k ∧
      moment A (sent p (translatePair m S p P lo hi t)) k = moment A (sent p t) k + hi k := by
  rw [pairSent cop h]
  exact ⟨singleExact hs ha h.low _ k hk, singleExact hs ha h.high _ k hk⟩

theorem replayPair (cop : IsCoprime p (P * m.factorial))
    (h : Feasible m S p P lo hi) (t : PairTape) :
    translatePair m S p P (-lo) (-hi) (translatePair m S p P lo hi t) = t := by
  apply Prod.ext
  · exact replaySingle h.low t.1
  · funext i
    simp only [translatePair, Pi.add_apply, solveNeg h.high, solveNeg h.low, Pi.neg_apply]
    rw [show -solve m S P hi i - -solve m S P lo i =
      -(solve m S P hi i - solve m S P lo i) by ring, Int.neg_ediv_of_dvd (quotientDvd cop h i)]
    ring

def rowNorm (m : ℕ) (S : Finset ℕ) : ℤ := S.card * ((m : ℤ)+1)^(S.card-1)

theorem pairBound {M N : ℤ} (hs : S ⊆ range (m+1))
    (h : Feasible m S p P lo hi) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (b : ∀ k < S.card, |lo k| ≤ M) (c : ∀ k < S.card, |hi k| ≤ N)
    (t : PairTape) (i : ℕ) :
    |(translatePair m S p P lo hi t).1 i - t.1 i| ≤ rowNorm m S * M ∧
      |(translatePair m S p P lo hi t).2 i - t.2 i| ≤ rowNorm m S * (N+M) := by
  simp only [translatePair, Pi.add_apply, add_sub_cancel_left, rowNorm, mul_add _ N, mul_assoc]
  have hl := solveBound hs h.low hm b i
  exact ⟨hl, (absQuotient _ _).trans ((abs_sub _ _).trans
    (add_le_add (solveBound hs h.high hn c i) hl))⟩

end Rows


/-- A batch labels every row by its source coordinate, or leaves it unused. -/
def batch {ι : Type} (label : ℕ → Option ι) (f : ι → ℤ) (k : ℕ) : ℤ :=
  ((label k).map f).getD 0

section Batch
variable {ι : Type} {m : ℕ} {S : Finset ℕ} {P : ℤ} {f : ι → ℤ}

theorem batchNeg (label : ℕ → Option ι) (f : ι → ℤ) :
    batch label (-f) = -batch label f := by
  funext k
  cases h : label k <;> simp [batch,h]

theorem batchBound {M : ℤ} (hm : 0 ≤ M) (b : ∀ i, |f i| ≤ M) (label : ℕ → Option ι)
    (k : ℕ) : |batch label f k| ≤ M := by
  cases h : label k <;> simp [batch,h,hm,b]

theorem batchMultiple (d : ∀ i, P * m.factorial ∣ f i) (label : ℕ → Option ι) :
    multiple m S P (batch label f) := by
  intro k _
  cases h : label k <;> simp [batch,h,d]

theorem batchFeasible {p : ℤ} {g : ι → ℤ}
    (d : ∀ i, P * m.factorial ∣ f i) (e : ∀ i, P * m.factorial ∣ g i)
    (c : ∀ i, f i ≡ g i [ZMOD p]) (label : ℕ → Option ι) :
    Feasible m S p P (batch label f) (batch label g) := by
  refine ⟨batchMultiple d label, batchMultiple e label, ?_⟩
  intro k _
  cases h : label k <;> simp [batch,h,c]

end Batch

/-- Each opened row of a private range test uses the very same bit window
as the soundness lemma in Core. A block need not fill its last row group. -/
def window (b : ℕ) (c : Finset ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range b, term x b i c j

def padMove (b : ℕ) (c : Finset ℕ) (dx : ℕ → ℤ) (i : ℕ) : ℤ := -window b c dx i

theorem windowAdd (b : ℕ) (c : Finset ℕ) (x dx : ℕ → ℤ) (i : ℕ) :
    window b c (x + dx) i = window b c x i + window b c dx i := by
  unfold window
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold term
  split <;> simp

theorem padReverse (b : ℕ) (c : Finset ℕ) (dx : ℕ → ℤ) :
    padMove b c (-dx) = -padMove b c dx := by
  funext i
  simp [padMove,window,term,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem padDvd {D : ℤ} {b : ℕ} {dx : ℕ → ℤ} (d : ∀ j < b, D ∣ dx j)
    (c : Finset ℕ) (i : ℕ) : D ∣ padMove b c dx i := by
  rw [padMove, dvd_neg]
  apply dvd_sum
  intro j hj
  unfold term
  split
  · exact d j (mem_range.mp hj)
  · exact dvd_zero _

theorem padBound {M : ℤ} {b : ℕ} {dx : ℕ → ℤ}
    (hm : 0 ≤ M) (h : ∀ j < b, |dx j| ≤ M)
    (c : Finset ℕ) (i : ℕ) : |padMove b c dx i| ≤ b * M := by
  rw [padMove, abs_neg, window]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have u (j : ℕ) (hj : j ∈ range b) : |term dx b i c j| ≤ M := by
    unfold term
    split
    · exact h j (mem_range.mp hj)
    · simpa using hm
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ u

theorem padVisible {m b : ℕ} {S A : Finset ℕ} {P : ℤ} {dx : ℕ → ℤ}
    (hs : S ⊆ range (m+1)) (ha : S ⊆ A) (d : ∀ j < b, P * m.factorial ∣ dx j)
    (c : Finset ℕ) (label : ℕ → Option ℕ) (x z : ℕ → ℤ) (i k : ℕ)
    (hk : k < S.card) (row : label k = some i) :
    moment A (z + solve m S P (batch label (padMove b c dx))) k + window b c (x+dx) i =
    moment A z k + window b c x i := by
  rw [singleExact hs ha (batchMultiple (padDvd d c) label) z k hk,windowAdd]
  simp [batch,row,padMove]
  ring

theorem replayPad {m b : ℕ} {S : Finset ℕ} {P : ℤ} {dx : ℕ → ℤ}
    (d : ∀ j < b, P * m.factorial ∣ dx j)
    (c : Finset ℕ) (label : ℕ → Option ℕ) (z : ℕ → ℤ) :
    z + solve m S P (batch label (padMove b c dx)) +
      solve m S P (batch label (padMove b c (-dx))) = z := by
  rw [padReverse, batchNeg]
  exact replaySingle (batchMultiple (padDvd d c) label) _

end
end CRTActive.Masks
