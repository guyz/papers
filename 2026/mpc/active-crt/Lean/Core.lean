module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-!
# Integer interpolation and multiplication verification for CRT sharing

The evaluation points are numbered from zero. The coefficients of the
interpolating polynomials below form a scaled right inverse of the matrix
whose columns are the successive powers of the evaluation points.
-/
@[expose] public section
namespace CRTActive
open Finset Polynomial
noncomputable section

def denom (S : Finset ℕ) (i : ℕ) : ℤ :=
  ∏ j ∈ S.erase i, ((i : ℤ) - j)

theorem clears {m i : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1)) (hi : i ∈ S) :
    denom S i ∣ (m.factorial : ℤ) := by
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp (hs hi))
  unfold denom
  apply dvd_trans (prod_dvd_prod_of_subset _ _ _ (erase_subset_erase i hs))
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_prod, Int.natAbs_natCast]
  have split : (range (m+1)).erase i = range i ∪ Ico (i+1) (m+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  rw [split, prod_union (by
    rw [disjoint_left]
    intro j hj hj'
    have := mem_range.mp hj
    have := (mem_Ico.mp hj').1
    omega)]
  have left : ∏ j ∈ range i, ((i : ℤ) - j).natAbs = i.factorial := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun j => j + 1) i]
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    omega
  have right : ∏ j ∈ Ico (i+1) (m+1), ((i : ℤ) - j).natAbs = (m-i).factorial := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_add_right, ← prod_range_add_one_eq_factorial]
    apply prod_congr rfl
    intro j _
    omega
  rw [left, right]
  exact Nat.factorial_mul_factorial_dvd_factorial h

def basisZ (m : ℕ) (S : Finset ℕ) (i : ℕ) : ℤ[X] :=
  C ((m.factorial : ℤ) / denom S i) * ∏ j ∈ S.erase i, (X - C (j : ℤ))

theorem evalBasis {m i j : ℕ} {S : Finset ℕ}
    (hs : S ⊆ range (m+1)) (hi : i ∈ S) (hj : j ∈ S) :
    (basisZ m S i).eval (j : ℤ) = if i = j then (m.factorial : ℤ) else 0 := by
  simp only [basisZ, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  split
  · subst j
    exact Int.ediv_mul_cancel (clears hs hi)
  · rename_i h
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,hj⟩) (sub_self _), mul_zero]

theorem basisDegree {S : Finset ℕ} (m : ℕ) {i : ℕ} (hi : i ∈ S) :
    (basisZ m S i).natDegree < S.card := by
  refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi]
  have := card_pos.mpr ⟨i,hi⟩
  omega

theorem monomial {m k : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1)) (hk : k < S.card) :
    ∑ i ∈ S, C ((i : ℤ) ^ k) * basisZ m S i = C (m.factorial : ℤ) * X ^ k := by
  have inj : Set.InjOn (fun i : ℕ => (i : ℤ)) S :=
    fun _ _ _ _ h => Nat.cast_injective (R := ℤ) h
  apply eq_of_degrees_lt_of_eval_index_eq S inj
  · rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro i hi
    rw [mem_degreeLT]
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast lt_of_le_of_lt (natDegree_C_mul_le _ _) (basisDegree m hi)
  · apply lt_of_le_of_lt degree_le_natDegree
    have h := natDegree_C_mul_le (m.factorial : ℤ) ((X : ℤ[X]) ^ k)
    rw [natDegree_X_pow] at h
    exact_mod_cast h.trans_lt hk
  · intro j hj
    rw [eval_finsetSum, sum_eq_single_of_mem j hj]
    · simp only [eval_mul, eval_C, eval_X, eval_pow, evalBasis hs hj hj, ite_true, mul_comm]
    · intro i hi hij
      simp only [eval_mul, evalBasis hs hi hj, ite_eq_right hij, mul_zero]

theorem scaledInverse {m k : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1))
    (hk : k < S.card) (r : ℕ) :
    ∑ i ∈ S, (i : ℤ)^k * (basisZ m S i).coeff r =
    if r = k then (m.factorial : ℤ) else 0 := by
  have h := congrArg (fun f : ℤ[X] => f.coeff r) (monomial hs hk)
  simpa only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] using h

theorem liftVector {m k : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1))
    (hk : k < S.card) (P : ℤ) (v : ℕ → ℤ) :
    ∑ i ∈ S, (i : ℤ)^k * (P * ∑ r ∈ range S.card, (basisZ m S i).coeff r * v r) =
    P * m.factorial * v k := by
  simp_rw [← mul_assoc, mul_comm (_ ^ k : ℤ) P, mul_assoc P, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, scaledInverse hs hk]
  simp [ite_mul, hk]

theorem numeratorBound (m : ℕ) {S : Finset ℕ} (hs : S ⊆ range (m+1)) (r : ℕ) :
    |(∏ j ∈ S, (X - C (j : ℤ))).coeff r| ≤ ((m : ℤ)+1)^S.card := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | @insert i S hi ih =>
    have hS : S ⊆ range (m+1) := (subset_insert _ _).trans hs
    have him : (i : ℤ) ≤ m := by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (hs (mem_insert_self i S)))
    have hI : |(i : ℤ)| ≤ m := by simpa using him
    rw [prod_insert hi, mul_comm, card_insert_of_notMem hi, pow_succ, mul_add, mul_one]
    cases r with
    | zero =>
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub, abs_mul,
        abs_neg, ← coeff_zero_eq_eval_zero]
      exact le_trans (mul_le_mul (ih hS 0) hI (abs_nonneg _) (by positivity))
        (le_add_of_nonneg_right (by positivity))
    | succ r =>
      rw [coeff_mul_X_sub_C, add_comm _ (((m:ℤ)+1)^S.card)]
      apply le_trans (abs_sub _ _)
      rw [abs_mul]
      exact add_le_add (ih hS r) (mul_le_mul (ih hS (r+1)) hI (abs_nonneg _) (by positivity))

theorem coefficientBound {m i : ℕ} {S : Finset ℕ}
    (hs : S ⊆ range (m+1)) (hi : i ∈ S) (r : ℕ) :
    |(basisZ m S i).coeff r| ≤ (m.factorial : ℤ) * ((m : ℤ)+1)^(S.card-1) := by
  rw [basisZ, coeff_C_mul, abs_mul, ← card_erase_of_mem hi]
  apply mul_le_mul _ (numeratorBound _ ((erase_subset i S).trans hs) r) (abs_nonneg _)
    (by positivity)
  exact Int.le_of_dvd (by positivity) ((abs_dvd _ _).mpr ⟨_, (Int.ediv_mul_cancel (clears hs hi)).symm⟩)

/-- A prescribed shift in each of two mask vectors can be realized by
changing a dealer's small integer and its independent quotient. -/
theorem pairLift {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range (m+1))
    (p P : ℤ) (cop : IsCoprime p (P * m.factorial))
    (low high : ℕ → ℤ)
    (compatibleShifts : ∀ k < S.card, p ∣ P * m.factorial * high k - P * m.factorial * low k) :
    ∃ u w : ℕ → ℤ, (∀ i, P ∣ u i ∧ P ∣ u i + p * w i) ∧
      ∀ k < S.card, (∑ i ∈ S, (i : ℤ)^k * u i) = P * m.factorial * low k ∧
        (∑ i ∈ S, (i : ℤ)^k * (u i + p * w i)) = P * m.factorial * high k := by
  let solve := fun (v : ℕ → ℤ) (i : ℕ) =>
    P * ∑ r ∈ range S.card, (basisZ m S i).coeff r * v r
  have divisible (i : ℕ) : p ∣ solve high i - solve low i := by
    unfold solve
    rw [← mul_sub, ← sum_sub_distrib]
    apply dvd_mul_of_dvd_right
    apply dvd_sum
    intro r hr
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    apply cop.dvd_of_dvd_mul_left
    rw [mul_sub]
    exact compatibleShifts r (mem_range.mp hr)
  let w := fun i => (solve high i - solve low i) / p
  have eq (i : ℕ) : solve low i + p * w i = solve high i := by
    unfold w
    rw [mul_comm p, Int.ediv_mul_cancel (divisible i)]
    ring
  refine ⟨solve low, w, ?_, ?_⟩
  · intro i
    rw [eq]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro k hk
    simp_rw [eq]
    exact ⟨liftVector hs hk P low,liftVector hs hk P high⟩

/-- A shift and its reverse may depend on the tape. The inverse law is
required only on good source tapes. -/
theorem tapeComparison {Ω V : Type} [Fintype Ω] (good : Finset Ω)
    (sim real : Ω → V) (move undo : Ω → Ω)
    (recover : ∀ x ∈ good, undo (move x) = x)
    (same : ∀ x ∈ good, real (move x) = sim x)
    (test : V → Prop) [DecidablePred test] :
    let a := (univ.filter (fun x => test (sim x))).card
    let b := (univ.filter (fun x => test (real x))).card
    (a : ℤ) - b ≤ (Fintype.card Ω : ℤ) - good.card ∧
    (b : ℤ) - a ≤ (Fintype.card Ω : ℤ) - good.card := by
  have comparison (f : V → Prop) [DecidablePred f] :
      (good.filter (fun x => f (sim x))).card ≤ (univ.filter (fun x => f (real x))).card := by
    apply card_le_card_of_injOn move
    · intro x hx
      obtain ⟨hg,hf⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, by rwa [same x hg]⟩
    · intro x hx y hy he
      rw [← recover x (mem_filter.mp hx).1, ← recover y (mem_filter.mp hy).1, he]
  have pos := comparison test
  have neg := comparison (fun v => ¬test v)
  have goodSim : (good.filter (fun x => test (sim x))).card ≤
      (univ.filter (fun x => test (sim x))).card :=
    card_le_card (filter_subset_filter _ (subset_univ good))
  have badSim : (good.filter (fun x => ¬test (sim x))).card ≤
      (univ.filter (fun x => ¬test (sim x))).card :=
    card_le_card (filter_subset_filter _ (subset_univ good))
  have a1 := card_filter_add_card_filter_not (s := good) (fun x => test (sim x))
  have a2 := card_filter_add_card_filter_not (s := univ) (fun x => test (sim x))
  have a3 := card_filter_add_card_filter_not (s := univ) (fun x => test (real x))
  rw [card_univ] at a2 a3
  dsimp
  omega

section RangeTest

def term (x : ℕ → ℤ) (m i : ℕ) (c : Finset ℕ) (j : ℕ) : ℤ :=
  if i + (m-1-j) ∈ c then x j else 0

def passes (x : ℕ → ℤ) (m i : ℕ) (R Q B : ℤ) (c : Finset ℕ) : Prop :=
  ∃ v : ℤ, |v| ≤ B ∧ Q ∣ v - (R + ∑ j ∈ range m, term x m i c j)

theorem pivot {x : ℕ → ℤ} {m : ℕ} {B : ℤ} (hb : 0 ≤ B)
    (bad : ∃ k < m, 2^m * (2*B) < |x k|) :
    ∃ j < m, 2*B + ∑ k ∈ range j, |x k| < |x j| := by
  by_contra! no
  have bound (a : ℕ) (ha : a ≤ m) :
      2*B + ∑ k ∈ range a, |x k| ≤ 2^a * (2*B) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ, pow_succ]
      linarith [no a ha, ih (by omega)]
  obtain ⟨k,hk,h⟩ := bad
  have hle := single_le_sum (s := range m) (f := fun l => |x l|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr hk)
  linarith [bound m le_rfl]

theorem pivotBit {x : ℕ → ℤ} {m i j : ℕ} {R Q B : ℤ} {c d : Finset ℕ}
    (hj : j < m) (big : 2*B + ∑ k ∈ range j, |x k| < |x j|)
    (center : ∀ y : ℤ, Q ∣ y - x j → |x j| ≤ |y|)
    (hc : passes x m i R Q B c) (hd : passes x m i R Q B d)
    (early : ∀ k < i + (m-1-j), k ∈ c ↔ k ∈ d)
    (one : i + (m-1-j) ∈ c) (zero : i + (m-1-j) ∉ d) : False := by
  obtain ⟨v,hv,ev⟩ := hc
  obtain ⟨w,hw,ew⟩ := hd
  let f := fun k => term x m i c k - term x m i d k
  have eq : ∑ k ∈ range m, f k = (∑ k ∈ range j, f k) + x j := by
    conv_lhs => rw [show m = (j+1)+(m-(j+1)) by omega, sum_range_add, sum_range_succ]
    have high : ∑ k ∈ range (m-(j+1)), f (j+1+k) = 0 := by
      apply sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      simp only [f, term, early _ (show i + (m-1-(j+1+k)) < i + (m-1-j) by omega), sub_self]
    change _ + f j + _ = _
    rw [high, add_zero]
    simp [f, term, one, zero]
  have bound : |∑ k ∈ range j, f k| ≤ ∑ k ∈ range j, |x k| := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro k _
    unfold f term
    split <;> split <;> simp
  have main : Q ∣ (v-w-(∑ k ∈ range j, f k))-x j := by
    have u := dvd_sub ev ew
    have q : ∑ k ∈ range m, f k = (∑ k ∈ range m, term x m i c k) -
        ∑ k ∈ range m, term x m i d k := sum_sub_distrib _ _
    convert u using 1
    linarith [q,eq]
  have h := (center _ main).trans (abs_sub _ _)
  linarith [abs_sub v w]

theorem seedCount (L : ℕ) (hits : Finset (Finset ℕ)) (P : Finset ℕ)
    (hp : P ⊆ range L) (hh : ∀ c ∈ hits, c ⊆ range L)
    (forced : ∀ c ∈ hits, ∀ d ∈ hits, ∀ a ∈ P, (∀ k < a, k ∈ c ↔ k ∈ d) →
      a ∈ c → a ∉ d → False) :
    hits.card ≤ 2^(L-P.card) := by
  have s : ((range L) \ P).powerset.card = 2^(L-P.card) := by
    rw [card_powerset, card_sdiff_of_subset hp, card_range]
  rw [← s]
  apply card_le_card_of_injOn (fun c => c \ P)
  · intro c hc
    exact mem_powerset.mpr (sdiff_subset_sdiff (hh c hc) (by exact Subset.rfl))
  · intro c hc d hd e
    change c \ P = d \ P at e
    ext a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases ha : a ∈ P
      · exact ⟨fun h => Classical.byContradiction (forced c hc d hd a ha ih h),
          fun h => Classical.byContradiction (forced d hd c hc a ha (fun k hk => (ih k hk).symm) h)⟩
      · simpa [ha] using (show a ∈ c \ P ↔ a ∈ d \ P by rw [e])

/-- A uniform seed of length m+r-1 is identified with its set of one positions.
The prescribed rows may omit all checks assigned to corrupt recipients. -/
theorem windowSoundness {x : ℕ → ℤ} {m r : ℕ} {Q B : ℤ}
    (R : ℕ → ℤ) (rows : Finset ℕ) (hits : Finset (Finset ℕ))
    (hr : rows ⊆ range r) (hb : 0 ≤ B)
    (center : ∀ j < m, ∀ y : ℤ, Q ∣ y - x j → |x j| ≤ |y|)
    (bad : ∃ k < m, 2^m * (2*B) < |x k|)
    (hh : ∀ c ∈ hits, c ⊆ range (m+r-1))
    (accept : ∀ c ∈ hits, ∀ i ∈ rows, passes x m i (R i) Q B c) :
    hits.card ≤ 2^(m+r-1-rows.card) := by
  obtain ⟨j,hj,big⟩ := pivot hb bad
  let P := rows.image (fun i => i + (m-1-j))
  have hp : P ⊆ range (m+r-1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have := mem_range.mp (hr hi)
    exact mem_range.mpr (by omega)
  have hcard : P.card = rows.card :=
    card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  rw [← hcard]
  apply seedCount _ _ _ hp hh
  intro c hc d hd a ha early one zero
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact pivotBit hj big (center j hj) (accept c hc i hi) (accept d hd i hi) early one zero

end RangeTest

section Sacrifice
variable {R : Type*} [CommRing R]

def check (d e a b c z u : R) := d * e + d * b + e * a + c - u * z

theorem residual (x y z a b c u : R) :
    check (u*x-a) (y-b) a b c z u = (c-a*b) - u*(z-x*y) := by
  unfold check
  ring

theorem preserve (d e a b c z u dx dy dz : R) :
    check d e (a + u * dx) (b + dy) (c + (u * dz - d * dy - e * (u * dx))) (z + dz) u =
    check d e a b c z u := by
  unfold check
  ring

theorem compatible (x y a b u dx dy dz : R)
    (h : dz = (x+dx)*(y+dy) - x*y) :
    u*dz - (u*x-a)*dy - (y-b)*(u*dx) = (a+u*dx)*(b+dy)-a*b := by
  rw [h]
  ring

theorem uniqueChallenge [IsDomain R] (x y z a b c u v : R) (bad : z ≠ x*y)
    (hu : check (u*x-a) (y-b) a b c z u = 0)
    (hv : check (v*x-a) (y-b) a b c z v = 0) : u = v := by
  rw [residual, sub_eq_zero] at hu hv
  exact mul_right_cancel₀ (sub_ne_zero.mpr bad) (hu.symm.trans hv)
end Sacrifice

end
end CRTActive
