module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Tactic.Ring

/-!
Public challenges for a fixed potential corrupt set.

Freeze the other tapes and retain the fresh polynomials of one honest
dealer. The extra contribution at each honest decoding point can depend
arbitrarily on the other tapes and this dealer's evaluations at all the
potentially corrupted points. This allows coordination across blocks and
rushing during the private phase. Only after the private phase may the
adversary observe the honest aggregate broadcasts. The candidate seed is
uniform in each fiber of the private observations. Any later veto is
allowed, so acceptance is a separate predicate.
-/
@[expose] public section
namespace CRTActive.Coin

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev Batch (K : Type) (r h : ℕ) := Fin r → Vec K h
abbrev Tape (R K : Type) (r h : ℕ) := R × Batch K r h

variable {K R : Type} {t d h r k l : ℕ}

section Polynomial
variable [Field K]

/-- Coefficients are indexed from the constant term upwards. -/
def evalAt (x : Vec K t) (c : Vec K h) : Vec K t :=
  fun i => ∑ j : Fin h, x i ^ j.val * c j

theorem evalAt_add (x : Vec K t) (c c' : Vec K h) :
    evalAt x (c + c') = evalAt x c + evalAt x c' := by
  funext i
  simp only [evalAt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem evalAt_injective (x : Vec K h) (hx : Function.Injective x) :
    Function.Injective (evalAt (h := h) x) := by
  have det : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr det
  intro c c' hh
  apply Matrix.mulVec_injective_of_isUnit hu
  funext i
  simpa only [evalAt, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using congrFun hh i

def low (d : ℕ) {t : ℕ} (c : Vec K (d+t)) : Vec K d :=
  fun i => c (Fin.castAdd t i)

def high (d : ℕ) {t : ℕ} (c : Vec K (d+t)) : Vec K t :=
  fun i => c (Fin.natAdd d i)

theorem evalAt_split (x : Vec K t) (c : Vec K (d+t)) (i : Fin t) :
    evalAt x c i = evalAt x (low d c) i + (x i)^d * evalAt x (high d c) i := by
  unfold evalAt
  rw [Fin.sum_univ_add]
  simp only [low, high, Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_assoc, Finset.mul_sum]

/-- At nonzero points the last t columns of evaluation are an invertible
diagonal matrix times a square Vandermonde matrix. -/
theorem low_leak_unique (x : Vec K t) (hx : Function.Injective x)
    (nz : ∀ i, x i ≠ 0) {c c' : Vec K (d+t)} (hl : low d c = low d c')
    (he : evalAt x c = evalAt x c') : c = c' := by
  have hhi : high d c = high d c' := by
    apply evalAt_injective x hx
    funext i
    have h := congrFun he i
    rw [evalAt_split, evalAt_split, hl] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (nz i)) (add_left_cancel h)
  funext i
  exact Fin.addCases (m := d) (n := t) (motive := fun j => c j = c' j)
    (fun j => congrFun hl j) (fun j => congrFun hhi j) i

variable [Fintype K]

noncomputable def evalEquiv (x : Vec K h) (hx : Function.Injective x) :
    Vec K h ≃ Vec K h :=
  Equiv.ofBijective (evalAt x)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨evalAt_injective x hx, rfl⟩)

theorem decode_add (x : Vec K h) (hx : Function.Injective x) (c rest : Vec K h) :
    (evalEquiv x hx).symm (evalAt x c + rest) = c + (evalEquiv x hx).symm rest := by
  apply (evalEquiv x hx).injective
  rw [Equiv.apply_symm_apply]
  change _ = evalAt x _
  rw [evalAt_add]
  exact congrArg (evalAt x c + ·) ((evalEquiv x hx).apply_symm_apply rest).symm

end Polynomial

section Candidate
variable [Field K] [Fintype K] (x : Vec K t) (hx : Function.Injective x)
  (nz : ∀ i, x i ≠ 0) (y : Vec K (d+t)) (hy : Function.Injective y)
  (other : Tape R K r t → Batch K r (d+t))

/-- Private observations may include padded evaluations if fewer than
t parties are exposed. The other tapes include the previous history. -/
def side (ω : Tape R K r (d+t)) : Tape R K r t :=
  (ω.1, fun j => evalAt x (ω.2 j))

def aggregate (ω : Tape R K r (d+t)) : Batch K r (d+t) :=
  fun j => evalAt y (ω.2 j) + other (side x ω) j

noncomputable def candidate (ω : Tape R K r (d+t)) : Batch K r d :=
  fun j => low d ((evalEquiv y hy).symm (aggregate x y other ω j))

theorem candidate_eq (ω : Tape R K r (d+t)) (j : Fin r) :
    candidate x y hy other ω j =
      low d (ω.2 j) + low d ((evalEquiv y hy).symm (other (side x ω) j)) := by
  unfold candidate aggregate
  rw [decode_add]
  rfl

include hx nz in
theorem side_candidate_injective :
    Function.Injective (fun ω : Tape R K r (d+t) => (side x ω, candidate x y hy other ω)) := by
  intro ω ω' e
  obtain ⟨hs, hc⟩ := Prod.mk.inj e
  apply Prod.ext
  · have e₀ := congrArg Prod.fst hs
    exact e₀
  funext j
  apply low_leak_unique x hx nz _ (congrFun (congrArg Prod.snd hs) j)
  have u := congrFun hc j
  rw [candidate_eq, candidate_eq, hs] at u
  exact add_right_cancel u

/-- A bijection separates the observed data from the uniformly distributed
coefficients. The shift depends on the entire private observation. -/
noncomputable def rawSplit [Fintype R] :
    Tape R K r (d+t) ≃ Tape R K r t × Batch K r d := by
  refine Equiv.ofBijective (fun ω => (side x ω, candidate x y hy other ω)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨side_candidate_injective x hx nz y hy other, ?_⟩
  simp only [Tape, Batch, Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_add, mul_pow]
  ring

/-- Any accepted word must match the broadcasts at the selected honest
points. Broadcasts at other points need not have been fixed in advance. -/
theorem acceptedCandidate (ω : Tape R K r (d+t)) (decoded : Batch K r (d+t))
    (matchesHonest : ∀ j, evalAt y (decoded j) = aggregate x y other ω j) :
    (fun j => low d (decoded j)) = candidate x y hy other ω := by
  funext j
  unfold candidate
  rw [← matchesHonest]
  exact congrArg (low d) ((evalEquiv y hy).symm_apply_apply (decoded j)).symm

end Candidate

section Bits

abbrev Bits (k : ℕ) := Fin k → Bool

noncomputable def binaryEncoding [Fintype K] (card : Fintype.card K = 2^l) :
    K ≃ Bits l :=
  Fintype.equivOfCardEq (by simp [Bits, card])

/-- A block is flattened in the order of its rows, using the same
encoding of field elements in all blocks. -/
def flatten (a b : ℕ) (S : Type) : (Fin a → Fin b → S) ≃ (Fin (a*b) → S) :=
  (Equiv.curry (Fin a) (Fin b) S).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl S))

def pack (r d : ℕ) (encode : K ≃ Bits l) : Batch K r d ≃ Bits (r*(d*l)) :=
  (Equiv.arrowCongr (Equiv.refl (Fin r))
    ((Equiv.arrowCongr (Equiv.refl (Fin d)) encode).trans
      (flatten d l Bool))).trans (flatten r (d*l) Bool)

/-- Retain the discarded suffix as part of the side information. -/
def cut {m : ℕ} (hk : k ≤ m) : Bits m ≃ Bits (m-k) × Bits k :=
  (Equiv.arrowCongr
    ((finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm)
    (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin (m-k)) Bool).trans (Equiv.prodComm _ _))

theorem cut_prefix {m : ℕ} (hk : k ≤ m) (bits : Bits m) (i : Fin k) :
    (cut hk bits).2 i = bits (i.castLE hk) := by
  change bits _ = _
  apply congrArg bits
  apply Fin.ext
  rfl

theorem enoughBlocks (k : ℕ) (hd : 0 < d) (hl : 0 < l) :
    k ≤ (k ⌈/⌉ (d*l)) * (d*l) := by
  rw [mul_comm]
  exact (ceilDiv_le_iff_le_mul (Nat.mul_pos hd hl)).mp le_rfl

theorem enoughBlocksActual {n t : ℕ} (hn : 2*t < n) (k : ℕ) :
    k ≤ (k ⌈/⌉ ((n-2*t)*Nat.clog 2 (n+1))) * ((n-2*t)*Nat.clog 2 (n+1)) :=
  enoughBlocks k (by omega) (Nat.clog_pos (by decide) (by omega))

/-- There are enough distinct nonzero points for all recipients. -/
theorem pointsExist {n : ℕ} [Field K] [Fintype K]
    (hK : Fintype.card K = 2^Nat.clog 2 (n+1)) :
    ∃ x : Vec K n, Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  classical
  have hc : Fintype.card (Fin n) ≤ Fintype.card {a : K // a ≠ 0} := by
    rw [Fintype.card_subtype_compl (fun a : K => a = 0)]
    have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    simp only [Fintype.card_fin, hK, Fintype.card_unique]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h), fun i => (e i).2⟩

end Bits

section Challenge
variable [Field K] [Fintype K] [Fintype R] (x : Vec K t) (hx : Function.Injective x)
  (nz : ∀ i, x i ≠ 0) (y : Vec K (d+t)) (hy : Function.Injective y)
  (other : Tape R K r t → Batch K r (d+t)) (encode : K ≃ Bits l)
  (hk : k ≤ r*(d*l))

/-- On uniform tapes the seed is uniform independently of the previous
history, private observations and the unused suffix of the encoding. -/
noncomputable def challengeSplit :
    Tape R K r (d+t) ≃ (Tape R K r t × Bits (r*(d*l)-k)) × Bits k :=
  ((rawSplit x hx nz y hy other).trans
    (Equiv.prodCongr (Equiv.refl _) ((pack r d encode).trans (cut hk)))).trans
      (Equiv.prodAssoc _ _ _).symm

theorem splitView (ω : Tape R K r (d+t)) :
    (challengeSplit x hx nz y hy other encode hk ω).1.1 = side x ω := rfl

theorem splitBits (ω : Tape R K r (d+t)) (i : Fin k) :
    (challengeSplit x hx nz y hy other encode hk ω).2 i =
      (pack r d encode (candidate x y hy other ω)) (i.castLE hk) :=
  cut_prefix hk _ i

/-- A rushing adversary can veto a seed after the honest broadcasts.
Every accepted broadcast still returns the candidate's first k bits. -/
theorem acceptedBits (ω : Tape R K r (d+t)) (decoded : Batch K r (d+t))
    (matchesHonest : ∀ j, evalAt y (decoded j) = aggregate x y other ω j) :
    (fun i : Fin k => pack r d encode (fun j => low d (decoded j)) (i.castLE hk)) =
      (challengeSplit x hx nz y hy other encode hk ω).2 := by
  funext i
  rw [acceptedCandidate x y hy other ω decoded matchesHonest, splitBits]

end Challenge

section Field
open Finset

/-- The chosen bit width provides a finite field, a fixed binary encoding
and distinct nonzero recipient points, for every positive party count. -/
theorem fieldExists {n : ℕ} (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K),
      Fintype.card K = 2^Nat.clog 2 (n+1) ∧ Nonempty (K ≃ Bits (Nat.clog 2 (n+1))) ∧
      ∃ x : Vec K n, Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  let l := Nat.clog 2 (n+1)
  let _ : Fintype (GaloisField 2 l) := Fintype.ofFinite _
  have hl : 0 < l := Nat.clog_pos (by decide) (by omega)
  have hc : Fintype.card (GaloisField 2 l) = 2^l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ hl.ne'
  exact ⟨GaloisField 2 l, inferInstance, inferInstance, hc, ⟨binaryEncoding hc⟩, pointsExist hc⟩

/-- Pad the leaked positions to t, choosing all decoding positions
outside the padded set. For d = n-2t there are exactly d+t of them. -/
theorem selectPositions {n t d : ℕ} (hn : n = d+t+t) (T : Finset (Fin n)) (ht : T.card ≤ t) :
    ∃ (a : Fin t → Fin n) (b : Fin (d+t) → Fin n),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i ∈ T, ∃ j, a j = i) ∧ (∀ j, b j ∉ T) ∧ (∀ i j, a i ≠ b j) := by
  obtain ⟨U,sub,hU⟩ := exists_superset_card_eq ht (by rw [Fintype.card_fin]; omega)
  have hc : Uᶜ.card = d+t := by rw [card_compl, Fintype.card_fin, hU]; omega
  let e : Fin t ≃ ↥U := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans hU)).symm
  let f : Fin (d+t) ≃ ↥(Uᶜ) := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hc)).symm
  refine ⟨fun i => (e i).val, fun j => (f j).val,
    fun _ _ h => e.injective (Subtype.ext h), fun _ _ h => f.injective (Subtype.ext h),
    ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,sub hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · intro j hj
    exact (mem_compl.mp (f j).property) (sub hj)
  · intro i j hij
    change (e i).val = (f j).val at hij
    exact (mem_compl.mp (f j).property) (hij ▸ (e i).property)

end Field

section Uniform
open Finset
open scoped Classical
variable [Field K] [Fintype K] [Fintype R] (x : Vec K t) (hx : Function.Injective x)
  (nz : ∀ i, x i ≠ 0) (y : Vec K (d+t)) (hy : Function.Injective y)
  (other : Tape R K r t → Batch K r (d+t)) (encode : K ≃ Bits l)
  (hk : k ≤ r*(d*l))

include hx nz hy

/-- Multiplicity of any rectangular event in the private observations
and candidate bits. In particular each possible prefix has the same
multiplicity in every private fiber, including adaptive unions of fibers. -/
theorem candidateCounts (prior : Finset (Tape R K r t)) (selected : Finset (Bits k)) :
    (univ.filter (fun ω : Tape R K r (d+t) => side x ω ∈ prior ∧
      (fun i : Fin k => pack r d encode (candidate x y hy other ω) (i.castLE hk)) ∈ selected)).card =
      prior.card * 2^(r*(d*l)-k) * selected.card := by
  let e := challengeSplit x hx nz y hy other encode hk
  let target := (prior ×ˢ (univ : Finset (Bits (r*(d*l)-k)))) ×ˢ selected
  have mem (ω : Tape R K r (d+t)) :
      e ω ∈ target ↔ side x ω ∈ prior ∧
        (fun i : Fin k => pack r d encode (candidate x y hy other ω) (i.castLE hk)) ∈ selected := by
    have h₁ : (e ω).1.1 = side x ω := splitView x hx nz y hy other encode hk ω
    have h₂ : (e ω).2 = _ := funext (splitBits x hx nz y hy other encode hk ω)
    simp only [target, mem_product, mem_univ, and_true, h₁, h₂]
  have hc : target.card = prior.card * 2^(r*(d*l)-k) * selected.card := by
    simp [target, Bits]
  apply Eq.trans _ hc
  apply card_bij (fun ω _ => e ω)
  · exact fun ω h => (mem ω).mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => e.injective h
  · intro a ha
    refine ⟨e.symm a, mem_filter.mpr ⟨mem_univ _, (mem _).mp ?_⟩, e.apply_symm_apply _⟩
    rwa [e.apply_symm_apply]

/-- The adverse event can depend on the entire private view. The
adversary may discard an arbitrary subset of candidates after seeing
the broadcasts. No distributional assumption is made on those vetoes. -/
theorem jointAcceptedCount {s : ℕ} (bad : Finset (Tape R K r (d+t)))
    (adverse : Tape R K r t → Finset (Bits k))
    (thin : ∀ a, 2^s * (adverse a).card ≤ 2^k)
    (accepted : ∀ ω ∈ bad, ∃ decoded : Batch K r (d+t),
      (∀ j, evalAt y (decoded j) = aggregate x y other ω j) ∧
      (fun i : Fin k => pack r d encode (fun j => low d (decoded j)) (i.castLE hk)) ∈
        adverse (side x ω)) :
    2^s * bad.card ≤ Fintype.card (Tape R K r (d+t)) := by
  let event (a : Tape R K r t) := univ.filter (fun ω : Tape R K r (d+t) =>
    side x ω ∈ ({a} : Finset (Tape R K r t)) ∧
      (fun i : Fin k => pack r d encode (candidate x y hy other ω) (i.castLE hk)) ∈ adverse a)
  have inc : bad ⊆ univ.biUnion event := by
    intro ω h
    obtain ⟨decoded, hm, ha⟩ := accepted ω h
    rw [acceptedCandidate x y hy other ω decoded hm] at ha
    exact mem_biUnion.mpr ⟨side x ω, mem_univ _, mem_filter.mpr
      ⟨mem_univ _, mem_singleton_self _, ha⟩⟩
  have each (a : Tape R K r t) :
      2^s * (event a).card ≤ 2^(r*(d*l)-k) * 2^k := by
    unfold event
    rw [candidateCounts x hx nz y hy other encode hk, card_singleton, one_mul, mul_left_comm]
    exact Nat.mul_le_mul_left _ (thin a)
  calc
    _ ≤ 2^s * ∑ a, (event a).card :=
      Nat.mul_le_mul_left _ ((card_le_card inc).trans card_biUnion_le)
    _ ≤ ∑ _a : Tape R K r t, 2^(r*(d*l)-k)*2^k := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun a _ => each a
    _ = _ := by
      rw [Fintype.card_congr (challengeSplit x hx nz y hy other encode hk)]
      simp only [Fintype.card_prod, Bits, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, sum_const, card_univ, smul_eq_mul, mul_assoc]

end Uniform

end CRTActive.Coin
