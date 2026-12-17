import Mathlib

/- AndBound -/
section
/-!
A finite version of the weighted rectangle inequality for one-sided AND.
Geometry.rectangle proves the size bound. The auxiliary Box variant takes
normalization and privacy inequalities as fields. Protocol.lower below
derives the required inequalities from security and uses raw finite sums.
-/

namespace OneSided
noncomputable section

inductive Outcome
  | selected
  | hiddenStar
  | hiddenBit
  deriving DecidableEq

def likelihood : Outcome → ℝ
  | .selected => 1
  | .hiddenStar | .hiddenBit => 1/2

def recv : Outcome → ℝ
  | .selected => 1
  | .hiddenStar => 1/2
  | .hiddenBit => 1/4

def send : Outcome → ℝ
  | .hiddenStar => 1/3
  | .selected | .hiddenBit => 2/3

lemma perCall (o : Outcome) : likelihood o ^ 2 = (3/2:ℝ) * recv o * send o := by
  cases o <;> norm_num [likelihood, recv, send]

lemma labelCost {q : ℕ} (l : Fin q → Outcome) :
    (∏ i, likelihood (l i)) ^ 2 =
      (3/2:ℝ)^q * (∏ i, recv (l i)) * (∏ i, send (l i)) := by
  rw [← Finset.prod_pow]
  simp_rw [perCall, Finset.prod_mul_distrib]
  simp [div_pow]

lemma aggregate {I : Type} [Fintype I] {D K : ℝ} (hD : 0 < D) (hK : 0 ≤ K)
    {p a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, D * p i ^ 2 ≤ K * (a i * b i)) :
    D * (∑ i, p i) ^ 2 ≤ K * ((∑ i, a i) * ∑ i, b i) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I)
    (r := fun i => D * p i) (f := fun i => K * a i) (g := fun i => D * b i)
    (fun i _ => mul_nonneg hK (ha i)) (fun i _ => mul_nonneg hD.le (hb i))
    (fun i _ => by
      calc
        (D * p i) ^ 2 = D * (D * p i ^ 2) := by ring
        _ ≤ D * (K * (a i * b i)) := mul_le_mul_of_nonneg_left (hp i) hD.le
        _ = _ := by ring)
  simp only [← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hD
  convert h using 1 <;> ring

lemma productSum {I J : Type} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ) :
    ∑ ij : I × J, a ij.1 * b ij.2 = (∑ i, a i) * ∑ j, b j := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

/-- A description of positive mass. x,y count distinct inputs on either side.
u,v are private tape weights normalized within the two replay sets.
m is the product of unnormalized tape totals divided by N(N+1).
P,Q are the unconditional marginal masses of the two complete views.
A,B are the two local predictions of this label. -/
structure Box (N : ℝ) (q : ℕ) where
  I : Type
  J : Type
  fi : Fintype I
  fj : Fintype J
  x : ℝ
  y : ℝ
  m : ℝ
  w : I → ℝ
  u : I → ℝ
  v : J → ℝ
  P : I → ℝ
  Q : J → ℝ
  A : I → ℝ
  B : J → ℝ
  r : I → J → ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hm : 0 ≤ m
  hu : ∀ i, 0 ≤ u i
  hv : ∀ j, 0 ≤ v j
  hP : ∀ i, 0 ≤ P i
  hQ : ∀ j, 0 ≤ Q j
  hA : ∀ i, 0 ≤ A i
  hB : ∀ j, 0 ≤ B j
  normU : ∑ i, u i = 1
  normV : ∑ j, v j = 1
  dim : x*y ≤ N
  alice : ∀ i, N*m*w i^2*u i ≤ 2*y*P i
  bob : ∀ j, (N+1)*m*v j ≤ x*Q j
  calls : ∀ i j, r i j ^ 2 = (3/2:ℝ)^q * A i * B j

attribute [instance] Box.fi Box.fj


namespace Box

variable {N : ℝ} {q : ℕ} (z : Box N q)

def mass : ℝ := ∑ ij : z.I × z.J,
  z.m * z.w ij.1 * z.u ij.1 * z.v ij.2 * z.r ij.1 ij.2

def aMass : ℝ := ∑ i, z.P i * z.A i
def bMass : ℝ := ∑ j, z.Q j * z.B j

lemma aNonneg : 0 ≤ z.aMass :=
  Finset.sum_nonneg fun i _ => mul_nonneg (z.hP i) (z.hA i)

lemma bNonneg : 0 ≤ z.bMass :=
  Finset.sum_nonneg fun j _ => mul_nonneg (z.hQ j) (z.hB j)

lemma cell (hN : 0 < N) (i : z.I) (j : z.J) :
    (N+1) * (z.m * z.w i * z.u i * z.v j * z.r i j)^2 ≤
      (2 * (3/2:ℝ)^q) * (((z.P i * z.A i) * (z.Q j * z.B j)) * (z.u i * z.v j)) := by
  have h0 : 0 ≤ (N+1)*z.m*z.v j :=
    mul_nonneg (mul_nonneg (by linarith) z.hm) (z.hv j)
  have h1 := mul_le_mul (z.alice i) (z.bob j) h0
    (mul_nonneg (mul_nonneg (by norm_num) z.hy) (z.hP i))
  have h2 : 0 ≤ 2 * z.P i * z.Q j :=
    mul_nonneg (mul_nonneg (by norm_num) (z.hP i)) (z.hQ j)
  have h3 : N*z.m*z.w i^2*z.u i * ((N+1)*z.m*z.v j) ≤ N*(2*z.P i*z.Q j) := by
    refine h1.trans ?_
    calc
      _ = z.x*z.y*(2*z.P i*z.Q j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right z.dim h2
  apply le_of_mul_le_mul_left _ hN
  have h4 := mul_le_mul_of_nonneg_right h3
    (mul_nonneg (mul_nonneg (z.hu i) (z.hv j)) (sq_nonneg (z.r i j)))
  calc
    _ = (N*z.m*z.w i^2*z.u i * ((N+1)*z.m*z.v j)) *
        (z.u i*z.v j * z.r i j ^ 2) := by ring
    _ ≤ _ := h4
    _ = _ := by rw [z.calls i j]; ring

lemma bound (hN : 0 < N) :
    (N+1) * z.mass ^ 2 ≤ (2 * (3/2:ℝ)^q) * (z.aMass * z.bMass) := by
  have h := aggregate (D := N+1) (K := 2 * (3/2:ℝ)^q)
    (p := fun ij : z.I × z.J => z.m * z.w ij.1 * z.u ij.1 * z.v ij.2 * z.r ij.1 ij.2)
    (a := fun ij => (z.P ij.1 * z.A ij.1) * (z.Q ij.2 * z.B ij.2))
    (b := fun ij => z.u ij.1 * z.v ij.2)
    (by linarith) (by positivity)
    (fun ij => mul_nonneg (mul_nonneg (z.hP _) (z.hA _)) (mul_nonneg (z.hQ _) (z.hB _)))
    (fun ij => mul_nonneg (z.hu _) (z.hv _))
    (fun ij => z.cell hN ij.1 ij.2)
  rw [productSum (fun i => z.P i * z.A i) (fun j => z.Q j * z.B j),
      productSum z.u z.v, z.normU, z.normV, mul_one, mul_one] at h
  exact h

end Box

theorem lowerBound {N : ℝ} {q : ℕ} (hN : 0 < N) {Z : Type} [Fintype Z]
    (boxes : Z → Box N q)
    (mass : ∑ k, (boxes k).mass = 1)
    (aBudget : ∑ k, (boxes k).aMass ≤ 1)
    (bBudget : ∑ k, (boxes k).bMass ≤ 1) :
    N+1 ≤ 2 * (3/2:ℝ)^q := by
  have h := aggregate (D := N+1) (K := 2 * (3/2:ℝ)^q)
    (p := fun k => (boxes k).mass) (a := fun k => (boxes k).aMass)
    (b := fun k => (boxes k).bMass) (by linarith) (by positivity)
    (fun k => (boxes k).aNonneg) (fun k => (boxes k).bNonneg)
    (fun k => (boxes k).bound hN)
  rw [mass, one_pow, mul_one] at h
  have hb := mul_le_mul aBudget bBudget
    (Finset.sum_nonneg fun k _ => (boxes k).bNonneg) zero_le_one
  simpa only [mul_one] using h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

namespace Geometry

variable {m : ℕ}
abbrev V (m : ℕ) := Fin m → Bool
def factor (a b : Bool) : ℝ := if a && b then -1 else 1
def W (x y : V m) : ℝ := ∏ i, factor (x i) (y i)

lemma square (x y : V m) : W x y * W x y = 1 := by
  unfold W
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num [factor]

lemma ortho (x z : V m) : (∑ y : V m, W x y * W z y) =
    if x = z then (2:ℝ)^m else 0 := by
  classical
  by_cases h : x = z
  · subst z
    simp [square, V]
  simp only [h, ↓reduceIte]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.mp h
  unfold W
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : Bool) => factor (x j) b * factor (z j) b)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  revert hi
  cases x i <;> cases z i <;> norm_num [factor, Fintype.sum_bool]

lemma energy (X : Finset (V m)) (t : V m) :
    (∑ y : V m, (∑ x ∈ X, W x t * W x y)^2) = (X.card:ℝ)*2^m := by
  have row (x z : V m) :
      (∑ y : V m, W x t * W x y * (W z t * W z y)) =
      if x = z then (2:ℝ)^m else 0 := by
    calc
      _ = W x t * W z t * ∑ y : V m, W x y * W z y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [ortho]
        split_ifs with h
        · subst z; rw [square, one_mul]
        · rw [mul_zero]
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ X, ∑ z ∈ X, if x = z then (2:ℝ)^m else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => row x z
    _ = _ := by simp

theorem rectangle (X Y : Finset (V m))
    (flat : ∀ x ∈ X, ∀ y ∈ Y, ∀ t ∈ Y, W x y = W x t) :
    (X.card:ℝ) * Y.card ≤ (2:ℝ)^m := by
  rcases X.eq_empty_or_nonempty with h|h
  · subst X; simp
  have pos : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr h
  rcases Y.eq_empty_or_nonempty with g|⟨t,ht⟩
  · subst Y; simp
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _y ∈ Y, (X.card:ℝ)^2 := by simp; ring
    _ = ∑ y ∈ Y, (∑ x ∈ X, W x t * W x y)^2 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : (∑ x ∈ X, W x t * W x y) = X.card := by
        rw [Finset.sum_congr (s₂ := X) (g := fun _ => (1:ℝ)) rfl
          (fun x hx => by rw [flat x hx y hy t ht, square])]
        simp
      rw [hxy]
    _ ≤ ∑ y : V m, (∑ x ∈ X, W x t * W x y)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) (fun _ _ _ => sq_nonneg _)
    _ = _ := energy X t



end Geometry




end
end OneSided
end

/- UpperBinomial -/
section
/-!
Elementary estimate for the mass of the binomial law at its mode k
in 3k trials with success probability 1/3. The squared, scaled mass times k
is increasing. This preserves the one-half logarithmic term without Stirling.
-/

namespace OneSided.Upper
noncomputable section

private def mass (k : ℕ) : ℝ :=
  ((3*k).choose k : ℝ) * (4/27:ℝ)^k

private lemma choose_step (k : ℕ) :
    (3*(k+1)).choose (k+1) * ((2*k+1)*(2*k+2)) =
    (3*k).choose k * (3*k+1) * (3*k+2) * 3 := by
  have h1 := Nat.choose_mul_succ_eq (3*k) k
  have h2 := Nat.choose_mul_succ_eq (3*k+1) k
  have h3 := Nat.add_one_mul_choose_eq (3*k+2) k
  rw [show 3*k+1-k = 2*k+1 by omega] at h1
  rw [show 3*k+1+1-k = 2*k+2 by omega] at h2
  rw [show 3*(k+1) = 3*k+2+1 by omega]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega)
  calc
    _ = ((3*k+2+1).choose (k+1) * (k+1)) * ((2*k+1)*(2*k+2)) := by ring
    _ = ((3*k+2).choose k * (2*k+2)) * (2*k+1) * ((k+1)*3) := by rw [← h3]; ring
    _ = ((3*k+1).choose k * (2*k+1)) * (3*k+2) * ((k+1)*3) := by
      rw [show 3*k+2 = 3*k+1+1 by omega, ← h2]
      ring
    _ = _ := by rw [← h1]; ring

private lemma mass_step (k : ℕ) :
    mass (k+1) * (9 * (2*(k:ℝ)+1) * (k+1)) =
    mass k * (2 * (3*(k:ℝ)+1) * (3*k+2)) := by
  have h : ((3*(k+1)).choose (k+1) : ℝ) * ((2*(k:ℝ)+1)*(2*k+2)) =
      ((3*k).choose k : ℝ) * (3*k+1) * (3*k+2) * 3 := by
    exact_mod_cast choose_step k
  unfold mass
  rw [pow_succ]
  linear_combination (2/3 : ℝ) * (4/27:ℝ)^k * h

private lemma mass_mono (k : ℕ) :
    k * (mass k)^2 ≤ (k+1:ℕ) * (mass (k+1))^2 := by
  push_cast
  let a : ℝ := 2 * (3*(k:ℝ)+1) * (3*k+2)
  let b : ℝ := 9 * (2*(k:ℝ)+1) * (k+1)
  have hb : 0 < b^2 := by unfold b; positivity
  have h : (k:ℝ) * b^2 ≤ (k+1:ℝ) * a^2 := by
    have h' : (k+1:ℝ) * a^2 - k * b^2 =
        16 + 79*(k:ℝ) + 126*k^2 + 63*k^3 := by unfold a b; ring
    exact sub_nonneg.mp (by rw [h']; positivity)
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = (k * b^2) * (mass k)^2 := by ring
    _ ≤ ((k+1:ℝ) * a^2) * (mass k)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (k+1:ℝ) * (mass k * a)^2 := by ring
    _ = _ := by
      rw [← show mass (k+1) * b = mass k * a from mass_step k]
      ring

theorem binomial_mass (k : ℕ) (hk : 0 < k) :
    1 ≤ 3 * Real.sqrt k * (((3*k).choose k : ℝ) * (4/27:ℝ)^k) := by
  have hm : Monotone (fun j : ℕ => (j:ℝ) * (mass j)^2) := monotone_nat_of_le_succ mass_mono
  have h : 1/9 ≤ (k:ℝ) * (mass k)^2 := by
    refine le_trans ?_ (hm (show 1 ≤ k from hk))
    norm_num [mass]
  change 1 ≤ 3 * Real.sqrt k * mass k
  by_contra! hn
  have hn' := pow_lt_pow_left₀ hn (show 0 ≤ 3 * Real.sqrt k * mass k by
    unfold mass; positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hn'
  nlinarith

/-- Simple finite inequality that will imply the protocol's dimension condition. -/
theorem enough (k m : ℕ) (hk : 0 < k)
    (h : 6 * (3*k:ℕ) * Real.sqrt (3*k:ℕ) * (2:ℝ)^m ≤ (3/2:ℝ)^(3*k)) :
    ((3*k) * 2^m) * (2 * 2^k) ≤ (3*k).choose k := by
  let q := 3*k
  have p : 0 < 3 * Real.sqrt k := by positivity
  have e : (3/2:ℝ)^q * (4/27)^k * 2^k = 1 := by
    unfold q
    rw [pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have h' : 6 * (q:ℝ) * Real.sqrt k * (2:ℝ)^m ≤ (3/2:ℝ)^q :=
    le_trans (by gcongr; omega) h
  suffices ((q:ℝ) * 2^m) * (2 * 2^k) ≤ (q.choose k : ℝ) by
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ p
  calc
    _ = (6 * (q:ℝ) * Real.sqrt k * 2^m) * 2^k := by ring
    _ ≤ (3/2:ℝ)^q * 2^k := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ ((3/2:ℝ)^q * 2^k) * (3 * Real.sqrt k * ((q.choose k : ℝ) * (4/27:ℝ)^k)) :=
      le_mul_of_one_le_right (by positivity) (binomial_mass k hk)
    _ = _ := by
      linear_combination (3 * Real.sqrt k * (q.choose k : ℝ)) * e


end
end OneSided.Upper
end

/- UpperCounting -/
section
/-!
A single mask layer for binary inner product. A support is good when its
indicator spans the kernel of the mask map restricted to that support.
The codomain has dimension k−1 for a k-element support. We bound the first
k−2 independence conditions together, then handle the last one by translation.
-/

namespace OneSided.Upper
noncomputable section
open Finset
open scoped Classical

abbrev K := ZMod 2
abbrev V (n : ℕ) := Fin n → K
abbrev Check (q r : ℕ) := V q →ₗ[K] V r

variable {q k r : ℕ}

theorem cardV (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp [V, K, ZMod.card]

@[instance_reducible] def homFintype {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] [Fintype X] [Fintype Y] :
    Fintype (X →ₗ[K] Y) :=
  Fintype.ofInjective (fun f => (f : X → Y)) (by
    intro f g h
    exact LinearMap.ext (congrFun h))

attribute [local instance] homFintype

/-- A uniform dual vector uses exactly r fair bits. -/
theorem seed_card (r : ℕ) : Fintype.card (V r →ₗ[K] K) = 2^r := by
  rw [Module.card_eq_pow_finrank (K := K), Module.finrank_linearMap_self]
  simp [V, K, ZMod.card]

def word (s : Finset (Fin q)) : V q := fun i => if i ∈ s then 1 else 0

theorem word_injective : Function.Injective (word (q := q)) := by
  intro s t h
  ext i
  have e := congrFun h i
  by_cases h₁ : i ∈ s <;> by_cases h₂ : i ∈ t <;> simp_all [word]

def good (H : Check q r) (s : Finset (Fin q)) : Prop :=
  H (word s) = 0 ∧ ∀ t ⊆ s, H (word t) = 0 → t = ∅ ∨ t = s

private lemma ker_count {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] [Fintype X] [Fintype Y]
    (f : X →ₗ[K] Y) (hf : Function.Surjective f) :
    (univ.filter fun x => f x = 0).card * Fintype.card Y = Fintype.card X := by
  have e := AddSubgroup.card_ker_mul_card_of_surjective
    (f := f.toAddMonoidHom) hf
  change Nat.card {x : X // f x = 0} * Nat.card Y = Nat.card X at e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using e

private theorem one_count (s : Finset (Fin q)) (hs : s.Nonempty) :
    (univ.filter fun H : Check q r => H (word s) = 0).card * 2^r =
      Fintype.card (Check q r) := by
  rw [← cardV r]
  let E := LinearMap.applyₗ (R := K) (M₂ := V r) (word s)
  have sur : Function.Surjective E := by
    obtain ⟨j,hj⟩ := hs
    intro x
    refine ⟨(LinearMap.proj (R := K) (φ := fun _ : Fin q => K) j).smulRight x, ?_⟩
    simp [E, word, hj]
  simpa [E] using ker_count E sur

private theorem two_count (s t : Finset (Fin q)) (ht : t.Nonempty) (hts : t ⊂ s) :
    (univ.filter fun H : Check q r => H (word s) = 0 ∧ H (word t) = 0).card *
      (2^r * 2^r) = Fintype.card (Check q r) := by
  let E : Check q r →ₗ[K] V r × V r :=
    (LinearMap.applyₗ (word s)).prod (LinearMap.applyₗ (word t))
  have sur : Function.Surjective E := by
    obtain ⟨j,hj⟩ := ht
    obtain ⟨l,hl,hl'⟩ := Finset.exists_of_ssubset hts
    have hj' := hts.1 hj
    rintro ⟨x,y⟩
    let p := fun i => (LinearMap.proj (R := K) (φ := fun _ : Fin q => K) i)
    refine ⟨(p j).smulRight y + (p l).smulRight (x - y), ?_⟩
    simp [E, p, word, hj, hj', hl, hl']
  have h := ker_count E sur
  simpa [E, Prod.ext_iff, Fintype.card_prod, cardV] using h

/-- No dependence on a nonempty subset of t, subject to the full parity equation. -/
private def valid (s t : Finset (Fin q)) (H : Check q r) : Prop :=
  H (word s) = 0 ∧ ∀ a ⊆ t, H (word a) = 0 → a = ∅

/-- For the first r−1 columns, a union bound over all their possible
nonempty sums discards at most half of the candidates. -/
private theorem first_half {s t : Finset (Fin q)} (hts : t ⊂ s) (ht : t.card + 1 = r) :
    (univ.filter fun H : Check q r => H (word s) = 0).card ≤
    (univ.filter (valid (r := r) s t)).card * 2 := by
  let full := univ.filter fun H : Check q r => H (word s) = 0
  let nice := univ.filter (valid (r := r) s t)
  let partials := t.powerset.filter fun a => a.Nonempty
  let bad := fun a => univ.filter fun H : Check q r =>
    H (word s) = 0 ∧ H (word a) = 0
  obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset hts
  have hc : full.card * 2^r = Fintype.card (Check q r) := one_count s ⟨i,hi⟩
  have hh : full ⊆ nice ∪ partials.biUnion bad := by
    intro H hH
    have h := (mem_filter.mp hH).2
    by_cases hn : valid s t H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ H, hn⟩)
    have : ¬ ∀ a ⊆ t, H (word a) = 0 → a = ∅ := fun hh => hn ⟨h,hh⟩
    push Not at this
    obtain ⟨a,ha,h0,hn0⟩ := this
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,
      mem_filter.mpr ⟨mem_powerset.mpr ha, hn0⟩,
      mem_filter.mpr ⟨mem_univ _,h,h0⟩⟩)
  have hbounds : partials.card ≤ 2^t.card := by
    simpa using (card_filter_le t.powerset (fun a => a.Nonempty))
  have hbad : (partials.biUnion bad).card * 2^r ≤ 2^t.card * full.card := by
    apply (Nat.mul_le_mul_right _ (card_biUnion_le (t := bad) (s := partials))).trans
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _a ∈ partials, full.card := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
        have hat := mem_powerset.mp ha1
        have hsub : a ⊂ s := ⟨hat.trans hts.1, fun hsa => hi' (hat (hsa hi))⟩
        have hp := two_count (r := r) s a ha2 hsub
        rw [← hc, ← Nat.mul_assoc] at hp
        exact le_of_eq (Nat.eq_of_mul_eq_mul_right (by positivity) hp)
      _ = partials.card * full.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hbounds
  have hh' := (card_le_card hh).trans (card_union_le _ _)
  have hhalf : (partials.biUnion bad).card * 2 ≤ full.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^t.card by positivity)
    rw [show 2^r = 2^t.card * 2 by rw [← ht,pow_succ]] at hbad
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hbad
  change full.card ≤ nice.card * 2
  omega

private def shift (i j : Fin q) (v : V r) : Check q r :=
  ((LinearMap.proj (R := K) (φ := fun _ : Fin q => K) i) - LinearMap.proj j).smulRight v

/-- Add v in column i and subtract it in column j, preserving the parity
equation. Each old subset rules out at most one v for the new column. -/
private theorem grow {s t : Finset (Fin q)} {i j : Fin q}
    (hi : i ∈ s) (hj : j ∈ s) (hj' : j ∉ insert i t)
    (H : Check q r) (h : valid s t H) :
    2^r ≤ (univ.filter fun v : V r => valid s (insert i t) (H + shift i j v)).card +
      2^t.card := by
  let goodV := univ.filter fun v : V r => valid s (insert i t) (H + shift i j v)
  let excluded := t.powerset.image fun a => - H (word (insert i a))
  have sub : univ ⊆ goodV ∪ excluded := by
    intro v _
    by_cases he : v ∈ excluded
    · exact mem_union_right _ he
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
    · have hs := h.1
      simp [shift, word, hi, hj] at hs ⊢
      exact hs
    intro a ha h0
    have hja : j ∉ a := fun h => hj' (ha h)
    by_cases hia : i ∈ a
    · exfalso
      apply he
      have hsub : a.erase i ⊆ t := by
        intro l hl
        obtain ⟨hne,hl'⟩ := mem_erase.mp hl
        exact (mem_insert.mp (ha hl')).resolve_left hne
      refine mem_image.mpr ⟨a.erase i, mem_powerset.mpr hsub, ?_⟩
      rw [insert_erase hia]
      have e : H (word a) + v = 0 := by
        simpa [shift, word, hia, hja] using h0
      exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)).symm
    · apply h.2 a
      · exact fun l hl => (mem_insert.mp (ha hl)).resolve_left (fun e => hia (e ▸ hl))
      · simpa [shift, word, hia, hja] using h0
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ, cardV] at hcard
  exact hcard.trans (Nat.add_le_add_left (by simpa [excluded] using
    (card_image_le (s := t.powerset) (f := fun a => - H (word (insert i a))))) _)

private theorem second_half {s t : Finset (Fin q)} {i j : Fin q}
    (hi : i ∈ s) (hj : j ∈ s) (hj' : j ∉ insert i t)
    (ht : t.card + 1 = r) :
    (univ.filter (valid (r := r) s t)).card ≤
      (univ.filter (valid (r := r) s (insert i t))).card * 2 := by
  let ok := valid (r := r) s (insert i t)
  have each (H : Check q r) :
      (if valid s t H then 1 else 0) * 2^t.card ≤
      ∑ v : V r, if ok (H + shift i j v) then 1 else 0 := by
    by_cases h : valid s t H
    · have hg := grow hi hj hj' H h
      rw [show 2^r = 2^t.card * 2 by rw [← ht,pow_succ]] at hg
      simp only [h, ↓reduceIte, one_mul]
      rw [sum_boole, Nat.cast_id]
      unfold ok
      omega
    · simp [h]
  have hs := sum_le_sum (s := univ) (fun H _ => each H)
  rw [← Finset.sum_mul, sum_boole, Nat.cast_id, Finset.sum_comm] at hs
  have eq (v : V r) :
      (∑ H : Check q r, if ok (H + shift i j v) then 1 else 0) =
        (univ.filter ok).card := by
    calc
      _ = ∑ H : Check q r, if ok H then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addRight (shift i j v)) _ _ (fun _ => rfl)
      _ = _ := by rw [sum_boole, Nat.cast_id]
  simp_rw [eq] at hs
  rw [sum_const, card_univ, cardV, smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^t.card by positivity)
  rw [show 2^r = 2^t.card * 2 by rw [← ht,pow_succ]] at hs
  simpa only [ok, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hs

private theorem valid_good {s : Finset (Fin q)} {j : Fin q} (H : Check q r)
    (h : valid s (s.erase j) H) : good H s := by
  refine ⟨h.1, ?_⟩
  intro a ha hz
  by_cases hj : j ∈ a
  · right
    have hs : s \ a ⊆ s.erase j := by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨fun e => hi'' (e.symm ▸ hj), hi'⟩
    have e : word s = word a + word (s \ a) := by
      funext i
      by_cases hia : i ∈ a
      · simp [word, hia, ha hia]
      · simp [word, hia]
    have hd := h.1
    rw [e, map_add, hz, zero_add] at hd
    exact Subset.antisymm ha (sdiff_eq_empty_iff_subset.mp (h.2 _ hs hd))
  · left
    exact h.2 a (fun i hi => mem_erase.mpr ⟨fun e => hj (e ▸ hi), ha hi⟩) hz

/-- A fixed k-set is good for at least a 1 / (2 * 2^k) fraction of maps. -/
theorem fixed_count (s : Finset (Fin q)) (hs : s.card = k) (hk : 0 < k) :
    Fintype.card (Check q (k-1)) ≤
    (univ.filter fun H : Check q (k-1) => good H s).card * (2 * 2^k) := by
  let r := k-1
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let R := s.erase j
  have hR : R.card = r := by rw [show R = s.erase j from rfl, card_erase_of_mem hj,hs]
  let full := univ.filter fun H : Check q r => H (word s) = 0
  let nice := univ.filter (valid (r := r) s R)
  have many : full.card ≤ nice.card * 4 := by
    rcases R.eq_empty_or_nonempty with he|⟨i,hi⟩
    · have sub : full ⊆ nice := by
        intro H hH
        refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2, ?_⟩
        rw [he]
        intro a ha _
        simp_all
      have h := card_le_card sub
      omega
    · let t := R.erase i
      have ht : t.card + 1 = r := by
        have hpos := card_pos.mpr (show R.Nonempty from ⟨i,hi⟩)
        unfold t
        rw [card_erase_of_mem hi]
        omega
      have ht' : i ∉ t := notMem_erase _ _
      have hts : t ⊂ s :=
        ⟨(erase_subset i R).trans (erase_subset j s), fun h => ht' (h (mem_erase.mp hi).2)⟩
      have e : insert i t = R := insert_erase hi
      have hj' : j ∉ insert i t := by rw [e]; exact notMem_erase _ _
      have h1 := first_half hts ht
      have h2 := second_half (mem_erase.mp hi).2 hj hj' ht
      rw [e] at h2
      unfold full nice
      omega
  have hsub : nice ⊆ univ.filter fun H : Check q r => good H s :=
    fun H hH => mem_filter.mpr ⟨mem_univ _, valid_good H (mem_filter.mp hH).2⟩
  have hfull : full.card * 2^r = Fintype.card (Check q r) := one_count s ⟨j,hj⟩
  have he : 2 * 2^k = 4 * 2^r := by
    have hw : k = r+1 := by unfold r; omega
    conv => lhs; rw [hw, pow_succ]
    ring
  rw [← hfull, he, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (many.trans (Nat.mul_le_mul_right _ (card_le_card hsub)))

theorem many_good (q k : ℕ) (hk : 0 < k) :
    ∃ H : Check q (k-1), ∃ G : Finset (V q),
      (∀ z ∈ G, ∃ s, good H s ∧ z = word s) ∧
      q.choose k ≤ G.card * (2 * 2^k) := by
  let ss := powersetCard k (univ : Finset (Fin q))
  let family := fun H : Check q (k-1) => ss.filter (good H)
  have hsum : (∑ _H : Check q (k-1), q.choose k) ≤
      ∑ H : Check q (k-1), (family H).card * (2 * 2^k) := by
    simp only [family, card_filter]
    rw [← Finset.sum_mul, Finset.sum_comm (f := fun H s => if good H s then (1:ℕ) else 0)]
    have hh := Finset.sum_le_sum (s := ss) (fun s hs =>
      fixed_count s (mem_powersetCard.mp hs).2 hk)
    rw [← Finset.sum_mul] at hh
    simp only [card_filter] at hh
    rw [sum_const, smul_eq_mul] at hh ⊢
    have hss : ss.card = q.choose k := by simp [ss]
    rw [hss, Nat.mul_comm (q.choose k)] at hh
    exact hh
  obtain ⟨H,_,h⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  refine ⟨H, (family H).image word, ?_, ?_⟩
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    exact ⟨s, (mem_filter.mp hs).2, rfl⟩
  · rw [card_image_of_injective _ word_injective]
    exact h



end
end OneSided.Upper
end

/- LowerFinite -/
section
/-! Weighted Cauchy--Schwarz without any normalization of surviving records.
The hypotheses below will be proved for each marked transcript. -/
namespace OneSided
noncomputable section

theorem finite_box {I J : Type} [Fintype I] [Fintype J] {N S T C : ℝ}
    (u w P A : I → ℝ) (v Q B : J → ℝ) (r : I → J → ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hT : 0 ≤ T) (hST : S*T ≤ N)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ B j)
    (alice : ∀ i, N*(∑ j, v j)*(w i)^2*u i ≤ 2*T*P i)
    (bob : ∀ j, (N+1)*(∑ i, u i)*v j ≤ S*Q j)
    (charge : ∀ i j, u i ≠ 0 → v j ≠ 0 → (r i j)^2 = C*A i*B j) :
    (N+1) * (∑ t : I × J, w t.1 * u t.1 * v t.2 * r t.1 t.2)^2 ≤
      2*C * ((∑ i, P i * A i) * ∑ j, Q j * B j) := by
  have hL : ∀ i, 0 ≤ P i * A i := fun i => mul_nonneg (hp i) (ha i)
  have hR : ∀ j, 0 ≤ Q j * B j := fun j => mul_nonneg (hq j) (hb j)
  have hrhs := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hC)
    (mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => hL i)
      (Finset.sum_nonneg (s := Finset.univ) fun j _ => hR j))
  by_cases empty : ∀ i j, u i * v j = 0
  · have hz : (∑ t : I × J, w t.1 * u t.1 * v t.2 * r t.1 t.2) = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [mul_assoc (w _) (u _), empty, mul_zero, zero_mul]
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact hrhs
  push Not at empty
  obtain ⟨i₀, j₀, h0⟩ := empty
  let D := (∑ i, u i)*(∑ j, v j)
  have hU : 0 < ∑ i, u i :=
    lt_of_lt_of_le (lt_of_le_of_ne (hu i₀) (fun h => h0 (by rw [← h, zero_mul])))
      (Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i₀))
  have hV : 0 < ∑ j, v j :=
    lt_of_lt_of_le (lt_of_le_of_ne (hv j₀) (fun h => h0 (by rw [← h, mul_zero])))
      (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j₀))
  have hD : 0 < D := mul_pos hU hV
  have cell (i : I) (j : J) :
      ((N+1)*D) * (w i*u i*v j*r i j)^2 ≤
        2*C * (((P i*A i)*(Q j*B j))*(u i*v j)) := by
    by_cases hi : u i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    have h1 := mul_le_mul (alice i) (bob j)
      (mul_nonneg (mul_nonneg (by positivity) hU.le) (hv j))
      (mul_nonneg (mul_nonneg (by norm_num) hT) (hp i))
    have h2 : N*(∑ j, v j)*w i^2*u i * ((N+1)*(∑ i, u i)*v j) ≤
        N*(2*P i*Q j) := by
      refine h1.trans ?_
      calc
        _ = S*T*(2*P i*Q j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hST
          (mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hq j))
    apply le_of_mul_le_mul_left _ hN
    calc
      _ = (N*(∑ j, v j)*w i^2*u i * ((N+1)*(∑ i, u i)*v j)) *
          (u i*v j*(r i j)^2) := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (mul_nonneg (hu i) (hv j)) (sq_nonneg _))
      _ = _ := by rw [charge i j hi hj]; ring
  have h := aggregate (D := (N+1)*D) (K := 2*C)
    (p := fun t : I × J => w t.1*u t.1*v t.2*r t.1 t.2)
    (a := fun t => (P t.1*A t.1)*(Q t.2*B t.2)) (b := fun t => u t.1*v t.2)
    (by positivity) (by positivity)
    (fun t => mul_nonneg (hL _) (hR _)) (fun t => mul_nonneg (hu _) (hv _))
    (fun t => cell _ _)
  rw [productSum (fun i => P i*A i) (fun j => Q j*B j), productSum u v] at h
  apply le_of_mul_le_mul_right _ hD
  unfold D at *
  convert h using 1 <;> ring

end
end OneSided
end

/- Protocol -/
section
/-!
Finite public-transcript semantics of passive two-party protocols with adaptive
one-sided ANDs. A and B are the supports of the independent private tapes.
T indexes complete public transcripts, including message and call locations.
A local test checks the whole proposed transcript, including termination.
Alice's gate input is causal in the proposed received bits. Bob gets no bits.
The execution law is exact local consistency plus the primitive gate equations.
There are no artificial marks in either execution or the security definition.
-/

namespace OneSided
open OneSided.Geometry
noncomputable section

structure Protocol (m q : ℕ) (A B T : Type) where
  α : A → ℝ
  β : B → ℝ
  alice : V m × A → T → V q → Prop
  bob : V m × B → T → Prop
  ask : V m × A → T → V q → V q
  supply : V m × B → T → V q
  causal : ∀ a t o o' i, (∀ j < i, o j = o' j) → ask a t o i = ask a t o' i
  run : V m × A → V m × B → T × V q
  semantics : ∀ a b t o, run a b = (t, o) ↔
    alice a t o ∧ bob b t ∧ ∀ i, o i = (ask a t o i && supply b t i)
  decode : V m × A → T → V q → ℝ

namespace Protocol

variable {m q : ℕ} {A B T : Type}

section Privacy
variable [Fintype A] [Fintype B] [DecidableEq T] (P : Protocol m q A B T)

/-- At fixed Alice input and tape, the probability of her remaining view. -/
def seenA (a : V m × A) (t : T) (o : V q) (y : V m) : ℝ :=
  ∑ b : B, if P.run a (y,b) = (t,o) then P.β b else 0

/-- At fixed Bob input and tape, the probability of his remaining view. -/
def seenB (b : V m × B) (t : T) (x : V m) : ℝ :=
  ∑ a : A, if (P.run (x,a) b).1 = t then P.α a else 0

/-- Perfect fixed-tape privacy, with the binary inner product encoded as its sign. -/
structure Secure : Prop where
  αpos : ∀ a, 0 < P.α a
  βpos : ∀ b, 0 < P.β b
  αsum : ∑ a, P.α a = 1
  βsum : ∑ b, P.β b = 1
  correct : ∀ a b, P.decode a (P.run a b).1 (P.run a b).2 = W a.1 b.1
  privateA : ∀ a t o y y', W a.1 y = W a.1 y' → P.seenA a t o y = P.seenA a t o y'
  privateB : ∀ b t x x', P.seenB b t x = P.seenB b t x'

end Privacy

section Layer
variable [Fintype B] (ask : V m → V q) (supply : V m → B → V q)
  (decode : V m → V q → ℝ)

/-- The one-layer, deterministic-Alice, uniform-Bob special case. -/
def oneLayer : Protocol m q Unit B Unit where
  α := fun _ => 1
  β := fun _ => (Fintype.card B : ℝ)⁻¹
  alice := fun _ _ _ => True
  bob := fun _ _ => True
  ask := fun a _ _ => ask a.1
  supply := fun b _ => supply b.1 b.2
  causal := by intros; rfl
  run := fun a b => ((), fun i => ask a.1 i && supply b.1 b.2 i)
  semantics := by
    intro a b t o
    cases t
    simp only [Prod.mk.injEq, true_and]
    exact ⟨fun h i => congrFun h.symm i, fun h => (funext h).symm⟩
  decode := fun a _ o => decode a.1 o

theorem oneLayer_secure [Nonempty B]
    (correct : ∀ x y b, decode x (fun i => ask x i && supply y b i) = W x y)
    (privateA : ∀ x y y', W x y = W x y' → ∃ f : B ≃ B, ∀ b i,
      (ask x i && supply y b i) = (ask x i && supply y' (f b) i)) :
    (oneLayer ask supply decode).Secure := by
  have hp : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  constructor
  · intro a; exact zero_lt_one
  · intro b; exact inv_pos.mpr hp
  · simp [oneLayer]
  · simp [oneLayer, hp.ne']
  · intro a b; exact correct a.1 b.1 b.2
  · intro a t o y y' hy
    obtain ⟨f, hf⟩ := privateA a.1 y y' hy
    unfold seenA
    refine Fintype.sum_equiv f _ _ ?_
    intro b
    simp only [oneLayer, funext (hf b)]
    rfl
  · intro b t x x'
    cases t
    simp [seenB, oneLayer]

end Layer
end Protocol
end
end OneSided
end

/- UpperCover -/
section
/-!
Translation covering. Each new generator squares the fraction of uncovered
points. A left inverse on a quotient then supplies the encoder matrix.
-/

namespace OneSided.Upper
noncomputable section
open Finset Module
open scoped Classical

variable {q m : ℕ}

private def trim (U : Finset (V q)) (v : V q) : Finset (V q) :=
  U.filter fun x => x - v ∈ U

private theorem trim_some (U : Finset (V q)) :
    ∃ v : V q, (trim U v).card * 2^q ≤ U.card ^ 2 := by
  have e : (∑ v : V q, (trim U v).card) = U.card ^ 2 := by
    simp only [trim, card_filter]
    rw [Finset.sum_comm]
    have each (x : V q) : (∑ v : V q, if x - v ∈ U then (1:ℕ) else 0) = U.card := by
      calc
        _ = ∑ w : V q, if w ∈ U then (1:ℕ) else 0 :=
          Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
        _ = _ := by simp
    simp [each, sq]
  have h : (∑ v : V q, (trim U v).card * 2^q) ≤ ∑ _v : V q, U.card ^ 2 := by
    rw [← Finset.sum_mul, e, sum_const, card_univ, cardV, smul_eq_mul, Nat.mul_comm]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le univ_nonempty h
  exact ⟨v,hv⟩

private def holes (G : Finset (V q)) (W : Submodule K (V q)) : Finset (V q) :=
  univ.filter fun x => ¬ ∃ z ∈ G, x - z ∈ W

private theorem holes_step (G : Finset (V q)) (W : Submodule K (V q)) :
    ∃ W' : Submodule K (V q), finrank K W' ≤ finrank K W + 1 ∧
      (holes G W').card * 2^q ≤ (holes G W).card ^ 2 := by
  obtain ⟨v,hv⟩ := trim_some (holes G W)
  let W' := W ⊔ Submodule.span K {v}
  have le : W ≤ W' := le_sup_left
  have mem : v ∈ W' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  refine ⟨W', ?_, ?_⟩
  · by_cases h : v ∈ W
    · have hl : Submodule.span K {v} ≤ W :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
      have eq : W' = W := sup_eq_left.mpr hl
      rw [eq]
      omega
    · exact le_of_eq (Submodule.finrank_sup_span_singleton h)
  have sub : holes G W' ⊆ trim (holes G W) v := by
    intro x hx
    have hn := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · rintro ⟨z,hz,h⟩
      exact hn ⟨z,hz,le h⟩
    · rintro ⟨z,hz,h⟩
      exact hn ⟨z,hz,by
        rw [show x - z = (x - v - z) + v by abel]
        exact W'.add_mem (le h) mem⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans hv

private theorem holes_bound (G : Finset (V q)) (d : ℕ) :
    ∃ W : Submodule K (V q), finrank K W ≤ d ∧
      (holes G W).card * Real.exp (G.card * (2:ℝ)^d / 2^q) ≤ 2^q := by
  have hp : (0:ℝ) < 2^q := by positivity
  induction d with
  | zero =>
    refine ⟨⊥, by simp, ?_⟩
    have e : holes G ⊥ = univ \ G := by
      ext x
      simp [holes, sub_eq_zero]
    have h : G.card ≤ 2^q := by simpa [cardV] using (card_le_univ G)
    rw [e, card_sdiff_of_subset (subset_univ G), card_univ, cardV,
      Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, pow_zero, mul_one]
    rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    have h₁ := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-(G.card / (2:ℝ)^q))) hp.le
    exact le_trans (by field_simp; linarith) h₁
  | succ d ih =>
    obtain ⟨W,hW,h⟩ := ih
    obtain ⟨U,hU,hstep⟩ := holes_step G W
    refine ⟨U, hU.trans (Nat.succ_le_succ hW), ?_⟩
    have hst : (holes G U).card * (2:ℝ)^q ≤ (holes G W).card ^ 2 := by
      exact_mod_cast hstep
    let a := G.card * (2:ℝ)^d / 2^q
    rw [show G.card * (2:ℝ)^(d+1) / 2^q = a + a by unfold a; ring,
        Real.exp_add]
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ((holes G U).card * (2:ℝ)^q) * (Real.exp a)^2 := by ring
      _ ≤ ((holes G W).card:ℝ)^2 * (Real.exp a)^2 :=
        mul_le_mul_of_nonneg_right hst (sq_nonneg _)
      _ = ((holes G W).card * Real.exp a)^2 := (mul_pow _ _ _).symm
      _ ≤ ((2:ℝ)^q)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := sq _

/-- The full translation-cover argument, including the passage to a
surjective linear map on the quotient. -/
theorem onto_of_many (G : Finset (V q)) (hq : 0 < q) (hm : q * 2^m ≤ G.card) :
    ∃ A : V q →ₗ[K] V m, ∀ x, ∃ z ∈ G, A z = x := by
  have mq : m ≤ q := by
    have hG : G.card ≤ 2^q := by simpa [cardV] using card_le_univ G
    apply (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp
    exact le_trans (by simpa using Nat.mul_le_mul_right (2^m) hq) (hm.trans hG)
  obtain ⟨W,hW,h⟩ := holes_bound G (q-m)
  have large : (2:ℝ)^q < Real.exp (G.card * (2:ℝ)^(q-m) / 2^q) := by
    have hh : (q:ℝ) * 2^m ≤ G.card := by exact_mod_cast hm
    calc
      _ < (Real.exp 1)^q := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
        (by norm_num) hq.ne'
      _ = Real.exp q := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by positivity)]
        calc
          _ = ((q:ℝ) * 2^m) * 2^(q-m) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le mq]
          _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have all (x : V q) : ∃ z ∈ G, x - z ∈ W := by
    by_contra hx
    have hpos : 1 ≤ (holes G W).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hre : (1:ℝ) ≤ (holes G W).card := by exact_mod_cast hpos
    exact large.not_ge (le_trans (le_mul_of_one_le_left (Real.exp_pos _).le hre) h)
  have hdim : finrank K (V m) ≤ finrank K (V q ⧸ W) := by
    have htotal := W.finrank_quotient_add_finrank
    have dim (n : ℕ) : finrank K (V n) = n := by simp [V]
    rw [dim] at htotal ⊢
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g.comp W.mkQ, fun x => ?_⟩
  obtain ⟨u,hu⟩ := W.mkQ_surjective (f x)
  obtain ⟨z,hz,hw⟩ := all u
  have hqz : W.mkQ u = W.mkQ z := (Submodule.Quotient.eq W).mpr hw
  refine ⟨z,hz,?_⟩
  rw [LinearMap.comp_apply, ← hqz, hu]
  exact DFunLike.congr_fun hg x


end
end OneSided.Upper
end

/- ProtocolReplay -/
section
/-! Local mark tests, their likelihood identity, and replay for the entire adaptive execution. -/

namespace OneSided
open OneSided.Geometry
noncomputable section

namespace Marks

abbrev Label := Option Bool
abbrev String (q : ℕ) := Fin q → Label

def testA (a o : Bool) : Label → Prop
  | none => a = false ∧ o = false
  | some d => o = (a && d)

def testB (b : Bool) : Label → Prop
  | none => True
  | some d => b = d

def actual (a b : Bool) : Label → ℝ
  | none => if a then 0 else 1/2
  | some d => if b = d then (if a then 1 else 1/2) else 0

def predictA (a o : Bool) : Label → ℝ
  | none => if a then 0 else 1/2
  | some d => if a then (if o = d then 1 else 0) else 1/4

def predictB (b : Bool) : Label → ℝ
  | none => 1/3
  | some d => if b = d then 2/3 else 0

theorem mark_replay (a b o : Bool) (l : Label) :
    testA a o l ∧ testB b l ↔ o = (a && b) ∧ actual a b l ≠ 0 := by
  cases l with
  | none => cases a <;> cases b <;> cases o <;> norm_num [testA, testB, actual]
  | some d => cases a <;> cases b <;> cases o <;> cases d <;>
      norm_num [testA, testB, actual]

theorem mark_cost (a b o : Bool) (l : Label) (hA : testA a o l) (hB : testB b l) :
    actual a b l ^ 2 = (3/2:ℝ) * predictA a o l * predictB b l := by
  cases l with
  | none => cases a <;> cases b <;> cases o <;>
      norm_num [testA, testB, actual, predictA, predictB] at *
  | some d => cases a <;> cases b <;> cases o <;> cases d <;>
      norm_num [testA, testB, actual, predictA, predictB] at *

variable {q : ℕ}

def R (a b : V q) (l : String q) : ℝ := ∏ i, actual (a i) (b i) (l i)
def L (a o : V q) (l : String q) : ℝ := ∏ i, predictA (a i) (o i) (l i)
def K (b : V q) (l : String q) : ℝ := ∏ i, predictB (b i) (l i)

theorem sumR (a b : V q) : ∑ l, R a b l = 1 := by
  unfold R
  rw [← Fintype.prod_sum (fun i d => actual (a i) (b i) d)]
  apply Finset.prod_eq_one
  intro i _
  cases a i <;> cases b i <;> norm_num [Fintype.sum_option, Fintype.sum_bool, actual]

theorem sumL (a o : V q) : ∑ l, L a o l = 1 := by
  unfold L
  rw [← Fintype.prod_sum (fun i d => predictA (a i) (o i) d)]
  apply Finset.prod_eq_one
  intro i _
  cases a i <;> cases o i <;> norm_num [Fintype.sum_option, Fintype.sum_bool, predictA]

theorem sumK (b : V q) : ∑ l, K b l = 1 := by
  unfold K
  rw [← Fintype.prod_sum (fun i d => predictB (b i) d)]
  apply Finset.prod_eq_one
  intro i _
  cases b i <;> norm_num [Fintype.sum_option, Fintype.sum_bool, predictB]

theorem L_nonneg (a o : V q) (l : String q) : 0 ≤ L a o l := by
  apply Finset.prod_nonneg
  intro i _
  cases l i <;> simp only [predictA] <;> split_ifs <;> norm_num

theorem K_nonneg (b : V q) (l : String q) : 0 ≤ K b l := by
  apply Finset.prod_nonneg
  intro i _
  cases l i <;> simp only [predictB] <;> (try split_ifs) <;> norm_num

theorem R_nonneg (a b : V q) (l : String q) : 0 ≤ R a b l := by
  apply Finset.prod_nonneg
  intro i _
  cases l i <;> simp only [actual] <;> split_ifs <;> norm_num

theorem replay (a b o : V q) (l : String q) :
    (∀ i, testA (a i) (o i) (l i)) ∧ (∀ i, testB (b i) (l i)) ↔
    (∀ i, o i = (a i && b i)) ∧ R a b l ≠ 0 := by
  simp only [R, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  rw [← forall_and, ← forall_and]
  exact forall_congr' fun i => mark_replay _ _ _ _

theorem cost (a b o : V q) (l : String q)
    (hA : ∀ i, testA (a i) (o i) (l i)) (hB : ∀ i, testB (b i) (l i)) :
    R a b l ^ 2 = (3/2:ℝ)^q * L a o l * K b l := by
  unfold R L K
  rw [← Finset.prod_pow]
  simp_rw [fun i => mark_cost _ _ _ _ (hA i) (hB i), Finset.prod_mul_distrib]
  simp [div_pow]

end Marks

namespace Protocol

variable {m q : ℕ} {A B T : Type} (P : Protocol m q A B T)

/-- A proposed Alice view includes the entire vector of answers. -/
abbrev Left (m q : ℕ) (A : Type) := (V m × A) × V q
abbrev Right (m : ℕ) (B : Type) := V m × B
abbrev Desc (q : ℕ) (T : Type) := T × Marks.String q

def leftOK (z : Desc q T) (i : Left m q A) : Prop :=
  P.alice i.1 z.1 i.2 ∧ ∀ k, Marks.testA (P.ask i.1 z.1 i.2 k) (i.2 k) (z.2 k)

def rightOK (z : Desc q T) (j : Right m B) : Prop :=
  P.bob j z.1 ∧ ∀ k, Marks.testB (P.supply j z.1 k) (z.2 k)

def real (z : Desc q T) (i : Left m q A) (j : Right m B) :=
  Marks.R (P.ask i.1 z.1 i.2) (P.supply j z.1) z.2

def predA (z : Desc q T) (i : Left m q A) :=
  Marks.L (P.ask i.1 z.1 i.2) i.2 z.2

def predB (z : Desc q T) (j : Right m B) :=
  Marks.K (P.supply j z.1) z.2

/-- Exact Cartesian replay. No assumptions on correlations of successive gate inputs. -/
theorem replay_iff (z : Desc q T) (i : Left m q A) (j : Right m B) :
    P.leftOK z i ∧ P.rightOK z j ↔ P.run i.1 j = (z.1,i.2) ∧ P.real z i j ≠ 0 := by
  rw [P.semantics]
  unfold leftOK rightOK real
  have h := Marks.replay (P.ask i.1 z.1 i.2) (P.supply j z.1) i.2 z.2
  tauto

theorem cost (z : Desc q T) (i : Left m q A) (j : Right m B)
    (hi : P.leftOK z i) (hj : P.rightOK z j) :
    P.real z i j ^ 2 = (3/2:ℝ)^q * P.predA z i * P.predB z j :=
  Marks.cost _ _ _ _ hi.2 hj.2

/-- Causality reconstructs a unique Alice answer vector from the marks
even in the absence of any surviving Bob record. -/
theorem unique_answers (z : Desc q T) (a : V m × A) (u v : V q)
    (hu : P.leftOK z (a,u)) (hv : P.leftOK z (a,v)) : u = v := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ha := P.causal a z.1 u v i ih
    have h1 : Marks.testA (P.ask a z.1 u i) (u i) (z.2 i) := hu.2 i
    have h2 : Marks.testA (P.ask a z.1 v i) (v i) (z.2 i) := hv.2 i
    rw [ha] at h1
    cases h : z.2 i <;> rw [h] at h1 h2 <;> simp only [Marks.testA] at h1 h2 <;>
      grind

end Protocol
end
end OneSided
end

/- UpperCode -/
section
/-!
Construct the actual AND protocol. The Bob seed is a uniformly random binary
linear functional, and the seed permutation in the privacy proof is translation.
-/

namespace OneSided.Upper
noncomputable section
open Finset
open scoped Classical

variable {q k r m : ℕ}

private theorem two_values (a : K) : a = 0 ∨ a = 1 := by
  revert a
  decide

private def bit (b : Bool) : K := if b then 1 else 0
private def flag (a : K) : Bool := decide (a = 1)

private theorem bit_flag (a : K) : bit (flag a) = a := by
  rcases two_values a with rfl|rfl <;> simp [bit, flag]

private def sign (a : K) : ℝ := if a = 0 then 1 else -1

private theorem sign_add (x y : K) : sign (x + y) = sign x * sign y := by
  have h : (1:K) + 1 = 0 := by decide
  rcases two_values x with rfl|rfl <;> rcases two_values y with rfl|rfl <;>
    simp [sign, h]

private theorem sign_inj : Function.Injective sign := by
  intro x y
  rcases two_values x with rfl|rfl <;> rcases two_values y with rfl|rfl <;>
    norm_num [sign]

private theorem sign_sum {ι : Type} (s : Finset ι) (f : ι → K) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, sign_add, ih]

def vector (x : Geometry.V m) : V m := fun i => bit (x i)

def eval (y : Geometry.V m) : V m →ₗ[K] K where
  toFun x := ∑ i, x i * bit (y i)
  map_add' := by intros; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; simp [mul_sum, mul_assoc]

private theorem sign_eval (x y : Geometry.V m) :
    sign (eval y (vector x)) = Geometry.W x y := by
  change sign (∑ i, bit (x i) * bit (y i)) = _
  rw [sign_sum, Geometry.W]
  apply prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> norm_num [Geometry.factor, bit, sign]

private def basis (i : Fin q) : V q := Pi.single i 1

private theorem word_sum (s : Finset (Fin q)) : word s = ∑ i ∈ s, basis i := by
  funext j
  simp [word, basis, Finset.sum_apply, Pi.single_apply]

private def restrictTo (s : Finset (Fin q)) : V q →ₗ[K] V q where
  toFun u i := if i ∈ s then u i else 0
  map_add' := by
    intro x y
    funext i
    by_cases h : i ∈ s <;> simp [h]
  map_smul' := by
    intro a x
    funext i
    by_cases h : i ∈ s <;> simp [h]

private theorem restrict_basis (s : Finset (Fin q)) (i : Fin q) (hi : i ∈ s) :
    restrictTo s (basis i) = basis i := by
  funext j
  by_cases e : j = i
  · subst j; simp [restrictTo, hi]
  · simp [restrictTo, basis, e]

private theorem restrict_word (s : Finset (Fin q)) (v : V q) :
    ∃ t ⊆ s, restrictTo s v = word t := by
  refine ⟨s.filter fun i => v i = 1, filter_subset _ _, ?_⟩
  funext j
  by_cases h : j ∈ s
  · rcases two_values (v j) with e|e <;> simp [restrictTo, word, h, e]
  · simp [restrictTo, word, h]

private theorem factor_linear (L : V q →ₗ[K] K) (R : Check q r)
    (h : R.ker ≤ L.ker) :
    ∃ b : V r →ₗ[K] K, ∀ v, b (R v) = L v := by
  have sur := LinearMap.range_eq_top.mp R.range_rangeRestrict
  have he : R.rangeRestrict.ker ≤ L.ker := by rw [LinearMap.ker_rangeRestrict]; exact h
  let f := LinearMap.liftOfSurjective sur ⟨L,he⟩
  obtain ⟨b,hb⟩ := LinearMap.exists_extend f
  refine ⟨b, fun v => ?_⟩
  change (b.comp R.range.subtype) (R.rangeRestrict v) = _
  rw [hb]
  exact LinearMap.equivOfSurjective_apply sur he

/-- Any even-parity offset on a good support can be absorbed into the mask. -/
theorem absorb {H : Check q r} {s : Finset (Fin q)} (hs : good H s)
    (L : V q →ₗ[K] K) (hl : L (word s) = 0) :
    ∃ b : V r →ₗ[K] K, ∀ i ∈ s, b (H (basis i)) = L (basis i) := by
  have hk : (H.comp (restrictTo s)).ker ≤ (L.comp (restrictTo s)).ker := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
    obtain ⟨t,ht,he⟩ := restrict_word s v
    rw [he] at hv ⊢
    rcases hs.2 t ht hv with rfl | rfl
    · simp [word_sum]
    · exact hl
  obtain ⟨b,hb⟩ := factor_linear _ _ hk
  refine ⟨b, fun i hi => ?_⟩
  simpa only [LinearMap.comp_apply, restrict_basis s i hi] using hb (basis i)

private def query (s : Finset (Fin q)) : Geometry.V q :=
  fun i => decide (i ∈ s)

private def sent (L : V q →ₗ[K] K) : Geometry.V q :=
  fun i => flag (L (basis i))

private def decode (_ : Geometry.V m) (o : Geometry.V q) : ℝ :=
  sign (∑ i, bit (o i))

private theorem read_parity (s : Finset (Fin q)) (L : V q →ₗ[K] K) (x : Geometry.V m) :
    decode x (fun i => query s i && sent L i) = sign (L (word s)) := by
  unfold decode
  congr 1
  rw [word_sum, map_sum]
  have e (i : Fin q) : bit (query s i && sent L i) =
      if i ∈ s then L (basis i) else 0 := by
    by_cases hi : i ∈ s
    · simp [query, sent, hi, bit_flag]
    · simp [query, hi, bit]
  simp_rw [e]
  rw [← Finset.sum_filter]
  simp

private def payload (H : Check q r) (A : V q →ₗ[K] V m)
    (y : Geometry.V m) (b : V r →ₗ[K] K) : V q →ₗ[K] K :=
  (eval y).comp A + b.comp H

private theorem hide {H : Check q r} (A : V q →ₗ[K] V m)
    (x y y' : Geometry.V m) (h : Geometry.W x y = Geometry.W x y')
    {s : Finset (Fin q)} (hs : good H s) (ha : A (word s) = vector x) :
    ∃ f : (V r →ₗ[K] K) ≃ (V r →ₗ[K] K), ∀ b i,
      (query s i && sent (payload H A y b) i) =
      (query s i && sent (payload H A y' (f b)) i) := by
  have he : eval y (vector x) = eval y' (vector x) :=
    sign_inj (by rw [sign_eval, sign_eval, h])
  let L := (eval y).comp A - (eval y').comp A
  have hl : L (word s) = 0 := by simp [L, ha, he]
  obtain ⟨d, hd⟩ := absorb hs L hl
  refine ⟨Equiv.addRight d, fun b i => ?_⟩
  by_cases hi : i ∈ s
  · have hd' := hd i hi
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply] at hd'
    have hp : payload H A y b (basis i) =
        payload H A y' (b + d) (basis i) := by
      simp only [payload, LinearMap.add_apply, LinearMap.comp_apply, hd']
      abel
    change (query s i && flag (payload H A y b (basis i))) =
      (query s i && flag (payload H A y' (b + d) (basis i)))
    rw [hp]
  · simp [query, hi]

/-- The restricted nonadaptive model. No ordinary messages, deterministic
Alice queries, a finite uniform Bob seed, and an arbitrary local decoder. -/
def Layer (m q : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B)
    (ask : Geometry.V m → Geometry.V q)
    (supply : Geometry.V m → B → Geometry.V q)
    (decode : Geometry.V m → Geometry.V q → ℝ),
    (Protocol.oneLayer ask supply decode).Secure

/-- Existence after forgetting the nonadaptive form. -/
def Achievable (m q : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (P : Protocol m q Unit B Unit), P.Secure

theorem Layer.achievable (h : Layer m q) : Achievable m q := by
  obtain ⟨B,fin,ask,supply,decoder,hs⟩ := h
  exact ⟨B,fin,Protocol.oneLayer ask supply decoder,hs⟩

attribute [local instance] homFintype

theorem protocol_of_code (H : Check q r) (A : V q →ₗ[K] V m)
    (hc : ∀ x, ∃ s, good H s ∧ A (word s) = x) : Layer m q := by
  choose support hgood hA using hc
  let ask := fun x : Geometry.V m => query (support (vector x))
  let supply := fun y b => sent (payload H A y b)
  refine ⟨V r →ₗ[K] K, inferInstance,
    ask, supply, decode, Protocol.oneLayer_secure _ _ _ ?_ ?_⟩
  · intro x y b
    unfold ask supply
    rw [read_parity, payload, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hA, (hgood _).1, map_zero, add_zero, sign_eval]
  · intro x y y' h
    exact hide A x y y' h (hgood _) (hA _)

/-- Finite sufficient condition, with no assumed matrix or covering. -/
theorem finite_upper (q k m : ℕ) (hq : 0 < q) (hk : 0 < k)
    (h : (q * 2^m) * (2 * 2^k) ≤ q.choose k) : Layer m q := by
  obtain ⟨H,G,goodG,hG⟩ := many_good q k hk
  obtain ⟨A,hA⟩ := onto_of_many G hq
    (Nat.le_of_mul_le_mul_right (h.trans hG) (by positivity))
  refine protocol_of_code H A fun x => ?_
  obtain ⟨z,hz,hx⟩ := hA x
  obtain ⟨s,hs,rfl⟩ := goodG z hz
  exact ⟨s,hs,hx⟩


end
end OneSided.Upper
end

/- LowerPrivacy -/
section
/-! The input-count, privacy and support estimates for each marked transcript. -/
namespace OneSided
open OneSided.Geometry
noncomputable section
open scoped Classical

namespace Geometry

variable {m : ℕ}
def blank (m : ℕ) : V m := fun _ => false
def weight (x : V m) : ℝ := 1 + if x = blank m then 1 else 0

theorem weight_pos (x : V m) : 0 < weight x := by
  unfold weight
  split <;> norm_num

theorem weight_sum (m : ℕ) : ∑ x : V m, weight x = (2:ℝ)^m + 1 := by
  simp [weight, Finset.sum_add_distrib, V]

theorem blank_W (y : V m) : W (blank m) y = 1 := by
  simp [W, factor, blank]

theorem row_sum (x : V m) : ∑ y : V m, W x y =
    if x = blank m then (2:ℝ)^m else 0 := by
  simpa only [blank_W, mul_one] using ortho x (blank m)

/-- The output fiber has size 2^m w(x)/2. A function constant on each
output fiber has enough total mass to cover that multiplicity. -/
theorem fiber (x : V m) (f : V m → ℝ) (hf : ∀ y, 0 ≤ f y)
    (priv : ∀ y y', W x y = W x y' → f y = f y') (y₀ : V m) :
    (2:ℝ)^m * weight x * f y₀ ≤ 2 * ∑ y, f y := by
  have hsum : ∑ y, (1 + W x y * W x y₀) = (2:ℝ)^m * weight x := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, row_sum]
    by_cases h : x = blank m
    · subst x
      simp [weight, V, blank_W]
      ring
    · simp [weight, h, V]
  rw [← hsum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : W x y = W x y₀
  · rw [priv y y₀ h, h, square]
    exact le_of_eq (by ring)
  have h' : 1 + W x y * W x y₀ = 0 := by
    have hz : (W x y - W x y₀) * (W x y + W x y₀) = 0 := by
      linear_combination square x y - square x y₀
    have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
    linear_combination (W x y) * hh - square x y
  rw [h', zero_mul]
  exact mul_nonneg (by norm_num) (hf y)

end Geometry

namespace Protocol

variable {m q : ℕ} {A B T : Type} (P : Protocol m q A B T)

def X [Fintype A] (z : Desc q T) : Finset (V m) :=
  Finset.univ.filter fun x => ∃ a o, P.leftOK z ((x,a),o)

def Y [Fintype B] (z : Desc q T) : Finset (V m) :=
  Finset.univ.filter fun y => ∃ b, P.rightOK z (y,b)

def u (z : Desc q T) (i : Left m q A) : ℝ :=
  if P.leftOK z i then P.α i.1.2 else 0

def v (z : Desc q T) (j : Right m B) : ℝ :=
  if P.rightOK z j then P.β j.2 else 0

variable [Fintype A] [Fintype B] [DecidableEq T]

def marginalA (t : T) (i : Left m q A) : ℝ :=
  weight i.1.1 * P.α i.1.2 * ∑ y, P.seenA i.1 t i.2 y

def marginalB (t : T) (j : Right m B) : ℝ :=
  P.β j.2 * ∑ x, weight x * P.seenB j t x

variable (hs : P.Secure)

include hs in
lemma u_nn (z : Desc q T) (i : Left m q A) : 0 ≤ P.u z i := by
  unfold u
  split
  · exact (hs.αpos _).le
  · exact le_rfl

include hs in
lemma v_nn (z : Desc q T) (j : Right m B) : 0 ≤ P.v z j := by
  unfold v
  split
  · exact (hs.βpos _).le
  · exact le_rfl

include hs in
lemma seenA_nn (a : V m × A) (t : T) (o : V q) (y : V m) : 0 ≤ P.seenA a t o y :=
  Finset.sum_nonneg fun b _ => ite_nonneg (hs.βpos b).le le_rfl

include hs in
lemma seenB_nn (b : Right m B) (t : T) (x : V m) : 0 ≤ P.seenB b t x :=
  Finset.sum_nonneg fun a _ => ite_nonneg (hs.αpos a).le le_rfl

include hs in
lemma marginalA_nn (t : T) (i : Left m q A) : 0 ≤ P.marginalA t i :=
  mul_nonneg (mul_nonneg (weight_pos _).le (hs.αpos _).le)
    (Finset.sum_nonneg fun _ _ => P.seenA_nn hs _ _ _ _)

include hs in
lemma marginalB_nn (t : T) (j : Right m B) : 0 ≤ P.marginalB t j :=
  mul_nonneg (hs.βpos _).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _).le (P.seenB_nn hs _ _ _))

include hs in
lemma decoder_replay (z : Desc q T) (i : Left m q A) (j : Right m B)
    (hi : P.leftOK z i) (hj : P.rightOK z j) :
    P.decode i.1 z.1 i.2 = W i.1.1 j.1 := by
  have h := hs.correct i.1 j
  rw [((P.replay_iff z i j).mp ⟨hi,hj⟩).1] at h
  exact h

include hs in
theorem dimension (z : Desc q T) :
    ((P.X z).card:ℝ) * (P.Y z).card ≤ (2:ℝ)^m := by
  apply Geometry.rectangle
  intro x hx y hy t ht
  obtain ⟨a,o,ha⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨d,hd⟩ := (Finset.mem_filter.mp ht).2
  exact (P.decoder_replay hs z ((x,a),o) (y,b) ha hb).symm.trans
    (P.decoder_replay hs z ((x,a),o) (t,d) ha hd)

include hs in
lemma left_view_cover (z : Desc q T) (i : Left m q A) (hi : P.leftOK z i) :
    ∑ j, P.v z j ≤ ∑ y ∈ P.Y z, P.seenA i.1 z.1 i.2 y := by
  unfold Y
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y _ => ?_
  split
  · refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : P.rightOK z (y,b)
    · have hr := ((P.replay_iff z i (y,b)).mp ⟨hi,hb⟩).1
      simp [v, hb, hr]
    · rw [v, ite_eq_right hb]
      split
      · exact (hs.βpos b).le
      · exact le_rfl
  · rename_i h
    exact le_of_eq (Finset.sum_eq_zero fun b _ =>
      ite_eq_right (show ¬ P.rightOK z (y,b) from fun hb => h ⟨b,hb⟩))

include hs in
lemma right_view_cover (z : Desc q T) (j : Right m B) (hj : P.rightOK z j) :
    ∑ i, P.u z i ≤ ∑ x ∈ P.X z, P.seenB j z.1 x := by
  unfold X
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · refine Finset.sum_le_sum fun a _ => ?_
    calc
      _ ≤ ∑ o : V q, if P.run (x,a) j = (z.1,o) then P.α a else 0 := by
        refine Finset.sum_le_sum fun o _ => ?_
        by_cases hv : P.leftOK z ((x,a),o)
        · have hr := ((P.replay_iff z ((x,a),o) j).mp ⟨hv,hj⟩).1
          change P.run (x,a) j = (z.1,o) at hr
          simp [u, hv, hr]
        · rw [u, ite_eq_right hv]
          split
          · exact (hs.αpos a).le
          · exact le_rfl
      _ = _ := by
        obtain ⟨t,o,hr⟩ : ∃ t o, P.run (x,a) j = (t,o) := ⟨_,_,rfl⟩
        by_cases h : t = z.1 <;> simp [hr,h]
  · rename_i h
    exact le_of_eq (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun o _ =>
      ite_eq_right (show ¬ P.leftOK z ((x,a),o) from fun ha => h ⟨a,o,ha⟩))


include hs in
theorem alice_bound (z : Desc q T) (i : Left m q A) :
    (2:ℝ)^m * (∑ j, P.v z j) * weight i.1.1 ^ 2 * P.u z i ≤
    2 * (P.Y z).card * P.marginalA z.1 i := by
  by_cases hi : P.leftOK z i
  · have hf (y : V m) := fiber i.1.1 (P.seenA i.1 z.1 i.2)
      (P.seenA_nn hs i.1 z.1 i.2) (hs.privateA i.1 z.1 i.2) y
    have hw := weight_pos i.1.1
    have h := mul_le_mul_of_nonneg_left (P.left_view_cover hs z i hi)
      (show 0 ≤ (2:ℝ)^m * weight i.1.1 by positivity)
    have h1 : (2:ℝ)^m * weight i.1.1 * (∑ j, P.v z j) ≤
        (P.Y z).card * (2 * ∑ y, P.seenA i.1 z.1 i.2 y) := by
      refine h.trans ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum (s := P.Y z) fun y _ => hf y).trans_eq (by simp)
    calc
      _ = ((2:ℝ)^m * weight i.1.1 * (∑ j, P.v z j)) *
         (weight i.1.1 * P.α i.1.2) := by simp only [u, hi, ↓reduceIte]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg hw.le (hs.αpos _).le)
      _ = _ := by unfold marginalA; ring
  · rw [u, ite_eq_right hi, mul_zero]
    exact mul_nonneg (by positivity) (P.marginalA_nn hs _ _)

include hs in
theorem bob_bound (z : Desc q T) (j : Right m B) :
    ((2:ℝ)^m+1) * (∑ i, P.u z i) * P.v z j ≤
    (P.X z).card * P.marginalB z.1 j := by
  by_cases hj : P.rightOK z j
  · have h := mul_le_mul_of_nonneg_left (P.right_view_cover hs z j hj)
      (show 0 ≤ (2:ℝ)^m + 1 by positivity)
    have h1 : ((2:ℝ)^m+1) * (∑ i, P.u z i) ≤
        (P.X z).card * ∑ x, weight x * P.seenB j z.1 x := by
      refine h.trans ?_
      rw [Finset.mul_sum]
      have eqn (x : V m) : ((2:ℝ)^m+1) * P.seenB j z.1 x =
          ∑ x', weight x' * P.seenB j z.1 x' := by
        rw [← weight_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by rw [hs.privateB j z.1 x x']
      simp_rw [eqn]
      simp
    rw [v, ite_eq_left hj]
    exact (mul_le_mul_of_nonneg_right h1 (hs.βpos _).le).trans_eq (by
      unfold marginalB; ring)
  · rw [v, ite_eq_right hj, mul_zero]
    exact mul_nonneg (by positivity) (P.marginalB_nn hs _ _)

end Protocol
end
end OneSided
end

/- Upper -/
section
/-! Quantitative, unconditional worst-case upper bound for inner product. -/

namespace OneSided.Upper
noncomputable section
open Real

/-- A sufficient condition in natural logarithms at a multiple of three. -/
theorem logarithmic (k m : ℕ) (hk : 0 < k)
    (h : m * log 2 + 3/2 * log (3*k:ℕ) + log 6 ≤ (3*k:ℕ) * log (3/2)) :
    Layer m (3*k) := by
  apply finite_upper _ k _ (by positivity) hk
  apply enough k m hk
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_sqrt (by positivity), log_pow, log_pow]
  linarith

private theorem log_third : (1:ℝ)/3 ≤ log (3/2) := by
  have h := log_le_sub_one_of_pos (show 0 < ((3:ℝ)/2)⁻¹ by norm_num)
  rw [log_inv] at h
  norm_num at h
  linarith

/-- The ceiling adds fewer than three calls. The coarse linear estimate
lets us replace log(q) by log(m) plus an absolute constant. -/
private theorem choose_width (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧
      m * log 2 + 3/2 * log (3*k:ℕ) + log 6 ≤ (3*k:ℕ) * log (3/2) ∧
      ((3*k:ℕ):ℝ) ≤ (m * log 2 + 3/2 * log m + 20 * log 2) / log (3/2) + 3 := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by positivity
  have pos : 0 < log (3/2) := log_pos (by norm_num)
  have pos2 : 0 < log 2 := log_pos (by norm_num)
  have p1 : 0 ≤ log m := log_nonneg m1
  let total := m * log 2 + 3/2 * log m + 20 * log 2
  let k := ⌈total / log (3/2) / 3⌉₊
  have totpos : 0 < total := by unfold total; positivity
  have lo : total / log (3/2) / 3 ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) < total / log (3/2) / 3 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by
    have aux : (0:ℝ) < k := lt_of_lt_of_le (by positivity) lo
    exact_mod_cast aux
  have width : ((3*k:ℕ):ℝ) ≤ total / log (3/2) + 3 := by
    push_cast
    linarith
  refine ⟨k,hk,?_,width⟩
  have need : total ≤ (3*k:ℕ) * log (3/2) := by
    rw [← div_le_iff₀ pos]
    push_cast
    linarith
  have h2 : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have coarse : total / log (3/2) ≤ 70 * m := by
    rw [div_le_iff₀ pos]
    unfold total
    linarith [mul_le_mul_of_nonneg_left h2 mp.le, log_le_sub_one_of_pos mp,
      mul_le_mul_of_nonneg_left log_third mp.le]
  have w : ((3*k:ℕ):ℝ) ≤ 2^7 * (m:ℝ) := by linarith
  have hlog := Real.log_le_log (show (0:ℝ) < (3*k:ℕ) by positivity) w
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have h6 := Real.log_le_log (show (0:ℝ) < 6 by norm_num)
    (show (6:ℝ) ≤ 2^3 by norm_num)
  rw [log_pow] at h6
  apply le_trans _ need
  unfold total
  norm_num only [Nat.cast_ofNat] at hlog h6
  linarith

/-- All positive input lengths, no code or protocol hypotheses.
The natural-log expression equals
(m + (3/2) log₂ m + 20) / log₂(3/2) + 3. -/
theorem layer_upper (m : ℕ) (hm : 0 < m) :
    ∃ q, Layer m q ∧ (q:ℝ) ≤
      ((m:ℝ) * Real.log 2 + 3/2 * Real.log m + 20 * Real.log 2) / Real.log (3/2) + 3 := by
  obtain ⟨k,hk,h,w⟩ := choose_width m hm
  exact ⟨3*k, logarithmic k m hk h, w⟩

theorem upper (m : ℕ) (hm : 0 < m) :
    ∃ q, Achievable m q ∧ (q:ℝ) ≤
      ((m:ℝ) * Real.log 2 + 3/2 * Real.log m + 20 * Real.log 2) / Real.log (3/2) + 3 := by
  obtain ⟨q,hq,h⟩ := layer_upper m hm
  exact ⟨q, hq.achievable, h⟩



end
end OneSided.Upper
end

/- LowerMass -/
section
/-! All three global sums are derived from the execution function, independent
tape laws, and local mark distributions. They are unnormalized by N(N+1). -/
namespace OneSided.Protocol
open OneSided.Geometry
noncomputable section
open scoped Classical

variable {m q : ℕ} {A B T : Type} (P : Protocol m q A B T)
  [Fintype A] [Fintype B] [DecidableEq T]

def marked (z : Desc q T) : ℝ :=
  ∑ ij : Left m q A × Right m B, weight ij.1.1.1 * P.u z ij.1 * P.v z ij.2 *
    P.real z ij.1 ij.2

def budgetA (z : Desc q T) : ℝ :=
  ∑ i, P.marginalA z.1 i * P.predA z i

def budgetB (z : Desc q T) : ℝ :=
  ∑ j, P.marginalB z.1 j * P.predB z j

omit [Fintype A] [Fintype B] in
lemma marked_cell (z : Desc q T) (i : Left m q A) (j : Right m B) :
    weight i.1.1 * P.u z i * P.v z j * P.real z i j =
    weight i.1.1 * P.α i.1.2 * (if P.run i.1 j = (z.1,i.2) then P.β j.2 else 0)
      * P.real z i j := by
  by_cases hr : P.real z i j = 0
  · simp [hr]
  by_cases hs : P.run i.1 j = (z.1,i.2)
  · obtain ⟨h1,h2⟩ := (P.replay_iff z i j).mpr ⟨hs,hr⟩
    simp [u, v, h1, h2, hs]
  by_cases h1 : P.leftOK z i
  · have h2 : ¬ P.rightOK z j := fun h => hs ((P.replay_iff z i j).mp ⟨h1,h⟩).1
    simp [v, h2, hs]
  · simp [u, h1, hs]

omit [Fintype A] [Fintype B] in
lemma cell_total (t : T) (i : Left m q A) (j : Right m B) :
    ∑ l, weight i.1.1 * P.u (t,l) i * P.v (t,l) j * P.real (t,l) i j =
    weight i.1.1 * P.α i.1.2 * (if P.run i.1 j = (t,i.2) then P.β j.2 else 0) := by
  simp_rw [P.marked_cell]
  let c := weight i.1.1 * P.α i.1.2 *
    (if P.run i.1 j = (t,i.2) then P.β j.2 else 0)
  change (∑ l, c * Marks.R (P.ask i.1 t i.2) (P.supply j t) l) = c
  rw [← Finset.mul_sum, Marks.sumR, mul_one]

lemma marked_at (t : T) : (∑ l, P.marked (t,l)) = ∑ i, P.marginalA t i := by
  unfold marked
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [P.cell_total]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  rfl

lemma budgetA_at (t : T) : (∑ l, P.budgetA (t,l)) = ∑ i, P.marginalA t i := by
  unfold budgetA
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [predA]
  rw [← Finset.mul_sum, Marks.sumL, mul_one]

lemma budgetB_at (t : T) : (∑ l, P.budgetB (t,l)) = ∑ j, P.marginalB t j := by
  unfold budgetB
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [predB]
  rw [← Finset.mul_sum, Marks.sumK, mul_one]

variable [Fintype T] (hs : P.Secure)

include hs in
lemma seenA_total (a : V m × A) (y : V m) :
    ∑ r : T × V q, P.seenA a r.1 r.2 y = 1 := by
  unfold seenA
  rw [Finset.sum_comm]
  simpa using hs.βsum

include hs in
lemma seenB_total (j : Right m B) (x : V m) :
    ∑ t, P.seenB j t x = 1 := by
  unfold seenB
  rw [Finset.sum_comm]
  simpa using hs.αsum

include hs in
lemma marginalA_total : (∑ t, ∑ i, P.marginalA t i) =
    ((2:ℝ)^m + 1) * 2^m := by
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ a, weight x * P.α a * (2:ℝ)^m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h : (∑ t, ∑ o, ∑ y, P.seenA (x,a) t o y) = (2:ℝ)^m := by
        calc
          _ = ∑ r : T × V q, ∑ y, P.seenA (x,a) r.1 r.2 y := by
            rw [Fintype.sum_prod_type]
          _ = _ := by
            rw [Finset.sum_comm]
            simp [P.seenA_total hs, V]
      simp only [marginalA, ← Finset.mul_sum, h]
    _ = _ := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hs.αsum, mul_one, weight_sum]

include hs in
lemma marginalB_total : (∑ t, ∑ j, P.marginalB t j) =
    ((2:ℝ)^m + 1) * 2^m := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Right m B, P.β j.2 * ((2:ℝ)^m + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold marginalB
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, P.seenB_total hs, mul_one, weight_sum]
    _ = _ := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      simp [hs.βsum, V, mul_comm]

include hs in
theorem marked_total : ∑ z, P.marked z = ((2:ℝ)^m + 1) * 2^m := by
  rw [Fintype.sum_prod_type]
  simp_rw [P.marked_at]
  exact P.marginalA_total hs

include hs in
theorem budgetA_total : ∑ z, P.budgetA z = ((2:ℝ)^m + 1) * 2^m := by
  rw [Fintype.sum_prod_type]
  simp_rw [P.budgetA_at]
  exact P.marginalA_total hs

include hs in
theorem budgetB_total : ∑ z, P.budgetB z = ((2:ℝ)^m + 1) * 2^m := by
  rw [Fintype.sum_prod_type]
  simp_rw [P.budgetB_at]
  exact P.marginalB_total hs

end
end OneSided.Protocol
end

/- Lower -/
section
/-! From the protocol definition alone to the finite call lower bound. -/
namespace OneSided
open OneSided.Geometry
noncomputable section

namespace Protocol

variable {m q : ℕ} {A B T : Type} (P : Protocol m q A B T)
  [Fintype A] [Fintype B] [DecidableEq T] (hs : P.Secure)

include hs in
theorem description_bound (z : Desc q T) :
    ((2:ℝ)^m + 1) * P.marked z ^ 2 ≤ 2 * (3/2:ℝ)^q * (P.budgetA z * P.budgetB z) := by
  refine finite_box (N := (2:ℝ)^m) (S := (P.X z).card) (T := (P.Y z).card)
    (C := (3/2:ℝ)^q) (P.u z) (fun i => weight i.1.1) (P.marginalA z.1)
    (P.predA z) (P.v z) (P.marginalB z.1) (P.predB z) (P.real z)
    (by positivity) (by positivity) (by positivity) (P.dimension hs z)
    (P.u_nn hs z) (P.v_nn hs z) (P.marginalA_nn hs z.1) (P.marginalB_nn hs z.1)
    (fun _ => Marks.L_nonneg _ _ _) (fun _ => Marks.K_nonneg _ _)
    (P.alice_bound hs z) (P.bob_bound hs z) ?_
  intro i j hi hj
  have ha : P.leftOK z i := by
    by_contra h
    exact hi (by simp [u, h])
  have hb : P.rightOK z j := by
    by_contra h
    exact hj (by simp [v, h])
  exact P.cost z i j ha hb

variable [Fintype T]

include hs in
theorem lower : (2:ℝ)^m + 1 ≤ 2 * (3/2:ℝ)^q := by
  have h := aggregate (D := (2:ℝ)^m+1) (K := 2 * (3/2:ℝ)^q)
    (p := P.marked) (a := P.budgetA) (b := P.budgetB) (by positivity) (by positivity)
    (fun z => Finset.sum_nonneg fun i _ =>
      mul_nonneg (P.marginalA_nn hs z.1 i) (Marks.L_nonneg _ _ _))
    (fun z => Finset.sum_nonneg fun j _ =>
      mul_nonneg (P.marginalB_nn hs z.1 j) (Marks.K_nonneg _ _))
    (P.description_bound hs)
  rw [P.marked_total hs, P.budgetA_total hs, P.budgetB_total hs, ← pow_two] at h
  exact le_of_mul_le_mul_right h (by positivity)

end Protocol

/-- Achievability with at most q gates, using public zero padding to q events. -/
def Feasible (m q : ℕ) : Prop :=
  ∃ (A B T : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype T) (_ : DecidableEq T)
    (P : Protocol m q A B T), P.Secure

variable {m q : ℕ}

theorem Feasible.of_layer
    (h : ∃ (B : Type) (_ : Fintype B) (P : Protocol m q Unit B Unit), P.Secure) :
    Feasible m q := by
  obtain ⟨B, fB, P, hP⟩ := h
  exact ⟨Unit, B, Unit, inferInstance, fB, inferInstance, inferInstance, P, hP⟩

theorem Feasible.lower (h : Feasible m q) : (2:ℝ)^m + 1 ≤ 2 * (3/2:ℝ)^q := by
  obtain ⟨A,B,T,fA,fB,fT,dT,P,hP⟩ := h
  exact P.lower hP

theorem Feasible.lower_log (h : Feasible m q) :
    (Real.log ((2:ℝ)^m + 1) - Real.log 2) / Real.log (3/2) ≤ q := by
  have hl := Real.log_le_log (by positivity) h.lower
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3/2))]
  linarith

theorem Feasible.lower_linear (h : Feasible m q) :
    ((m:ℝ) * Real.log 2 - Real.log 2) / Real.log (3/2) ≤ q := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^m)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  rw [Real.log_pow] at hl
  have hsub : (m:ℝ) * Real.log 2 - Real.log 2 ≤ Real.log ((2:ℝ)^m+1) - Real.log 2 := by
    linarith
  exact (div_le_div_of_nonneg_right hsub
    (Real.log_pos (by norm_num : (1:ℝ) < 3/2)).le).trans h.lower_log




end
end OneSided
end

/- Limit -/
section
/-!
The actual minimum number of calls for the finite protocol semantics,
and for the nonadaptive one-layer subclass. Both minima are attained and have
the same exact leading asymptotic constant.
-/

namespace OneSided
noncomputable section
open Filter Real
open scoped Topology

/-- Minimum in the full finite public-transcript model. -/
def andCost (m : ℕ) : ℕ := sInf {q : ℕ | Feasible m q}

/-- Minimum with no ordinary messages, deterministic nonadaptive Alice
queries, and a finite uniform seed for Bob. -/
def layerCost (m : ℕ) : ℕ := sInf {q : ℕ | Upper.Layer m q}

theorem Upper.Layer.feasible {m q : ℕ} (h : Upper.Layer m q) : Feasible m q :=
  Feasible.of_layer h.achievable

private theorem layer_nonempty (m : ℕ) : {q : ℕ | Upper.Layer m q}.Nonempty := by
  by_cases hm : 0 < m
  · obtain ⟨q,hq,_⟩ := Upper.layer_upper m hm
    exact ⟨q,hq⟩
  have : m = 0 := by omega
  subst m
  let ask : Geometry.V 0 → Geometry.V 0 := fun _ _ => false
  let supply : Geometry.V 0 → Unit → Geometry.V 0 := fun _ _ _ => false
  let out : Geometry.V 0 → Geometry.V 0 → ℝ := fun _ _ => 1
  refine ⟨0, Unit, inferInstance, ask, supply, out, Protocol.oneLayer_secure _ _ _ ?_ ?_⟩
  · intro x y b
    simp [out, Geometry.W]
  · intro x y y' _
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem layerCost_attained (m : ℕ) : Upper.Layer m (layerCost m) :=
  Nat.sInf_mem (layer_nonempty m)

theorem andCost_attained (m : ℕ) : Feasible m (andCost m) :=
  Nat.sInf_mem (show {q : ℕ | Feasible m q}.Nonempty from
    ⟨layerCost m, (layerCost_attained m).feasible⟩)

theorem andCost_minimum {m q : ℕ} (h : Feasible m q) : andCost m ≤ q :=
  Nat.sInf_le (s := {n : ℕ | Feasible m n}) h

theorem layerCost_minimum {m q : ℕ} (h : Upper.Layer m q) : layerCost m ≤ q :=
  Nat.sInf_le (s := {n : ℕ | Upper.Layer m n}) h

theorem andCost_le_layerCost (m : ℕ) : andCost m ≤ layerCost m :=
  andCost_minimum (layerCost_attained m).feasible

/-- The fully quantified, finite-length comparison. -/
theorem cost_bounds (m : ℕ) (hm : 0 < m) :
    (log ((2:ℝ)^m + 1) - log 2) / log (3/2) ≤ andCost m ∧
    andCost m ≤ layerCost m ∧
    (layerCost m:ℝ) ≤ (m * log 2 + 3/2 * log m + 20 * log 2) / log (3/2) + 3 := by
  obtain ⟨q,hq,b⟩ := Upper.layer_upper m hm
  refine ⟨(andCost_attained m).lower_log, andCost_le_layerCost m, ?_⟩
  exact le_trans (by exact_mod_cast layerCost_minimum hq) b

private theorem cost_squeeze (c : ℕ → ℕ)
    (hc : ∀ m, andCost m ≤ c m) (hc' : ∀ m, c m ≤ layerCost m) :
    Tendsto (fun m : ℕ => (c m:ℝ) / m) atTop (𝓝 (1 / Real.logb 2 (3/2))) := by
  rw [Real.logb, one_div, inv_div]
  have log_ratio : Tendsto (fun m : ℕ => log m / m) atTop (𝓝 (0:ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have const : Tendsto (fun _ : ℕ => log 2) atTop (𝓝 (log 2)) := tendsto_const_nhds
  have lo : Tendsto (fun m : ℕ => (log 2 - log 2 / m) / log (3/2)) atTop
      (𝓝 (log 2 / log (3/2))) := by
    simpa using (const.sub (tendsto_const_div_atTop_nhds_zero_nat (log 2))).div_const (log (3/2))
  have hi : Tendsto (fun m : ℕ =>
      (log 2 + 3/2 * (log m / m) + (20 * log 2) / m) / log (3/2) + 3 / m)
      atTop (𝓝 (log 2 / log (3/2))) := by
    simpa using (((const.add (log_ratio.const_mul (3/2:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (20 * log 2))).div_const
      (log (3/2))).add (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : (0:ℝ) < m := by positivity
    have h := (andCost_attained m).lower_linear.trans
      (show (andCost m:ℝ) ≤ c m by exact_mod_cast hc m)
    calc
      _ = ((m * log 2 - log 2) / log (3/2)) / m := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h hp.le
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : (0:ℝ) < m := by positivity
    have h := (show (c m:ℝ) ≤ layerCost m by exact_mod_cast hc' m).trans
      (cost_bounds m hm).2.2
    calc
      _ ≤ _ := div_le_div_of_nonneg_right h hp.le
      _ = _ := by field_simp

/-- The unrestricted optimum has the claimed leading constant. -/
theorem andCost_limit :
    Tendsto (fun m : ℕ => (andCost m:ℝ) / m) atTop (𝓝 (1 / Real.logb 2 (3/2))) :=
  cost_squeeze andCost (fun _ => le_rfl) andCost_le_layerCost

/-- The same optimum to first order is achievable in one parallel layer. -/
theorem layerCost_limit :
    Tendsto (fun m : ℕ => (layerCost m:ℝ) / m) atTop (𝓝 (1 / Real.logb 2 (3/2))) :=
  cost_squeeze layerCost andCost_le_layerCost (fun _ => le_rfl)






end
end OneSided
end

/- ProtocolTree -/
section
/-!
Concrete bounded protocol trees. The public messages here are single bits.
Their transcript is the sequence of branch choices (the path to the leaf);
the tree specifies who speaks and where each AND occurs. Alice's private
state is extended only by the received AND bits. The remaining budget at a
leaf is unused and the associated vector has zero padding.
-/

namespace OneSided
open OneSided.Geometry
noncomputable section

abbrev Speech (m : ℕ) (A B : Type) := (V m × A → Bool) ⊕ (V m × B → Bool)

/-- The indices give the call budget, Alice's current state type, and the
type of full public paths. All ordinary messages can be encoded in bits. -/
inductive Tree (m : ℕ) (B : Type) : ℕ → Type → Type → Type 1
  | stop {q : ℕ} {A : Type} (out : V m × A → ℝ) : Tree m B q A Unit
  | talk {q : ℕ} {A T U : Type} (msg : Speech m A B)
      (l : Tree m B q A T) (r : Tree m B q A U) : Tree m B q A (T ⊕ U)
  | gate {q : ℕ} {A T : Type} (a : V m × A → Bool) (b : V m × B → Bool)
      (next : Tree m B q (A × Bool) T) : Tree m B (q+1) A T

namespace Tree

variable {m q : ℕ} {A B T U : Type}

def announced (msg : Speech m A B) (a : V m × A) (b : V m × B) : Bool :=
  Sum.elim (fun f => f a) (fun g => g b) msg

def localA (msg : Speech m A B) (a : V m × A) (d : Bool) : Prop :=
  Sum.elim (fun f => f a = d) (fun _ => True) msg

def localB (msg : Speech m A B) (b : V m × B) (d : Bool) : Prop :=
  Sum.elim (fun _ => True) (fun g => g b = d) msg

lemma announce_iff (msg : Speech m A B) (a : V m × A) (b : V m × B) (d : Bool) :
    announced msg a b = d ↔ localA msg a d ∧ localB msg b d := by
  cases msg <;> simp [announced, localA, localB]

def dispatch (d : Bool) (l : T × V q) (r : U × V q) : (T ⊕ U) × V q :=
  if d then (Sum.inr r.1, r.2) else (Sum.inl l.1, l.2)

lemma dispatch_left (d : Bool) (l : T × V q) (r : U × V q) (t : T) (o : V q) :
    dispatch d l r = (Sum.inl t,o) ↔ d = false ∧ l = (t,o) := by
  cases l; cases d <;> simp [dispatch]

lemma dispatch_right (d : Bool) (l : T × V q) (r : U × V q) (t : U) (o : V q) :
    dispatch d l r = (Sum.inr t,o) ↔ d = true ∧ r = (t,o) := by
  cases r; cases d <;> simp [dispatch]

def prepend (d : Bool) (p : T × V q) : T × V (q+1) := (p.1, Fin.cons d p.2)
def remember (a : V m × A) (d : Bool) : V m × (A × Bool) := (a.1, a.2, d)

lemma prepend_iff (d : Bool) (p : T × V q) (t : T) (o : V (q+1)) :
    prepend d p = (t,o) ↔ o 0 = d ∧ p = (t, Fin.tail o) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp
  · rintro ⟨rfl,rfl⟩
    simp [prepend]

/-- Deterministic execution on a pair of complete local records. -/
def execute {q : ℕ} {A T : Type} : Tree m B q A T → (V m × A) → (V m × B) → T × V q
  | .stop _, _, _ => ((), fun _ => false)
  | .talk msg l r, a, b => dispatch (announced msg a b) (execute l a b) (execute r a b)
  | .gate f g next, a, b =>
      let d := f a && g b
      prepend d (execute next (remember a d) b)

/-- Local transcript verification and gate inputs. The proposed received bits
are used at earlier calls only. -/
def acceptA {q : ℕ} {A T : Type} : Tree m B q A T → (V m × A) → T → V q → Prop
  | .stop _, _, _, _ => True
  | .talk msg l _, a, .inl t, o => localA msg a false ∧ acceptA l a t o
  | .talk msg _ r, a, .inr t, o => localA msg a true ∧ acceptA r a t o
  | .gate _ _ next, a, t, o => acceptA next (remember a (o 0)) t (Fin.tail o)

def acceptB {q : ℕ} {A T : Type} : Tree m B q A T → (V m × B) → T → Prop
  | .stop _, _, _ => True
  | .talk msg l _, b, .inl t => localB msg b false ∧ acceptB l b t
  | .talk msg _ r, b, .inr t => localB msg b true ∧ acceptB r b t
  | .gate _ _ next, b, t => acceptB next b t

def ask {q : ℕ} {A T : Type} : Tree m B q A T → (V m × A) → T → V q → V q
  | .stop _, _, _, _ => fun _ => false
  | .talk _ l _, a, .inl t, o => ask l a t o
  | .talk _ _ r, a, .inr t, o => ask r a t o
  | .gate f _ next, a, t, o =>
      Fin.cons (f a) (ask next (remember a (o 0)) t (Fin.tail o))

def supply {q : ℕ} {A T : Type} : Tree m B q A T → (V m × B) → T → V q
  | .stop _, _, _ => fun _ => false
  | .talk _ l _, b, .inl t => supply l b t
  | .talk _ _ r, b, .inr t => supply r b t
  | .gate _ g next, b, t => Fin.cons (g b) (supply next b t)

def decode {q : ℕ} {A T : Type} : Tree m B q A T → (V m × A) → T → V q → ℝ
  | .stop out, a, _, _ => out a
  | .talk _ l _, a, .inl t, o => decode l a t o
  | .talk _ _ r, a, .inr t, o => decode r a t o
  | .gate _ _ next, a, t, o => decode next (remember a (o 0)) t (Fin.tail o)

theorem causal (p : Tree m B q A T) (a : V m × A) (t : T) (o o' : V q) (i : Fin q)
    (h : ∀ j < i, o j = o' j) : p.ask a t o i = p.ask a t o' i := by
  induction p with
  | stop => rfl
  | talk msg l r hl hr =>
    cases t with
    | inl t => exact hl a t o o' i h
    | inr t => exact hr a t o o' i h
  | gate f g next hn =>
    cases i using Fin.cases with
    | zero => simp [ask]
    | succ i =>
      have h0 := h 0 (Fin.succ_pos i)
      simp only [ask, Fin.cons_succ, h0]
      exact hn _ _ _ _ _ (fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj))

theorem execution_iff (p : Tree m B q A T) (a : V m × A) (b : V m × B) (t : T) (o : V q) :
    p.execute a b = (t,o) ↔ p.acceptA a t o ∧ p.acceptB b t ∧
      ∀ i, o i = (p.ask a t o i && p.supply b t i) := by
  induction p with
  | stop =>
    cases t
    simp only [execute, acceptA, acceptB, ask, supply, Prod.mk.injEq, true_and, Bool.false_and]
    exact ⟨fun h i => congrFun h.symm i, fun h => (funext h).symm⟩
  | talk msg l r hl hr =>
    cases t with
    | inl t =>
      simp only [execute, dispatch_left, announce_iff, hl, acceptA, acceptB, ask, supply]
      tauto
    | inr t =>
      simp only [execute, dispatch_right, announce_iff, hr, acceptA, acceptB, ask, supply]
      tauto
  | gate f g next hn =>
    simp only [execute, prepend_iff, acceptA, acceptB, ask, supply, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ]
    by_cases h : o 0 = (f a && g b)
    · rw [hn]
      simp only [h, Fin.tail_def]
      tauto
    · tauto

/-- Every public transcript space of a concrete program is finite. -/
theorem finite_paths (p : Tree m B q A T) : Finite T := by
  induction p with
  | stop => infer_instance
  | talk _ _ _ hl hr => infer_instance
  | gate _ _ _ hn => exact hn

/-- Compilation keeps the same execution and the same observables. -/
def compile (p : Tree m B q A T) (α : A → ℝ) (β : B → ℝ) : Protocol m q A B T where
  α := α
  β := β
  alice := p.acceptA
  bob := p.acceptB
  ask := p.ask
  supply := p.supply
  causal := p.causal
  run := p.execute
  semantics := p.execution_iff
  decode := p.decode

/-- A protocol-level lower bound. All execution and replay properties follow
from the program. The hypotheses concern only tape laws, correctness and
perfect privacy of the two actual views. -/
theorem lower [Fintype A] [Fintype B] [DecidableEq T]
    (p : Tree m B q A T) (α : A → ℝ) (β : B → ℝ)
    (hα : ∀ a, 0 < α a) (hβ : ∀ b, 0 < β b)
    (ha : ∑ a, α a = 1) (hb : ∑ b, β b = 1)
    (correct : ∀ a b, p.decode a (p.execute a b).1 (p.execute a b).2 = W a.1 b.1)
    (privateA : ∀ a t o y y', W a.1 y = W a.1 y' →
      (∑ b : B, if p.execute a (y,b) = (t,o) then β b else 0) =
      (∑ b : B, if p.execute a (y',b) = (t,o) then β b else 0))
    (privateB : ∀ b t x x',
      (∑ a : A, if (p.execute (x,a) b).1 = t then α a else 0) =
      (∑ a : A, if (p.execute (x',a) b).1 = t then α a else 0)) :
    (2:ℝ)^m + 1 ≤ 2 * (3/2:ℝ)^q := by
  let : Finite T := p.finite_paths
  let : Fintype T := Fintype.ofFinite T
  exact (p.compile α β).lower ⟨hα, hβ, ha, hb, correct, privateA, privateB⟩




end Tree
end
end OneSided
end

/- ProtocolTreeCost -/
section
/-!
Translate a nonadaptive layer into concrete sequential syntax without ordinary
messages. Squeezing between the two optima then gives the limit for trees.
-/
namespace OneSided
open OneSided.Geometry Filter Real
open scoped Topology
noncomputable section

variable {m q : ℕ} {A B : Type}

namespace Tree

/-- Emit a whole layer by taking the calls in index order. The accumulated
answers are used only by the final decoder. -/
def layer {A : Type} : {q : ℕ} → (V m → V q) → (V m → B → V q) →
    (V m × A → V q → ℝ) → Tree m B q A Unit
  | 0, _, _, out => .stop fun a => out a (fun _ => false)
  | _+1, f, g, out =>
    .gate (fun a => f a.1 0) (fun b => g b.1 b.2 0)
      (layer (A := A × Bool) (fun x => Fin.tail (f x)) (fun y b => Fin.tail (g y b))
        (fun a o => out (a.1,a.2.1) (Fin.cons a.2.2 o)))

theorem execute_layer (f : V m → V q) (g : V m → B → V q)
    (out : V m × A → V q → ℝ) (a : V m × A) (b : V m × B) :
    (layer f g out).execute a b = ((), fun i => f a.1 i && g b.1 b.2 i) := by
  induction q generalizing A with
  | zero =>
    simp only [layer, execute, Prod.mk.injEq, true_and]
    exact Subsingleton.elim _ _
  | succ q ih =>
    simp only [layer, execute, ih, prepend, remember, Prod.mk.injEq, true_and]
    funext i
    cases i using Fin.cases <;> simp [Fin.tail_def]

theorem decode_layer (f : V m → V q) (g : V m → B → V q)
    (out : V m × A → V q → ℝ) (a : V m × A) (o : V q) :
    (layer f g out).decode a () o = out a o := by
  induction q generalizing A with
  | zero =>
    simp only [layer, decode]
    exact congrArg (out a) (Subsingleton.elim _ _)
  | succ q ih =>
    simp [layer, decode, ih, remember]

theorem layer_secure [Fintype B] (f : V m → V q) (g : V m → B → V q)
    (out : V m → V q → ℝ) (hs : (Protocol.oneLayer f g out).Secure) :
    ((layer f g (fun a : V m × Unit => out a.1)).compile (fun _ => 1)
      (fun _ => (Fintype.card B : ℝ)⁻¹)).Secure := by
  refine ⟨hs.αpos, hs.βpos, hs.αsum, hs.βsum, ?_, ?_, ?_⟩
  · intro a b
    simpa only [compile, execute_layer, decode_layer, Protocol.oneLayer] using hs.correct a b
  · intro a t o y y' h
    have hp := hs.privateA a t o y y' h
    simp only [Protocol.seenA, compile, execute_layer, Protocol.oneLayer] at hp ⊢
    exact hp
  · intro b t x x'
    simp only [Protocol.seenB, compile, execute_layer]

end Tree

/-- Existence of a secure bounded program with explicit local operations. -/
def TreeFeasible (m q : ℕ) : Prop :=
  ∃ (A B T : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq T)
    (p : Tree m B q A T) (α : A → ℝ) (β : B → ℝ), (p.compile α β).Secure

theorem TreeFeasible.feasible (h : TreeFeasible m q) : Feasible m q := by
  obtain ⟨A,B,T,fA,fB,dT,p,α,β,hs⟩ := h
  let : Finite T := p.finite_paths
  exact ⟨A,B,T,fA,fB,Fintype.ofFinite T,dT,p.compile α β,hs⟩

theorem Upper.Layer.tree (h : Upper.Layer m q) : TreeFeasible m q := by
  obtain ⟨B,fB,f,g,out,hs⟩ := h
  exact ⟨Unit,B,Unit,inferInstance,fB,inferInstance,_,_,_,Tree.layer_secure f g out hs⟩

def treeCost (m : ℕ) : ℕ := sInf {q : ℕ | TreeFeasible m q}

theorem treeCost_attained (m : ℕ) : TreeFeasible m (treeCost m) :=
  Nat.sInf_mem (show {q : ℕ | TreeFeasible m q}.Nonempty from
    ⟨layerCost m, (layerCost_attained m).tree⟩)

theorem treeCost_minimum (h : TreeFeasible m q) : treeCost m ≤ q :=
  Nat.sInf_le (s := {n : ℕ | TreeFeasible m n}) h

theorem treeCost_sandwich (m : ℕ) :
    andCost m ≤ treeCost m ∧ treeCost m ≤ layerCost m :=
  ⟨andCost_minimum (treeCost_attained m).feasible, treeCost_minimum (layerCost_attained m).tree⟩

theorem treeCost_bounds (m : ℕ) (hm : 0 < m) :
    (log ((2:ℝ)^m + 1) - log 2) / log (3/2) ≤ treeCost m ∧
    (treeCost m : ℝ) ≤ (m * log 2 + 3/2 * log m + 20 * log 2) / log (3/2) + 3 :=
  ⟨(treeCost_attained m).feasible.lower_log, le_trans
    (by exact_mod_cast (treeCost_sandwich m).2) (cost_bounds m hm).2.2⟩

theorem treeCost_limit :
    Tendsto (fun m : ℕ => (treeCost m:ℝ) / m) atTop (𝓝 (1 / Real.logb 2 (3/2))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le andCost_limit layerCost_limit ?_ ?_
  · intro m
    exact div_le_div_of_nonneg_right (by exact_mod_cast (treeCost_sandwich m).1) (by positivity)
  · intro m
    exact div_le_div_of_nonneg_right (by exact_mod_cast (treeCost_sandwich m).2) (by positivity)






end
end OneSided
end

/- ProtocolWorst -/
section
/-!
Worst-case cost over actual executions. A syntactic tree can contain unreachable
paths with more gates than any pair of input records uses. We restrict the vector
of answers to the actual bound, with the same public transcript, and prove that
the execution law, correctness, and both privacy statements survive.
-/
namespace OneSided
open OneSided.Geometry Filter Real
open scoped Topology
noncomputable section

variable {m q r : ℕ} {A B T : Type}

namespace Tree

def calls {q : ℕ} {A T : Type} : Tree m B q A T → T → ℕ
  | .stop _, _ => 0
  | .talk _ l _, .inl t => calls l t
  | .talk _ _ u, .inr t => calls u t
  | .gate _ _ next, t => calls next t + 1

theorem calls_le (p : Tree m B q A T) (t : T) : p.calls t ≤ q := by
  induction p with
  | stop => exact Nat.zero_le _
  | talk _ _ _ hl hu =>
    cases t with
    | inl t => exact hl t
    | inr t => exact hu t
  | gate _ _ _ hn => exact Nat.succ_le_succ (hn t)

theorem supply_pad (p : Tree m B q A T) (b : V m × B) (t : T) (i : Fin q)
    (h : p.calls t ≤ i.val) : p.supply b t i = false := by
  induction p with
  | stop => rfl
  | talk _ _ _ hl hu =>
    cases t with
    | inl t => exact hl t i h
    | inr t => exact hu t i h
  | gate _ _ _ hn =>
    cases i using Fin.cases with
    | zero => simp [calls] at h
    | succ i =>
      simp only [supply, Fin.cons_succ]
      exact hn t i (Nat.le_of_succ_le_succ h)

/-- Resize by truncation or zero extension. -/
def resize (r : ℕ) (v : V q) : V r :=
  fun i => if h : i.val < q then v ⟨i.val,h⟩ else false

lemma restored (v : V q) (pad : ∀ i : Fin q, r ≤ i.val → v i = false) :
    resize q (resize r v) = v := by
  funext i
  simp only [resize]
  split
  · rename_i h
    simp [i.isLt]
  · rename_i h
    exact (pad i (Nat.le_of_not_gt h)).symm

/-- Bound only the paths visited by actual deterministic record pairs. -/
def Uses (p : Tree m B q A T) (r : ℕ) : Prop :=
  ∀ a b, p.calls (p.execute a b).1 ≤ r

variable (p : Tree m B q A T) (limit : p.Uses r)
include limit

theorem restore_run (a : V m × A) (b : V m × B) :
    resize q (resize r (p.execute a b).2) = (p.execute a b).2 := by
  apply restored
  intro i hi
  have hh := ((p.execution_iff a b (p.execute a b).1 (p.execute a b).2).mp rfl).2.2 i
  rw [hh, p.supply_pad b _ i ((limit a b).trans hi), Bool.and_false]

theorem clipped_iff (a : V m × A) (b : V m × B) (t : T) (o : V r) :
    ((p.execute a b).1, resize r (p.execute a b).2) = (t,o) ↔
      p.execute a b = (t,resize q o) ∧ resize r (resize q o) = o := by
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    rw [p.restore_run limit]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    rw [h]
    exact ⟨rfl,h'⟩

omit limit in
lemma shorter_causal (a : V m × A) (t : T) (o o' : V r) (i : Fin r)
    (h : ∀ j < i, o j = o' j) :
    resize r (p.ask a t (resize q o)) i = resize r (p.ask a t (resize q o')) i := by
  unfold resize
  split
  · apply p.causal
    intro j hj
    have hj' : j.val < i.val := hj
    have hlt := hj'.trans i.isLt
    simp only [hlt, ↓reduceDIte]
    exact h ⟨_,hlt⟩ hj'
  · rfl

theorem shorter_execution (a : V m × A) (b : V m × B) (t : T) (o : V r) :
    ((p.execute a b).1, resize r (p.execute a b).2) = (t,o) ↔
      (p.calls t ≤ r ∧ resize r (resize q o) = o ∧ p.acceptA a t (resize q o)) ∧
      p.acceptB b t ∧ ∀ i, o i =
        (resize r (p.ask a t (resize q o)) i && resize r (p.supply b t) i) := by
  rw [p.clipped_iff limit]
  constructor
  · rintro ⟨hr,ho⟩
    have h := limit a b
    rw [hr] at h
    obtain ⟨ha,hb,hg⟩ := (p.execution_iff _ _ _ _).mp hr
    refine ⟨⟨h, ho, ha⟩, hb, fun i => ?_⟩
    apply (congrFun ho.symm i).trans
    simp only [resize]
    split
    · rename_i hi
      have hh := hg ⟨_,hi⟩
      simpa only [resize] using hh
    · rfl
  · rintro ⟨⟨h,ho,ha⟩,hb,hg⟩
    refine ⟨(p.execution_iff _ _ _ _).mpr ⟨ha,hb,fun i => ?_⟩, ho⟩
    by_cases hi : i.val < r
    · have hh := hg ⟨_,hi⟩
      simpa [resize, hi, i.isLt] using hh
    · have hz := p.supply_pad b t i (h.trans (Nat.le_of_not_gt hi))
      simp [resize, hi, hz]

/-- Keep the public transcript and remove only unused answer positions. -/
def clip (proof : p.Uses r) (α : A → ℝ) (β : B → ℝ) : Protocol m r A B T where
  α := α
  β := β
  alice := fun a t o => p.calls t ≤ r ∧ resize r (resize q o) = o ∧ p.acceptA a t (resize q o)
  bob := p.acceptB
  ask := fun a t o => resize r (p.ask a t (resize q o))
  supply := fun b t => resize r (p.supply b t)
  causal := p.shorter_causal
  run := fun a b => ((p.execute a b).1, resize r (p.execute a b).2)
  semantics := p.shorter_execution proof
  decode := fun a t o => p.decode a t (resize q o)

variable [Fintype A] [Fintype B] [DecidableEq T] {α : A → ℝ} {β : B → ℝ}

theorem clip_secure (hs : (p.compile α β).Secure) : (p.clip limit α β).Secure := by
  refine ⟨hs.αpos, hs.βpos, hs.αsum, hs.βsum, ?_, ?_, ?_⟩
  · intro a b
    simp only [clip, p.restore_run limit]
    exact hs.correct a b
  · intro a t o y y' h
    by_cases ho : resize r (resize q o) = o
    · have hp := hs.privateA a t (resize q o) y y' h
      simp only [Protocol.seenA, compile, clip, p.clipped_iff limit, ho, and_true] at hp ⊢
      exact hp
    · simp only [Protocol.seenA, clip, p.clipped_iff limit, ho, and_false, ↓reduceIte]
  · exact hs.privateB

theorem feasible_of_uses (hs : (p.compile α β).Secure) : Feasible m r := by
  let : Finite T := p.finite_paths
  exact ⟨A,B,T,inferInstance,inferInstance,Fintype.ofFinite T,inferInstance,
    p.clip limit α β,p.clip_secure limit hs⟩

theorem lower_of_uses (hs : (p.compile α β).Secure) : (2:ℝ)^m + 1 ≤ 2 * (3/2:ℝ)^r :=
  (p.feasible_of_uses limit hs).lower

end Tree

/-- At most r genuine calls on every tuple, with no limit on unused branches. -/
def UsesAtMost (m r : ℕ) : Prop :=
  ∃ (q : ℕ) (A B T : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq T)
    (p : Tree m B q A T) (α : A → ℝ) (β : B → ℝ),
    (p.compile α β).Secure ∧ p.Uses r

theorem UsesAtMost.feasible (h : UsesAtMost m r) : Feasible m r := by
  obtain ⟨q,A,B,T,fA,fB,dT,p,α,β,hs,limit⟩ := h
  exact p.feasible_of_uses limit hs

theorem TreeFeasible.uses (h : TreeFeasible m q) : UsesAtMost m q := by
  obtain ⟨A,B,T,fA,fB,dT,p,α,β,hs⟩ := h
  exact ⟨q,A,B,T,fA,fB,dT,p,α,β,hs,fun _ _ => p.calls_le _⟩

/-- Minimum of the worst-case call count over all finite trees. -/
def worstCost (m : ℕ) : ℕ := sInf {r : ℕ | UsesAtMost m r}

theorem worstCost_attained (m : ℕ) : UsesAtMost m (worstCost m) :=
  Nat.sInf_mem (show {r : ℕ | UsesAtMost m r}.Nonempty from
    ⟨treeCost m, (treeCost_attained m).uses⟩)

theorem worstCost_minimum (h : UsesAtMost m r) : worstCost m ≤ r :=
  Nat.sInf_le (s := {n : ℕ | UsesAtMost m n}) h

theorem worstCost_sandwich (m : ℕ) :
    andCost m ≤ worstCost m ∧ worstCost m ≤ treeCost m :=
  ⟨andCost_minimum (worstCost_attained m).feasible, worstCost_minimum (treeCost_attained m).uses⟩

theorem worstCost_bounds (m : ℕ) (hm : 0 < m) :
    (log ((2:ℝ)^m + 1) - log 2) / log (3/2) ≤ worstCost m ∧
    (worstCost m : ℝ) ≤ (m * log 2 + 3/2 * log m + 20 * log 2) / log (3/2) + 3 :=
  ⟨(worstCost_attained m).feasible.lower_log, le_trans
    (by exact_mod_cast (worstCost_sandwich m).2) (treeCost_bounds m hm).2⟩

theorem worstCost_limit :
    Tendsto (fun m : ℕ => (worstCost m:ℝ) / m) atTop (𝓝 (1 / Real.logb 2 (3/2))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le andCost_limit treeCost_limit ?_ ?_
  · intro m
    exact div_le_div_of_nonneg_right (by exact_mod_cast (worstCost_sandwich m).1) (by positivity)
  · intro m
    exact div_le_div_of_nonneg_right (by exact_mod_cast (worstCost_sandwich m).2) (by positivity)







end
end OneSided
end

#print axioms OneSided.Geometry.rectangle
#print axioms OneSided.labelCost
#print axioms OneSided.lowerBound
#print axioms OneSided.Protocol.lower
#print axioms OneSided.Feasible.lower_log
#print axioms OneSided.Tree.execution_iff
#print axioms OneSided.Tree.lower
#print axioms OneSided.Tree.clip_secure
#print axioms OneSided.Tree.lower_of_uses
#print axioms OneSided.Upper.many_good
#print axioms OneSided.Upper.onto_of_many
#print axioms OneSided.Upper.finite_upper
#print axioms OneSided.Upper.enough
#print axioms OneSided.Upper.layer_upper
#print axioms OneSided.Upper.upper
#print axioms OneSided.Tree.layer_secure
#print axioms OneSided.andCost_attained
#print axioms OneSided.layerCost_attained
#print axioms OneSided.cost_bounds
#print axioms OneSided.andCost_limit
#print axioms OneSided.layerCost_limit
#print axioms OneSided.treeCost_attained
#print axioms OneSided.treeCost_bounds
#print axioms OneSided.treeCost_limit
#print axioms OneSided.worstCost_attained
#print axioms OneSided.worstCost_minimum
#print axioms OneSided.worstCost_bounds
#print axioms OneSided.worstCost_limit
