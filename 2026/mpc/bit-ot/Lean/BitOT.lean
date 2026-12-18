import Mathlib

namespace BitOT

/-- Each compatible edge has a correctly reversed representation. -/
theorem reversal (a b c : Bool) :
    let v := if c then b else a
    (if xor a b then xor v c else v) = a := by
  cases a <;> cases b <;> cases c <;> decide

theorem transmission (a b c u v x : Bool) :
    let d := xor x c
    let tx := xor (if x then v else u) (if xor x d then b else a)
    xor tx (if c then b else a) = (if x then v else u) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases x <;> decide

/-- A monochromatic rectangle forced by recombination across a record split. -/
theorem rectangle {X Y U V : Type} (A : X → U → Prop) (B : Y → V → Prop)
    (adj : U → V → Prop) (F : X → Y → Bool)
    (replay : ∀ x y u v, A x u → B y v → adj u v → F x y = true)
    (I : Type) (agree : U → V → I → Prop)
    (compatible : ∀ u v, (∀ i, agree u v i) → adj u v)
    (left : Set I)
    (lu : U → Prop) (rv : V → Prop)
    (il : ∀ u u' v i, i ∈ left → lu u → lu u' → agree u' v i → agree u v i)
    (ir : ∀ u v v' i, i ∉ left → rv v → rv v' → agree u v' i → agree u v i)
    (x : X) (y : Y) (u u' : U) (v v' : V)
    (a : A x u) (b : B y v)
    (hu : lu u) (hu' : lu u') (hv : rv v) (hv' : rv v')
    (h₁ : ∀ i, agree u v' i) (h₂ : ∀ i, agree u' v i) :
    F x y = true := by
  refine replay x y u v a b (compatible _ _ fun i => ?_)
  by_cases h : i ∈ left
  · exact il u u' v i h hu hu' (h₂ i)
  · exact ir u v v' i h hv hv' (h₁ i)

/-- Multiplicity counting at the distinct shifted evaluation points. -/
theorem deficient (h n d : ℕ) (_hh : 0 < h) (hn : 0 < n)
    (bound : d * (h * (2*h+1)) ≤ 4*h*(n-1)) : d*h < 2*n := by
  by_contra! bad
  have lower := Nat.mul_le_mul_left (2*h) bad
  have upper := Nat.mul_le_mul_left (4*h) (show n-1 < n by omega).le
  nlinarith [Nat.mul_pos (show 0 < 4*h by omega) hn,
    Nat.mul_lt_mul_of_pos_left (show n-1 < n by omega) (show 0 < 4*h by omega)]

/-- The small-bin estimate after the list and second-moment bounds. -/
theorem small_bin (p m n l s : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (count : p^2 ≤ 24*m*n*s) (moment : s ≤ p*(5*l))
    (scale : n*l ≤ 2*(m⁻¹)^8) :
    p ≤ 240*m*(m⁻¹)^8 := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  calc
    p * p = p^2 := by ring
    _ ≤ 24*m*n*s := count
    _ ≤ 24*m*n*(p*(5*l)) := by gcongr
    _ = 120*m*p*(n*l) := by ring
    _ ≤ 120*m*p*(2*(m⁻¹)^8) := by gcongr
    _ = p*(240*m*(m⁻¹)^8) := by ring

theorem information (m q h g loss entropy mi : ℝ)
    (count : entropy - mi ≤ loss)
    (budget : mi ≤ q*(2*g-h-2))
    (leak : 2*m - entropy ≤ 1+2*q*(g-h)) :
    2*m - 1 - loss ≤ q*(4*g-3*h-2) := by linarith

end BitOT

#print axioms BitOT.reversal
#print axioms BitOT.transmission
#print axioms BitOT.rectangle
#print axioms BitOT.deficient
#print axioms BitOT.small_bin
#print axioms BitOT.information

noncomputable section
open scoped Classical
open Finset
namespace BitOT

open Real
variable {X Y A B Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Fintype B]
def fee (p : X → A → ℝ) (s : A → Finset Z) (x : X) (z : Z) :=
  ∑ a, if z ∈ s a then p x a else 0
omit [Fintype X] [Fintype Z] in
lemma fee_nn (p : X → A → ℝ) (s : A → Finset Z) (hp : ∀ x a, 0 ≤ p x a) (x : X) (z : Z) :
    0 ≤ fee p s x z := by
  exact sum_nonneg fun i _ => by split <;> simp [hp]
omit [Fintype X] in
lemma sum_fee (p : X → A → ℝ) (s : A → Finset Z) (hp : ∀ x a, 0 ≤ p x a)
    (total : ∀ x, ∑ a, p x a ≤ 1) (L : ℕ) (hl : ∀ a, (s a).card ≤ L) (x : X) :
    (∑ z, fee p s x z) ≤ L := by
  unfold fee
  rw [sum_comm]
  calc
    _ ≤ ∑ a, L * p x a := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl a) (hp x a)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (total x)
def charge (V : Z → Finset Y) (D : ℕ) (p : X → A → ℝ) (s : A → Finset Z)
    (z : Z) (x : X) (y : Y) := if y ∈ V z ∧ (V z).card < D then fee p s x z else 0
lemma charge_sum (V : Z → Finset Y) (D : ℕ) (p : X → A → ℝ) (s : A → Finset Z)
    (hp : ∀ x a, 0 ≤ p x a) (total : ∀ x, ∑ a, p x a ≤ 1) (L : ℕ) (hl : ∀ a, (s a).card ≤ L) :
    (∑ z, ∑ x, ∑ y, charge V D p s z x y) ≤ (Fintype.card X : ℝ) * (D*L) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => (D:ℝ)*L) ?_) (by simp [nsmul_eq_mul])
  intro x _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_fee p s hp total L hl x) (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hn := fee_nn p s hp x z
  by_cases h : (V z).card < D
  · simp only [charge,h,and_true,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hn
  · simp only [charge,h,and_false,ite_false,sum_const_zero]
    positivity
/-- w counts only executions giving one, classified by the public transcript
and the specified opposite halves. Privacy supplies the two marginal bounds. -/
theorem rectangle_mass (F : X → Y → Bool) (D L R : ℕ)
    (noRect : ∀ u : Finset X, ∀ v : Finset Y, (∀ x ∈ u, ∀ y ∈ v, F x y = true) →
      u.card < D ∨ v.card < D)
    (U : Z → Finset X) (V : Z → Finset Y)
    (mono : ∀ z, ∀ x ∈ U z, ∀ y ∈ V z, F x y = true)
    (w : Z → X → Y → ℝ) (wt : ∀ x y, ∑ z, w z x y = if F x y then 1 else 0)
    (sup : ∀ z x y, 0 < w z x y → x ∈ U z ∧ y ∈ V z)
    (p : X → A → ℝ) (q : Y → B → ℝ) (s : A → Finset Z) (t : B → Finset Z)
    (hp : ∀ x a, 0 ≤ p x a) (hq : ∀ y b, 0 ≤ q y b)
    (ht : ∀ x, ∑ a, p x a ≤ 1) (ht' : ∀ y, ∑ b, q y b ≤ 1)
    (hl : ∀ a, (s a).card ≤ L) (hr : ∀ b, (t b).card ≤ R)
    (ha : ∀ z x y, w z x y ≤ fee p s x z)
    (hb : ∀ z x y, w z x y ≤ fee q t y z) :
    (∑ x, ∑ y, if F x y then (1:ℝ) else 0) ≤
      (Fintype.card X : ℝ) * (D*L) + (Fintype.card Y : ℝ) * (D*R) := by
  have loc (z : Z) (x : X) (y : Y) :
      w z x y ≤ charge V D p s z x y + charge U D q t z y x := by
    have h1 : 0 ≤ charge V D p s z x y := by
      unfold charge;split;exact fee_nn _ _ hp _ _;exact le_rfl
    have h2 : 0 ≤ charge U D q t z y x := by
      unfold charge;split;exact fee_nn _ _ hq _ _;exact le_rfl
    by_cases he : 0 < w z x y
    · obtain ⟨hx,hy⟩ := sup z x y he
      rcases noRect _ _ (mono z) with h|h
      · exact (hb z x y).trans (le_add_of_nonneg_left h1 |>.trans_eq (by simp [charge,hx,h]))
      · exact (ha z x y).trans (le_add_of_nonneg_right h2 |>.trans_eq (by simp [charge,hy,h]))
    · exact (le_of_not_gt he).trans (add_nonneg h1 h2)
  refine le_trans ?_ (add_le_add (charge_sum V D p s hp ht L hl) (charge_sum U D q t hq ht' R hr))
  simp_rw [← wt]
  have hh : (∑ x, ∑ y, ∑ z, w z x y) = ∑ z, ∑ x, ∑ y, w z x y := by
    calc
      _ = ∑ x, ∑ z, ∑ y, w z x y := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hh,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [sum_comm (f:=fun y x => charge U D q t z y x),← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← sum_add_distrib];exact sum_le_sum fun y _ => loc z x y
lemma logarithmic {q m D : ℕ} {ρ : ℝ} (hd : 0 < D) (hp : 0 < ρ)
    (h : ρ*2^m ≤ D*((2:ℝ)^(q/2) + 2^((q+1)/2))) :
    2*(m:ℝ)-2*logb 2 D + 2*logb 2 ρ - 3 ≤ q := by
  have h1 : (2:ℝ)^(q/2) ≤ 2^((q+1)/2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hh : ρ*2^m ≤ (D:ℝ)*2^((q+1)/2+1) := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  have hk := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hh
  rw [Real.logb_mul hp.ne' (by positivity),Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hk
  have h2 : 2*(((q+1)/2+1:ℕ):ℝ) ≤ (q:ℝ)+3 := by exact_mod_cast (show 2*((q+1)/2+1) ≤ q+3 by omega)
  linarith

end BitOT
end
#print axioms BitOT.rectangle_mass
#print axioms BitOT.logarithmic

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Fold

open Polynomial Matrix
variable {K : Type} [Field K] {r h n : ℕ}
lemma top {I : Type} (f : I → K[X]) (d : I → ℕ) (s : Finset I)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,coeff_mul_add_eq_of_natDegree_le (h i)
      ((natDegree_prod_le s f).trans (sum_le_sum fun j _ => h j)),ih]
def shifted (p : Fin r → K[X]) (g : K) : Matrix (Fin r) (Fin r) K[X] :=
  Matrix.of fun j i => (p i).comp (C (g^j.val)*X)
lemma degree (p : Fin r → K[X]) (g : K) (i j : Fin r) :
    (shifted p g j i).natDegree ≤ (p i).natDegree := by
  rw [shifted,Matrix.of_apply,natDegree_comp]
  exact mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_mul_le).trans (by simp))
theorem determinant (p : Fin r → K[X]) (g : K) (hp : ∀ i, p i ≠ 0)
    (powers : Function.Injective (fun i => g^(p i).natDegree)) :
    (shifted p g).det ≠ 0 := by
  let d := fun i => (p i).natDegree
  let M := (vandermonde (fun i => g^d i))ᵀ * diagonal (fun i => (p i).leadingCoeff)
  have he : (shifted p g).det.coeff (∑ i, d i) = M.det := by
    rw [det_apply,finsetSum_coeff,det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply,top _ d _ (fun i => degree p g i (σ i))]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [M,shifted,Matrix.of_apply,comp_C_mul_X_coeff,mul_diagonal,transpose_apply,
      vandermonde_apply,d,coeff_natDegree]
    rw [← pow_mul,← pow_mul,Nat.mul_comm,mul_comm]
  have hn : M.det ≠ 0 := by
    unfold M
    rw [det_mul,det_transpose,det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr powers)
      (prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (hp i)))
  intro h
  rw [h,coeff_zero] at he
  exact hn he.symm
theorem degree_bound (p : Fin r → K[X]) (g : K) (hp : ∀ i, (p i).natDegree < n) :
    (shifted p g).det.natDegree ≤ r*(n-1) := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  apply le_trans (natDegree_smul_le _ _)
  apply le_trans (natDegree_prod_le _ _)
  exact (sum_le_sum (fun i _ => (degree p g i (σ i)).trans (Nat.le_sub_one_of_lt (hp i)))).trans
    (by simp)
/-- A unimodular change of columns may differ at every evaluation point. -/
def Defect (M : Matrix (Fin r) (Fin r) K[X]) (x : K) (h : ℕ) :=
  ∃ U : Matrix (Fin r) (Fin r) K[X], IsUnit U.det ∧
    ∃ s : Finset (Fin r), h ≤ s.card ∧ ∀ i ∈ s, ∀ j, ((M*U) j i).eval x = 0
theorem multiple {M : Matrix (Fin r) (Fin r) K[X]} {x : K} (bad : Defect M x h) :
    (X-C x)^h ∣ M.det := by
  obtain ⟨U,hu,s,hs,h0⟩ := bad
  have hw : (X-C x)^h ∣ (M*U).det := by
    rw [det_apply]
    refine Finset.dvd_sum fun σ _ => dvd_smul_of_dvd _ ?_
    refine (pow_dvd_pow (X-C x) hs).trans ?_
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ (fun i hi => dvd_iff_isRoot.mpr (h0 i hi (σ i)))).trans
      (prod_dvd_prod_of_subset _ univ _ (subset_univ _))
  rw [det_mul] at hw
  exact (hu.dvd_mul_right).mp hw
theorem deficient_blocks (p : Fin (4*h) → K[X]) (g : K)
    (hp : ∀ i, p i ≠ 0) (hn : ∀ i, (p i).natDegree < n)
    (powers : Function.Injective (fun i => g^(p i).natDegree))
    (hh : 0 < h) (hn' : 0 < n) (d : ℕ)
    (loc : Fin d × Fin (2*h+1) → K) (inj : Function.Injective loc)
    (bad : ∀ i, Defect (shifted p g) (loc i) h) : d*h < 2*n := by
  let m := (shifted p g).det
  have h0 : m ≠ 0 := determinant p g hp powers
  let S := univ.image loc
  have he (x : K) (hx : x ∈ S) : h ≤ m.roots.count x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [count_roots,le_rootMultiplicity_iff h0]
    exact multiple (bad i)
  have hs : S ⊆ m.roots.toFinset := fun x hx => Multiset.mem_toFinset.mpr
    (Multiset.count_pos.mp (hh.trans_le (he _ hx)))
  apply deficient _ _ _ hh hn'
  calc
    d*(h*(2*h+1)) = ∑ _x ∈ S, h := by
      simp [S,card_image_of_injective _ inj,Fintype.card_prod];ring
    _ ≤ ∑ x ∈ S, m.roots.count x := sum_le_sum he
    _ ≤ ∑ x ∈ m.roots.toFinset, m.roots.count x :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by rw [Multiset.toFinset_sum_count_eq];exact (card_roots' _).trans (degree_bound _ _ hn)

end BitOT.Fold
end
#print axioms BitOT.Fold.determinant
#print axioms BitOT.Fold.degree_bound
#print axioms BitOT.Fold.multiple
#print axioms BitOT.Fold.deficient_blocks

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Fold

open Matrix Polynomial
variable {K : Type} [Field K] {r h n m : ℕ}
theorem of_rank {M : Matrix (Fin r) (Fin r) K[X]} {x : K}
    (low : ((evalRingHom x).mapMatrix M).rank + h ≤ r) : Defect M x h := by
  let A := (evalRingHom x).mapMatrix M
  obtain ⟨l,u,d,hd⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  let L := (l.map TransvectionStruct.toMatrix).prod
  let U := (u.map TransvectionStruct.toMatrix).prod
  have hl : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [show L.det=1 from TransvectionStruct.det_toMatrix_prod l];exact isUnit_one)
  have hu : U.det = 1 := TransvectionStruct.det_toMatrix_prod u
  have e : L*A*U = diagonal d := hd
  have h1 : (diagonal d).rank + h ≤ r := by
    rw [← e]
    exact (Nat.add_le_add_right ((rank_mul_le_left _ U).trans (rank_mul_le_right L A)) h).trans low
  rw [rank_diagonal,Fintype.card_subtype] at h1
  let s := univ.filter (fun i => d i = 0)
  have hs : h ≤ s.card := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i => d i = 0)
    rw [card_univ,Fintype.card_fin] at hh
    unfold s
    change #{i | ¬ d i = 0} + h ≤ r at h1
    omega
  refine ⟨(C : K →+* K[X]).mapMatrix U,?_,s,hs,?_⟩
  · rw [← RingHom.map_det,hu,map_one];exact isUnit_one
  intro i hi j
  have hi' := (mem_filter.mp hi).2
  have hz : (A*U).col i = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hl
    rw [mulVec_zero]
    change (L*(A*U)).col i = 0
    rw [← Matrix.mul_assoc,e]
    ext k
    by_cases hk : k=i
    · subst k; simp [hi']
    · simp [diagonal_apply_ne _ hk]
  have hr : (evalRingHom x).mapMatrix ((C : K →+* K[X]).mapMatrix U) = U := by
    ext a b
    simp
  change (evalRingHom x).mapMatrix (M*(C : K →+* K[X]).mapMatrix U) j i = 0
  rw [map_mul,hr]
  exact congrFun hz j
def block (h : ℕ) (p : Fin (4*h) → K[X]) (g : K) (s : ℕ) : Matrix (Fin (6*h)) (Fin (4*h)) K :=
  Matrix.of fun j i => (p i).eval (g^(6*h*s+j.val))
theorem window (p : Fin (4*h) → K[X]) (g : K) (s : ℕ) (j : Fin (2*h+1))
    (low : (block h p g s).rank ≤ 3*h) :
    Defect (shifted p g) (g^(6*h*s+j.val)) h := by
  apply of_rank
  let u (a : Fin (4*h)) : Fin (6*h) := ⟨j.val+a.val,by omega⟩
  have he : (evalRingHom (g^(6*h*s+j.val))).mapMatrix (shifted p g) =
      (block h p g s).submatrix u id := by
    ext a i
    simp [shifted,block,u,eval_comp,pow_add]
    ring_nf
  rw [he]
  have ht := (rank_submatrix_le (block h p g s) u id).trans low
  omega
def poor (h m : ℕ) (p : Fin (4*h) → K[X]) (g : K) :=
  (range m).filter (fun s => (block h p g s).rank ≤ 3*h)
theorem few (p : Fin (4*h) → K[X]) (g : K)
    (hp : ∀ i, p i ≠ 0) (hn : ∀ i, (p i).natDegree < n)
    (powers : Function.Injective (fun i => g^(p i).natDegree))
    (hh : 0 < h) (hn' : 0 < n)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio (6*h*m))) :
    (poor h m p g).card*h < 2*n := by
  let S := poor h m p g
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let a (i : Fin S.card) := (e i).val
  have ha (i : Fin S.card) : a i < m ∧ (block h p g (a i)).rank ≤ 3*h := by
    simpa only [a,S,poor,mem_filter,mem_range] using (e i).property
  have hb (i : Fin S.card) (j : Fin (2*h+1)) : 6*h*a i+j.val < 6*h*m := by
    have hh' := Nat.mul_le_mul_left (6*h) (Nat.succ_le_of_lt (ha i).1)
    rw [Nat.mul_succ] at hh'
    omega
  apply deficient_blocks p g hp hn powers hh hn' S.card
    (fun i => g^(6*h*a i.1+i.2.val)) _ (fun i => window p g _ _ (ha i.1).2)
  rintro ⟨i,j⟩ ⟨k,l⟩ hkl
  have he := inj (show 6*h*a i+j.val ∈ Set.Iio (6*h*m) from hb i j)
    (show 6*h*a k+l.val ∈ Set.Iio (6*h*m) from hb k l) hkl
  have hi : a i = a k := by
    rcases lt_trichotomy (a i) (a k) with h1|h1|h1
    · have hv := Nat.mul_le_mul_left (6*h) (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at hv;omega
    · exact h1
    · have hv := Nat.mul_le_mul_left (6*h) (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at hv;omega
  rw [hi] at he
  exact Prod.ext (e.injective (Subtype.ext hi)) (Fin.ext (Nat.add_left_cancel he))

theorem no_orthogonal (p q : Fin (4*h) → K[X]) (g : K)
    (hp : ∀ i, p i ≠ 0) (hn : ∀ i, (p i).natDegree < n)
    (pp : Function.Injective (fun i => g^(p i).natDegree))
    (hq : ∀ i, q i ≠ 0) (hk : ∀ i, (q i).natDegree < n)
    (pq : Function.Injective (fun i => g^(q i).natDegree))
    (hh : 0 < h) (hn' : 0 < n)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio (6*h*m))) (enough : 4*n ≤ m*h)
    (orth : ∀ s < m, (block h p g s)ᵀ * block h q g s = 0) : False := by
  have sub : range m ⊆ poor h m p g ∪ poor h m q g := by
    intro s hs
    have ht := rank_add_rank_le_card_of_mul_eq_zero (orth s (mem_range.mp hs))
    rw [rank_transpose,Fintype.card_fin] at ht
    simp only [poor,mem_union,mem_filter,hs,true_and]
    omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have he := Nat.mul_le_mul_right h hc
  rw [add_mul] at he
  have a := few p g hp hn pp hh hn' inj
  have b := few q g hq hk pq hh hn' inj
  omega
end BitOT.Fold
end
#print axioms BitOT.Fold.of_rank
#print axioms BitOT.Fold.window
#print axioms BitOT.Fold.few
#print axioms BitOT.Fold.no_orthogonal

noncomputable section
open scoped Classical
open Finset Polynomial
namespace BitOT.Fold

/-- The last factor indexes the unused input bits. -/
abbrev Word (K : Type) (n b : ℕ) := (Fin n → K) × Fin b
variable {K : Type} [Field K] {n b h m : ℕ}
def poly (x : Word K n b) : K[X] := ((degreeLTEquiv K n).symm x.1).val
lemma diff_lt (x y : Word K n b) (hne : poly x - poly y ≠ 0) :
    (poly x - poly y).natDegree < n :=
  (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp
    ((degreeLT K n).sub_mem ((degreeLTEquiv K n).symm x.1).property
      ((degreeLTEquiv K n).symm y.1).property))

def pairing (h : ℕ) (g : K) (s : ℕ) (p q : K[X]) :=
  ∑ j : Fin (6*h), p.eval (g^(6*h*s+j.val))*q.eval (g^(6*h*s+j.val))
lemma sub_left (g : K) (s : ℕ) (p q r : K[X]) :
    pairing h g s (p-q) r = pairing h g s p r - pairing h g s q r := by
  simp [pairing,eval_sub,sub_mul,sum_sub_distrib]
lemma sub_right (g : K) (s : ℕ) (p q r : K[X]) :
    pairing h g s p (q-r) = pairing h g s p q - pairing h g s p r := by
  simp [pairing,eval_sub,mul_sub,sum_sub_distrib]

def checks (h m : ℕ) (g : K) (x y : Word K n b) : Bool :=
  decide (∀ s < m, pairing h g s (poly x) (poly y) = 0)

variable [Fintype K]

/-- Restrict to coefficients at the leading degrees of pairwise differences.
These distinguish all distinct input polynomials, including for nonlinear sets. -/
theorem choose_differences (A : Finset (Word K n b)) (g : K) (hb : b < Fintype.card K)
    (large : Fintype.card K ^ (4*h) ≤ A.card)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio n)) :
    ∃ p : Fin (4*h) → K[X], (∀ i, p i ≠ 0) ∧ (∀ i, (p i).natDegree < n) ∧
      Function.Injective (fun i => g^(p i).natDegree) ∧
      ∀ i, ∃ x ∈ A, ∃ y ∈ A, p i = poly x - poly y := by
  let S := (range n).filter fun d => ∃ x ∈ A, ∃ y ∈ A, poly x - poly y ≠ 0 ∧
    (poly x - poly y).natDegree = d
  let code (x : ↥A) : (↥S → K) × Fin b := (fun d => (poly x.val).coeff d.val,x.val.2)
  have hcode : Function.Injective code := by
    intro x y hxy
    have he : poly x.val = poly y.val := by
      by_contra hn
      have hh := sub_ne_zero.mpr hn
      let d := (poly x.val - poly y.val).natDegree
      have hd : d ∈ S := mem_filter.mpr ⟨mem_range.mpr (diff_lt _ _ hh),x.val,x.property,
        y.val,y.property,hh,rfl⟩
      have hc : (poly x.val).coeff d = (poly y.val).coeff d :=
        congrFun (congrArg Prod.fst hxy) ⟨d,hd⟩
      apply (leadingCoeff_ne_zero.mpr hh)
      rw [←coeff_natDegree,coeff_sub,sub_eq_zero]
      exact hc
    exact Subtype.ext (Prod.ext ((degreeLTEquiv K n).symm.injective (Subtype.ext he))
      (show (code x).2 = (code y).2 from congrArg Prod.snd hxy))
  have hsize : 4*h ≤ S.card := by
    have hc := Fintype.card_le_of_injective _ hcode
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hc
    by_contra! hn
    have hp : 0 < Fintype.card K := Fintype.card_pos
    have ht : Fintype.card K ^ S.card * b < Fintype.card K ^ (S.card+1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    exact (lt_irrefl _ ((large.trans hc).trans_lt (ht.trans_le (Nat.pow_le_pow_right hp hn))))
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hsize
  let e : Fin (4*h) ≃ ↥T := (finCongr ht.symm).trans T.equivFin.symm
  have h (i : Fin (4*h)) := (mem_filter.mp (hT (e i).property)).2
  choose x hx y hy hn he using h
  refine ⟨fun i => poly (x i) - poly (y i),hn,fun i => diff_lt _ _ (hn i),?_,
    fun i => ⟨x i,hx i,y i,hy i,rfl⟩⟩
  intro i j hij
  have hd := inj (show (poly (x i)-poly (y i)).natDegree ∈ Set.Iio n from diff_lt _ _ (hn i))
    (show (poly (x j)-poly (y j)).natDegree ∈ Set.Iio n from diff_lt _ _ (hn j)) hij
  exact e.injective (Subtype.ext ((he i).symm.trans (hd.trans (he j))))

theorem no_rectangle (g : K) (hb : b < Fintype.card K)
    (hh : 0 < h) (hn : 0 < n) (enough : 4*n ≤ m*h)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio (6*h*m)))
    (A B : Finset (Word K n b))
    (mono : ∀ x ∈ A, ∀ y ∈ B, checks h m g x y = true) :
    A.card < Fintype.card K ^ (4*h) ∨ B.card < Fintype.card K ^ (4*h) := by
  by_contra! H
  have hu : n ≤ 6*h*m := by rw [mul_assoc,mul_comm h m];omega
  have hi := inj.mono (Set.Iio_subset_Iio hu)
  obtain ⟨p,hp,dp,ip,ep⟩ := choose_differences A g hb H.1 hi
  obtain ⟨q,hq,dq,iq,eq⟩ := choose_differences B g hb H.2 hi
  apply no_orthogonal p q g hp dp ip hq dq iq hh hn inj enough
  intro s hs
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,block,Matrix.of_apply,Matrix.zero_apply]
  change pairing h g s (p i) (q j) = 0
  obtain ⟨x,hx,u,hu,ex⟩ := ep i
  obtain ⟨y,hy,v,hv,ey⟩ := eq j
  have f (a : Word K n b) (ha : a ∈ A) (c : Word K n b) (hc : c ∈ B) :=
    of_decide_eq_true (mono a ha c hc) s hs
  rw [ex,ey,sub_left,sub_right,sub_right,f x hx y hy,f x hx v hv,f u hu y hy,f u hu v hv]
  ring

end BitOT.Fold
end
#print axioms BitOT.Fold.choose_differences
#print axioms BitOT.Fold.no_rectangle

noncomputable section
open scoped Classical
open Finset Polynomial
namespace BitOT.Fold

variable {K : Type} [Field K] [Fintype K] {n b h m k w : ℕ}

/-- Fix one row and subtract a chosen representative of each measurement
fiber. This embeds all inputs into the product of the measurements and
the accepting columns, retaining the unused bits. -/
theorem density (g : K) (h m : ℕ) (x : Word K n b) :
    (Fintype.card (Word K n b) : ℝ) ≤
      (Fintype.card K : ℝ)^m * ∑ y, if checks h m g x y then (1:ℝ) else 0 := by
  let T (y : Word K n b) (s : Fin m) := pairing h g s.val (poly x) (poly y)
  let A := univ.filter (fun y => checks h m g x y = true)
  let r (a : Fin m → K) : Word K n b :=
    if h : ∃ y, T y = a then Classical.choose h else x
  have right (y : Word K n b) : T (r (T y)) = T y := by
    have he : ∃ z, T z = T y := ⟨y,rfl⟩
    rw [show r (T y) = Classical.choose he by simp [r]]
    exact Classical.choose_spec he
  let d (y : Word K n b) : Word K n b := (y.1 - (r (T y)).1,y.2)
  have hpoly (y : Word K n b) : poly (d y) = poly y - poly (r (T y)) := by
    simp only [poly,d,map_sub]
    rfl
  have hd (y : Word K n b) : d y ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,decide_eq_true ?_⟩
    intro s hs
    rw [hpoly,sub_right]
    exact sub_eq_zero.mpr (congrFun (right y) ⟨s,hs⟩).symm
  let e (y : Word K n b) : (Fin m → K) × ↥A := (T y,⟨d y,hd y⟩)
  have inj : Function.Injective e := by
    intro y z hy
    have ht : T y = T z := congrArg Prod.fst hy
    have hz : d y = d z := congrArg (fun a => a.2.val) hy
    have he : y.1 - (r (T y)).1 = z.1 - (r (T z)).1 := congrArg Prod.fst hz
    rw [ht] at he
    exact Prod.ext (sub_left_inj.mp he) (show (d y).2 = (d z).2 from congrArg Prod.snd hz)
  have ht := Fintype.card_le_of_injective e inj
  conv_rhs at ht => rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have he : (A.card:ℝ) = ∑ y, if checks h m g x y then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [←he]
  exact_mod_cast ht

theorem count_bound (g : K) (h m : ℕ) (card : Fintype.card K = 2^k)
    (size : Fintype.card (Word K n b) = 2^w) :
    (1/(2:ℝ)^(k*m))*2^w * 2^w ≤
      ∑ x : Word K n b, ∑ y, if checks h m g x y then (1:ℝ) else 0 := by
  have a (x : Word K n b) : (1/(2:ℝ)^(k*m))*2^w ≤
      ∑ y, if checks h m g x y then (1:ℝ) else 0 := by
    have hd := density g h m x
    rw [card,size,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] at hd
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^(k*m))]
    exact hd
  have he := sum_le_sum (s:=univ) (fun x _ => a x)
  rw [sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at he
  exact he

theorem calls {q : ℕ} (g : K) (card : Fintype.card K = 2^k)
    (size : Fintype.card (Word K n b) = 2^w)
    (cnt : (∑ x : Word K n b, ∑ y, if checks h m g x y then (1:ℝ) else 0) ≤
      Fintype.card (Word K n b) * ((Fintype.card K:ℝ)^(4*h) * 2^(q/2)) +
      Fintype.card (Word K n b) * ((Fintype.card K:ℝ)^(4*h) * 2^((q+1)/2))) :
    2*(w:ℝ) - 8*k*h - 2*k*m - 3 ≤ q := by
  have he := (count_bound g h m card size).trans cnt
  rw [size,card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←mul_add,←mul_add,mul_comm ((2:ℝ)^w)] at he
  have h1 := le_of_mul_le_mul_right he (by positivity)
  have h2 := logarithmic (q:=q) (m:=w) (D:=2^(k*(4*h))) (ρ:=1/2^(k*m))
    (by positivity) (by positivity) (by push_cast; exact h1)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,one_div,Real.logb_inv,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h2
  push_cast at h2
  linarith

end BitOT.Fold
end
#print axioms BitOT.Fold.density
#print axioms BitOT.Fold.calls

noncomputable section
open scoped Classical
open Finset
namespace BitOT

abbrev Record := Bool × Bool
def edge (a b : Record) : Prop := (if b.1 then a.2 else a.1) = b.2
def receive (a : Record) (c : Bool) : Record := (c,if c then a.2 else a.1)
def send (b : Record) (d : Bool) : Record := if b.1 then (d,b.2) else (b.2,d)
lemma from_left (a b : Record) (h : edge a b) : receive a b.1 = b :=
  Prod.ext rfl h
lemma from_right (a b : Record) (h : edge a b) :
    send b (if b.1 then a.1 else a.2) = a := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨c,z⟩
  cases c <;> simp [edge] at h <;> simp [send,h]

/-- Full public transcript together with one party's local records.
The first block has the ceiling half of the positions. -/
abbrev Trace (T : Type) (q : ℕ) := T × (Fin ((q+1)/2) → Record) × (Fin (q/2) → Record)

namespace Trace
variable {T : Type} {q : ℕ}

def compatible (a b : Trace T q) :=
  a.1 = b.1 ∧ (∀ i, edge (a.2.1 i) (b.2.1 i)) ∧ (∀ i, edge (a.2.2 i) (b.2.2 i))
def key (a b : Trace T q) : Trace T q := (a.1,a.2.1,b.2.2)

def left (a : Trace T q) : Finset (Trace T q) :=
  univ.image fun c : Fin (q/2) → Bool => (a.1,a.2.1,fun i => receive (a.2.2 i) (c i))
def right (b : Trace T q) : Finset (Trace T q) :=
  univ.image fun c : Fin ((q+1)/2) → Bool => (b.1,fun i => send (b.2.1 i) (c i),b.2.2)
lemma small_left (a : Trace T q) : (left a).card ≤ 2^(q/2) := by
  unfold left
  exact card_image_le.trans (by simp)
lemma small_right (b : Trace T q) : (right b).card ≤ 2^((q+1)/2) := by
  unfold right
  exact card_image_le.trans (by simp)
lemma admitted {a b : Trace T q} (h : compatible a b) :
    key a b ∈ left a ∧ key a b ∈ right b := by
  refine ⟨mem_image.mpr ⟨fun i => (b.2.2 i).1,mem_univ _,?_⟩,mem_image.mpr
    ⟨fun i => if (b.2.1 i).1 then (a.2.1 i).1 else (a.2.1 i).2,mem_univ _,?_⟩⟩
  · exact Prod.ext rfl (Prod.ext rfl (funext fun i => from_left _ _ (h.2.2 i)))
  · exact Prod.ext h.1.symm (Prod.ext (funext fun i => from_right _ _ (h.2.1 i)) rfl)

lemma cross {a b c d : Trace T q} (ha : compatible a b) (hc : compatible c d)
    (he : key a b = key c d) : compatible a d := by
  have h1 : a.1 = c.1 := show (key a b).1 = (key c d).1 from congrArg Prod.fst he
  have h2 : a.2.1 = c.2.1 := congrArg (fun k => k.2.1) he
  have h3 : b.2.2 = d.2.2 := congrArg (fun k => k.2.2) he
  refine ⟨h1.trans hc.1,fun i => ?_,fun i => ?_⟩
  · rw [h2]; exact hc.2.1 i
  · rw [←h3]; exact ha.2.2 i

end Trace
open Trace

/-- Joint law restricted to the event of output one. Marginal domination
uses the view laws for Alice's input and Bob's input with output one. -/
structure Views {X Y : Type} (T : Type) [Fintype T] (q : ℕ) (F : X → Y → Bool) where
  joint : X → Y → Trace T q → Trace T q → ℝ
  alice : X → Trace T q → ℝ
  bob : Y → Trace T q → ℝ
  nn : ∀ x y a b, 0 ≤ joint x y a b
  norm : ∀ x y, ∑ a, ∑ b, joint x y a b = if F x y then 1 else 0
  na : ∀ x a, 0 ≤ alice x a
  nb : ∀ y b, 0 ≤ bob y b
  pa : ∀ x, ∑ a, alice x a ≤ 1
  pb : ∀ y, ∑ b, bob y b ≤ 1
  ma : ∀ x y a, ∑ b, joint x y a b ≤ alice x a
  mb : ∀ x y b, ∑ a, joint x y a b ≤ bob y b
  valid : ∀ x y a b, 0 < joint x y a b → compatible a b
  replay : ∀ x y a b, 0 < alice x a → 0 < bob y b → compatible a b → F x y = true

namespace Views
variable {X Y T : Type} [Fintype T] {q : ℕ} {F : X → Y → Bool} (V : Views T q F)

def weight (z : Trace T q) (x : X) (y : Y) :=
  ∑ a, ∑ b, if key a b = z then V.joint x y a b else 0
lemma total (x : X) (y : Y) : ∑ z, V.weight z x y = if F x y then 1 else 0 := by
  unfold weight
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun z b => if key _ b = z then _ else (0:ℝ))]
  simpa using V.norm x y

lemma charge_bound {I J Z : Type} [DecidableEq Z] [Fintype I] [Fintype J]
    (f : I → J → ℝ) (p : I → ℝ) (k : I → J → Z) (s : I → Finset Z)
    (nn : ∀ i j, 0 ≤ f i j) (total : ∀ i, ∑ j, f i j ≤ p i)
    (adm : ∀ i j, 0 < f i j → k i j ∈ s i) (z : Z) :
    (∑ i, ∑ j, if k i j = z then f i j else 0) ≤ ∑ i, if z ∈ s i then p i else 0 := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_trans (sum_le_sum fun j _ => by split; exact le_rfl; exact nn i j) (total i)
  · rename_i h
    apply sum_nonpos
    intro j _
    split
    · rename_i he
      exact le_of_not_gt fun hp => h (he ▸ adm i j hp)
    · exact le_rfl
end Views
end BitOT
end

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Views
open Trace
variable {X Y T : Type} [Fintype T] {q : ℕ} {F : X → Y → Bool} (V : Views T q F)

theorem charge_a (z : Trace T q) (x : X) (y : Y) :
    V.weight z x y ≤ fee V.alice left x z :=
  by
  unfold weight
  convert charge_bound (V.joint x y) (V.alice x) key left (V.nn x y) (V.ma x y)
    (fun a b h => (admitted (V.valid x y a b h)).1) z using 1
  unfold fee
  congr! 4

theorem charge_b (z : Trace T q) (x : X) (y : Y) :
    V.weight z x y ≤ fee V.bob right y z := by
  unfold weight
  rw [sum_comm]
  convert charge_bound (fun b a => V.joint x y a b) (V.bob y) (fun b a => key a b) right
    (fun b a => V.nn x y a b) (V.mb x y)
    (fun b a h => (admitted (V.valid x y a b h)).2) z using 1
  unfold fee
  congr! 4

lemma some_pos {I : Type} [Fintype I] {f : I → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! H
  exact h.not_ge (sum_nonpos fun i _ => H i)

lemma witnesses (z : Trace T q) (x : X) (y : Y) (h : 0 < V.weight z x y) :
    ∃ a b, 0 < V.alice x a ∧ 0 < V.bob y b ∧ compatible a b ∧ key a b = z := by
  obtain ⟨a,ha⟩ := some_pos (show 0 < ∑ a, ∑ b, if key a b = z then V.joint x y a b else 0 from h)
  obtain ⟨b,hb⟩ := some_pos ha
  split at hb
  · rename_i he
    exact ⟨a,b,hb.trans_le ((single_le_sum (fun j _ => V.nn x y a j) (mem_univ b)).trans
      (V.ma x y a)),hb.trans_le ((single_le_sum (fun i _ => V.nn x y i b) (mem_univ a)).trans
      (V.mb x y b)),V.valid _ _ _ _ hb,he⟩
  · exact (lt_irrefl _ hb).elim

include V in
theorem count [Fintype X] [Fintype Y] (D : ℕ)
    (small : ∀ A : Finset X, ∀ B : Finset Y, (∀ x ∈ A, ∀ y ∈ B, F x y = true) →
      A.card < D ∨ B.card < D) :
    (∑ x, ∑ y, if F x y then (1:ℝ) else 0) ≤
      (Fintype.card X : ℝ) * (D*2^(q/2)) + (Fintype.card Y : ℝ) * (D*2^((q+1)/2)) := by
  let U (z : Trace T q) := univ.filter fun x => ∃ y, 0 < V.weight z x y
  let W (z : Trace T q) := univ.filter fun y => ∃ x, 0 < V.weight z x y
  have mono (z) (x) (hx : x ∈ U z) (y) (hy : y ∈ W z) : F x y = true := by
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    obtain ⟨a,b,ha,_,h1,e1⟩ := V.witnesses _ _ _ hv
    obtain ⟨c,d,_,hd,h2,e2⟩ := V.witnesses _ _ _ hu
    exact V.replay x y a d ha hd (cross h1 h2 (e1.trans e2.symm))
  have sup (z x y) (he : 0 < V.weight z x y) : x ∈ U z ∧ y ∈ W z :=
    ⟨mem_filter.mpr ⟨mem_univ _,y,he⟩,mem_filter.mpr ⟨mem_univ _,x,he⟩⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using rectangle_mass F D (2^(q/2)) (2^((q+1)/2))
    small U W mono V.weight V.total sup V.alice V.bob left right V.na V.nb V.pa V.pb
    small_left small_right V.charge_a V.charge_b

open Fold
theorem explicit {K : Type} [Field K] [Fintype K] {n b h m k w : ℕ}
    (g : K) (card : Fintype.card K = 2^k) (width : k*n ≤ w) (rembits : w < k*(n+1))
    (tail : b = 2^(w-k*n)) (hh : 0 < h) (hn : 0 < n) (enough : 4*n ≤ m*h)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio (6*h*m)))
    (law : Views T q (checks (n:=n) (b:=b) h m g)) :
    2*(w:ℝ) - 8*k*h - 2*k*m - 3 ≤ q := by
  have hb : b < Fintype.card K := by
    rw [tail,card]
    apply Nat.pow_lt_pow_right (by decide)
    rw [Nat.mul_succ] at rembits
    omega
  have hw : Fintype.card (Word K n b) = 2^w := by
    unfold Word
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      tail,card,←pow_mul,←pow_add,Nat.add_sub_of_le width]
  apply calls (h:=h) (m:=m) g card hw
  simpa only [Nat.cast_pow] using law.count _ (no_rectangle g hb hh hn enough inj)
end BitOT.Views
end
#print axioms BitOT.Views.count
#print axioms BitOT.Views.explicit

noncomputable section
open scoped Classical
open Finset
namespace BitOT
open Trace

/-- With independent tapes, probabilities of compatible records factor
into the two local consistency probabilities. The second one includes
Bob's final answer. The record orientation is normalized to Alice sending. -/
structure Local {X Y : Type} (T : Type) (q : ℕ) (F : X → Y → Bool) where
  a : X → Trace T q → ℝ
  b : Y → Trace T q → Bool → ℝ
  nnA : ∀ x u, 0 ≤ a x u
  nnB : ∀ y v z, 0 ≤ b y v z

namespace Local
variable {X Y T : Type} {q : ℕ} {F : X → Y → Bool} (L : Local T q F)
def prob (x : X) (y : Y) (z : Bool) (u v : Trace T q) :=
  if compatible u v then L.a x u * L.b y v z else 0

lemma nn (x : X) (y : Y) (z : Bool) (u v : Trace T q) : 0 ≤ L.prob x y z u v :=
  ite_nonneg (mul_nonneg (L.nnA x u) (L.nnB y v z)) le_rfl

variable [Fintype T]

def row (x : X) (y : Y) (u : Trace T q) := ∑ v, ∑ z, L.prob x y z u v
def col (x : X) (y : Y) (v : Trace T q) := ∑ u, L.prob x y true u v

/-- Correctness and normalization for each output. The privacy equations
are needed only for record marginals. Bob's is needed only on ones. -/
structure Private : Prop where
  correct : ∀ x y z, ∑ u, ∑ v, L.prob x y z u v = if F x y = z then 1 else 0
  alice : ∀ x y y', L.row x y = L.row x y'
  bob : ∀ x x' y, F x y = true → F x' y = true → L.col x y = L.col x' y

theorem views [Nonempty X] [Nonempty Y] (h : L.Private) : Nonempty (Views T q F) := by
  let y₀ : Y := Classical.arbitrary Y
  have ex (y : Y) : ∃ x, (∃ x', F x' y = true) → F x y = true := by
    by_cases he : ∃ x', F x' y = true
    · obtain ⟨x,hx⟩ := he
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary X,fun hx => (he hx).elim⟩
  choose r hr using ex
  have ma (x y u) : ∑ v, L.prob x y true u v ≤ L.row x y₀ u := by
    rw [h.alice x y₀ y]
    exact sum_le_sum fun v _ => single_le_sum (fun z _ => L.nn x y z u v) (mem_univ true)
  have ub (x y u v) : L.prob x y true u v ≤ if F x y = true then 1 else 0 := by
    rw [←h.correct]
    exact le_trans (single_le_sum (fun b _ => L.nn x y true u b) (mem_univ v))
      (single_le_sum (fun a _ => sum_nonneg fun b _ => L.nn x y true a b) (mem_univ u))
  refine ⟨⟨fun x y => L.prob x y true,fun x => L.row x y₀,fun y => L.col (r y) y,
    fun x y => L.nn x y true,?_,fun x u => sum_nonneg fun v _ => sum_nonneg fun z _ => L.nn x y₀ z u v,
    fun y v => sum_nonneg fun u _ => L.nn _ _ _ _ _,?_,?_,ma,?_,?_,?_⟩⟩
  · intro x y
    simpa using h.correct x y true
  · intro x
    have he (u : Trace T q) : L.row x y₀ u =
        (∑ v, L.prob x y₀ true u v) + ∑ v, L.prob x y₀ false u v := by
      simp [row,sum_add_distrib]
    simp only [he,sum_add_distrib,h.correct]
    cases F x y₀ <;> norm_num
  · intro y
    unfold col
    rw [sum_comm,h.correct]
    split <;> norm_num
  · intro x y v
    by_cases he : F x y = true
    · exact le_of_eq (congrFun (h.bob x (r y) y he (hr y ⟨x,he⟩)) v)
    · exact le_trans (sum_nonpos fun u _ => (ub x y u v).trans_eq (ite_eq_right he))
        (sum_nonneg fun u _ => L.nn _ _ _ _ _)
  · intro x y u v hp
    by_contra hn
    simp [prob,hn] at hp
  · intro x y u v ha hb hc
    have h1 : L.a x u ≠ 0 := by
      intro hz
      simp [row,prob,hz] at ha
    have h2 : L.b y v true ≠ 0 := by
      intro hz
      simp [col,prob,hz] at hb
    have hp := ub x y u v
    by_contra he
    rw [ite_eq_right he,prob,ite_eq_left hc] at hp
    exact (mul_pos (lt_of_le_of_ne (L.nnA x u) (Ne.symm h1))
      (lt_of_le_of_ne (L.nnB y v true) (Ne.symm h2))).not_ge hp

open Fold
theorem explicit {K : Type} [Field K] [Fintype K] {n b h m k w : ℕ}
    (g : K) (card : Fintype.card K = 2^k) (width : k*n ≤ w) (rembits : w < k*(n+1))
    (tail : b = 2^(w-k*n)) (hh : 0 < h) (hn : 0 < n) (enough : 4*n ≤ m*h)
    (inj : Set.InjOn (fun i : ℕ => g^i) (Set.Iio (6*h*m)))
    (law : Local T q (checks (n:=n) (b:=b) h m g)) (priv : law.Private) :
    2*(w:ℝ) - 8*k*h - 2*k*m - 3 ≤ q := by
  have : NeZero b := ⟨by rw [tail];positivity⟩
  obtain ⟨V⟩ := law.views priv
  exact Views.explicit g card width rembits tail hh hn enough inj V
end Local
end BitOT
end
#print axioms BitOT.Local.views
#print axioms BitOT.Local.explicit

noncomputable section
open scoped Classical
open Finset
namespace BitOT

variable {I A : Type} [Fintype I] [Fintype A]
/-- For each list pair the bit is prescribed on every cell in S.
Multiple prescriptions of one cell can only reduce the set of tables. -/
theorem list_count (S : A → Finset I) (ok : A → (I → Bool) → Prop)
    (agree : ∀ a f g, ok a f → ok a g → ∀ i ∈ S a, f i = g i)
    (k : ℕ) :
    #{f : I → Bool | ∃ a, k ≤ (S a).card ∧ ok a f} * 2^k ≤
      Fintype.card A * 2^Fintype.card I := by
  let E (a : A) := univ.filter fun f => k ≤ (S a).card ∧ ok a f
  have localBound (a : A) : (E a).card * 2^k ≤ 2^Fintype.card I := by
    by_cases h : k ≤ (S a).card
    · let f (x : ↥(E a)) (i : ↥((S a)ᶜ : Finset I)) := x.val i.val
      have hi : Function.Injective f := by
        intro x y he
        apply Subtype.ext
        funext i
        by_cases hs : i ∈ S a
        · exact agree _ _ _ (mem_filter.mp x.property).2.2 (mem_filter.mp y.property).2.2 i hs
        exact congrFun he ⟨i,mem_compl.mpr hs⟩
      have hc := Fintype.card_le_of_injective f hi
      rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl] at hc
      refine (Nat.mul_le_mul_right _ hc).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by have := card_le_univ (S a);omega)
    · have he : E a = ∅ := by ext f; simp [E,h]
      simp [he]
  have hU : (univ.filter fun f : I → Bool => ∃ a, k ≤ (S a).card ∧ ok a f) = univ.biUnion E := by
    ext f; simp [E]
  rw [hU]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum fun a _ => localBound a).trans (by simp)
theorem list_fraction (S : A → Finset I) (ok : A → (I → Bool) → Prop)
    (agree : ∀ a f g, ok a f → ok a g → ∀ i ∈ S a, f i = g i)
    (m q n : ℕ) (hq : q ≤ 4*m) (bits : Fintype.card A ≤ 2^((4*q+2*m+1)*n)) :
    #{f : I → Bool | ∃ a, 24*m*n ≤ (S a).card ∧ ok a f} * 2^(6*m*n) ≤
      2^n * 2^Fintype.card I := by
  let b := #{f : I → Bool | ∃ a, 24*m*n ≤ (S a).card ∧ ok a f}
  have h : b*2^(24*m*n) ≤ 2^((18*m+1)*n)*2^Fintype.card I :=
    (list_count S ok agree (24*m*n)).trans (Nat.mul_le_mul_right _ (bits.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (by omega)))))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(18*m*n) by positivity)
  rw [← Nat.mul_assoc, Nat.mul_comm _ b, Nat.mul_assoc b,← pow_add,
    ← Nat.mul_assoc (2^(18*m*n)),← pow_add]
  rwa [show 18*m*n+6*m*n=24*m*n by ring,show 18*m*n+n=(18*m+1)*n by ring]

end BitOT
end
#print axioms BitOT.list_count
#print axioms BitOT.list_fraction

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Noise

open Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
lemma bracket {x t : ℝ} (a : ℕ) (hx : 0 < x) (ht : 0 ≤ t) (h : t < 1)
    (e : (1+t)/(1-t) = x/2^a) :
    let s := ∑ i ∈ range 22, t^(2*i+1)/(2*i+1)
    s ≤ 1/2 * (log x - a*log 2) ∧ 1/2 * (log x - a*log 2) ≤ s+t^45/(1-t^2) := by
  have h1 := sum_range_le_log_div ht h 22
  have h2 := log_div_le_sum_range_add ht h 22
  rw [e,log_div hx.ne' (by positivity),log_pow] at h1 h2
  exact ⟨h1,h2⟩
lemma l0 :
    6931471805599453093/10^19 ≤ log (2/1)-0*log 2 ∧
    log (2/1)-0*log 2 ≤ 6931471805599453096/10^19 := by
  have h := bracket (x:=2/1) (t:=1/3) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l1 :
    4758459048699639141/10^19 ≤ log (206/1)-7*log 2 ∧
    log (206/1)-7*log 2 ≤ 4758459048699639144/10^19 := by
  have h := bracket (x:=206/1) (t:=78/334) 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l2 :
    1573921737514292983/10^19 ≤ log (206/22)-3*log 2 ∧
    log (206/22)-3*log 2 ≤ 1573921737514292986/10^19 := by
  have h := bracket (x:=206/22) (t:=30/382) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l3 :
    2527023535557541583/10^19 ≤ log (206/80)-1*log 2 ∧
    log (206/80)-1*log 2 ≤ 2527023535557541586/10^19 := by
  have h := bracket (x:=206/80) (t:=46/366) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l4 :
    4758459048699639141/10^19 ≤ log (412/1)-8*log 2 ∧
    log (412/1)-8*log 2 ≤ 4758459048699639144/10^19 := by
  have h := bracket (x:=412/1) (t:=156/668) 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l5 :
    1129404111805954610/10^19 ≤ log (412/23)-4*log 2 ∧
    log (412/23)-4*log 2 ≤ 1129404111805954613/10^19 := by
  have h := bracket (x:=412/23) (t:=44/780) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l6 :
    97561749453646896/10^19 ≤ log (412/102)-2*log 2 ∧
    log (412/102)-2*log 2 ≤ 97561749453646899/10^19 := by
  have h := bracket (x:=412/102) (t:=4/820) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma l7 :
    2527023535557541583/10^19 ≤ log (412/160)-1*log 2 ∧
    log (412/160)-1*log 2 ≤ 2527023535557541586/10^19 := by
  have h := bracket (x:=412/160) (t:=92/732) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

def noise : Fin 8 → ℝ := ![1,22,80,80,22,1,0,0]
def plus : Fin 8 → ℝ := ![1,23,102,160,102,23,1,0]
def entropy (v : Fin 8 → ℝ) (n : ℝ) :=
  (∑ i, v i * log (n / v i)) / (n * log 2)
def h := entropy noise 206
def g := entropy plus 412
def kappa := 4*g-3*h-2
theorem translate (i : Fin 8) : plus i = noise i + noise (i-1) := by
  fin_cases i <;> norm_num [noise,plus,Fin.reduceSub]
theorem entropies :
    (1.82376515629963072 < h ∧ h < 1.82376515629963075) ∧
    (2.03415316086577742 < g ∧ g < 2.03415316086577746) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  constructor
  · unfold h entropy
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    norm_num [noise,Fin.sum_univ_succ]
    have a := l0
    have b := l1
    simp only [div_one] at a b
    constructor <;> linarith [l2.1,l2.2,l3.1,l3.2]
  · unfold g entropy
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    norm_num [plus,Fin.sum_univ_succ]
    have a := l0
    have b := l4
    simp only [div_one] at a b
    constructor <;> linarith [l5.1,l5.2,l6.1,l6.2,l7.1,l7.2]
theorem constants :
    0.210388004566 < g-h ∧ g-h < 0.210388004567 ∧
    0.665317174564 < kappa ∧ kappa < 0.665317174565 ∧
    3.006085032014 < 2/kappa ∧ 2/kappa < 3.006085032015 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := entropies
  have hk : 0 < kappa := by unfold kappa; linarith
  rw [lt_div_iff₀ hk,div_lt_iff₀ hk]
  unfold kappa
  constructor <;> repeat' first | constructor | linarith

end BitOT.Noise
end
#print axioms BitOT.Noise.translate
#print axioms BitOT.Noise.entropies
#print axioms BitOT.Noise.constants

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Sampling

structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  tot : ∑ a, w a = 1
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {n : ℕ}
def avg (p : Law A) (f : A → ℝ) := ∑ x, p.w x * f x
def draws (p : Law A) (n : ℕ) : Law (Fin n → A) where
  w x := ∏ i, p.w (x i)
  nn x := prod_nonneg fun i _ => p.nn _
  tot := by rw [← Fintype.prod_sum (fun _ : Fin n => p.w)]; simp [p.tot]
def mean (n : ℕ) (f : A → ℝ) (x : Fin n → A) := (∑ i, f (x i)) / n
theorem exchange (p : Law A) (q : Law B) (f : A → B → ℝ) :
    avg p (fun a => avg q (f a)) = avg q (fun b => avg p fun a => f a b) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
lemma mono (p : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)
lemma sum_avg (p : Law A) (f : I → A → ℝ) :
    avg p (fun x => ∑ i, f i x) = ∑ i, avg p (f i) := by
  simp only [avg,mul_sum]; rw [sum_comm]
lemma div_avg (p : Law A) (f : A → ℝ) (c : ℝ) :
    avg p (fun x => f x / c) = avg p f / c := by simp only [avg,← mul_div_assoc,sum_div]
lemma plus_avg (p : Law A) (f g : A → ℝ) :
    avg p (fun x => f x+g x) = avg p f + avg p g := by simp [avg,mul_add,sum_add_distrib]
lemma const_avg (p : Law A) (c : ℝ) (f : A → ℝ) :
    avg p (fun x => c*f x) = c*avg p f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..
lemma sq_le (p : Law A) (f : A → ℝ) : avg p f ^2 ≤ avg p (fun x => f x^2) := by
  let a := avg p f
  have h := sum_nonneg (s:=univ) fun x _ => mul_nonneg (p.nn x) (sq_nonneg (f x-a))
  simp only [sub_sq,mul_add,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul,
    p.tot,one_mul] at h
  have he : (∑ x, p.w x * 2 * f x) = 2*a := by
    unfold a avg;rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
  rw [he] at h
  change a^2 ≤ _
  unfold avg
  linarith
lemma independent (p : Law A) (f : Fin n → A → ℝ) :
    avg (draws p n) (fun x => ∏ i, f i (x i)) = ∏ i, avg p (f i) := by
  simp only [avg,draws,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => p.w a * f i a)).symm
lemma single (p : Law A) (i : Fin n) (f : A → ℝ) :
    avg (draws p n) (fun x => f (x i)) = avg p f := by
  have he := independent p (fun j a => if j=i then f a else 1)
  have hh (j : Fin n) :
      avg p (fun a => if j=i then f a else 1) = if j=i then avg p f else 1 := by
    by_cases h : j=i <;> simp [h,avg,p.tot]
  simpa [hh] using he
lemma two (p : Law A) (i j : Fin n) (f : A → ℝ) (h : i ≠ j) :
    avg (draws p n) (fun x => f (x i)*f (x j)) = avg p f * avg p f := by
  let F (k l : Fin n) (a : A) := if l=k then f a else 1
  have he := independent p (fun l a => F i l a * F j l a)
  have hh (l : Fin n) : avg p (fun a => F i l a * F j l a) =
      (if l=i then avg p f else 1)*(if l=j then avg p f else 1) := by
    by_cases u : l=i
    · subst l; simp [F,h]
    by_cases v : l=j
    · subst l; simp [F,h.symm]
    simp [F,u,v,avg,p.tot]
  simp_rw [hh,prod_mul_distrib] at he
  simpa [F] using he
lemma first (p : Law A) (f : A → ℝ) (hn : 0 < n) : avg (draws p n) (mean n f) = avg p f := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold mean
  rw [div_avg,sum_avg (draws p n) (fun (i : Fin n) (x : Fin n → A) => f (x i))]
  simp [single,nsmul_eq_mul,h]
theorem second (p : Law A) (f : A → ℝ) (hn : 0 < n) :
    avg (draws p n) (fun x => mean n f x ^2) ≤ (avg p f)^2 + avg p (fun a => f a ^2)/n := by
  let a := avg p f
  let b := avg p (fun a => f a ^ 2)
  have hp : (0:ℝ) < n := by positivity
  have h (i j : Fin n) :
      avg (draws p n) (fun x => f (x i)*f (x j)) ≤ a^2 + if i=j then b else 0 := by
    by_cases he : i=j
    · subst j
      simp only [ite_true]
      rw [single p i (fun x => f x*f x)]
      simpa only [b,sq] using (show b ≤ a^2+b from le_add_of_nonneg_left (sq_nonneg a))
    · simp only [he,ite_false,add_zero]
      rw [two _ _ _ _ he]
      exact le_of_eq (sq _).symm
  have hm (x : Fin n → A) : mean n f x ^ 2 =
      (∑ i, ∑ j, f (x i)*f (x j)) / (n:ℝ)^2 := by
    rw [mean,div_pow,sq (∑ i, f (x i)),sum_mul]
    simp only [mul_sum]
  simp_rw [hm]
  rw [div_avg,sum_avg (draws p n) (fun (i : Fin n) (x : Fin n → A) => ∑ j, f (x i)*f (x j))]
  have hh (i : Fin n) := sum_avg (draws p n) (fun (j : Fin n) (x : Fin n → A) => f (x i)*f (x j))
  simp_rw [hh]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    sum_le_sum fun j _ => h i j) (by positivity)).trans ?_
  simp [sum_add_distrib,nsmul_eq_mul]
  change ((n:ℝ)*(n*a^2)+n*b) / (n:ℝ)^2 ≤ a^2 + b/n
  exact le_of_eq (by field_simp)

end BitOT.Sampling
end
#print axioms BitOT.Sampling.independent
#print axioms BitOT.Sampling.two
#print axioms BitOT.Sampling.first
#print axioms BitOT.Sampling.second

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Sampling
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {n : ℕ}

def lists (n : ℕ) (f : A → B → ℝ) (x : Fin n → A) (y : Fin n → B) :=
  mean n (fun a => mean n (f a) y) x
def mass (p : Law A) (q : Law B) (f : A → B → ℝ) := avg p (fun a => avg q (f a))
def sample (p : Law A) (q : Law B) (n : ℕ) (f : (Fin n → A) → (Fin n → B) → ℝ) :=
  avg (draws q n) (fun y => avg (draws p n) fun x => f x y)
theorem mean_lists (p : Law A) (q : Law B) (hn : 0 < n) (f : A → B → ℝ) :
    sample p q n (lists n f) = mass p q f := by
  unfold sample lists
  simp_rw [first _ _ hn]
  rw [exchange (draws q n) p (fun y a => mean n (f a) y)]
  simp_rw [first _ _ hn]
  rfl
lemma sq_avg (p : Law A) (f : A → ℝ) {b : ℝ} (lo : ∀ a, 0 ≤ f a) (hi : ∀ a, f a ≤ b) :
    avg p (fun a => f a ^ 2) ≤ b*avg p f := by
  rw [← const_avg]
  exact mono p fun a => by rw [sq];exact mul_le_mul_of_nonneg_right (hi a) (lo a)
lemma avg_nn (p : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg p f :=
  sum_nonneg fun x _ => mul_nonneg (p.nn _) (h x)
theorem moment (p : Law A) (q : Law B) (hn : 0 < n) (f : A → B → ℝ) {b e t : ℝ}
    (lo : ∀ a y, 0 ≤ f a y) (hi : ∀ a y, f a y ≤ t)
    (rows : ∀ a, avg q (f a) ≤ e) (cols : ∀ y, avg p (fun a => f a y) ≤ e)
    (cell : mass p q f ≤ b) :
    sample p q n (fun x y => lists n f x y ^2) ≤
      mass p q f * (b+2*e/n+t/(n:ℝ)^2) := by
  let r (a : A) := avg q (f a)
  let c (y : B) := avg p (fun a => f a y)
  let g (y : Fin n → B) (a : A) := mean n (f a) y
  let m := mass p q f
  have hr (a : A) : 0 ≤ r a := avg_nn _ (lo a)
  have hm : 0 ≤ m := avg_nn p hr
  have hc : avg q c = m := (exchange p q f).symm
  have hg (y : Fin n → B) : avg p (g y) = mean n c y := by
    unfold g mean
    rw [div_avg,sum_avg p (fun i a => f a (y i))]
  have h1 : avg (draws q n) (fun y => avg p (g y) ^2) ≤ m*b+e*m/n := by
    simp_rw [hg]
    have hs := second q c hn
    have hsq := sq_avg q c (fun y => avg_nn _ fun a => lo a y) cols
    rw [hc] at hs hsq
    apply hs.trans
    exact add_le_add (by rw [sq];exact mul_le_mul_of_nonneg_left cell hm)
      (div_le_div_of_nonneg_right hsq (by positivity))
  have h2 : avg (draws q n) (fun y => avg p (fun a => g y a ^2)) ≤ e*m+t*m/n := by
    rw [exchange (draws q n) p (fun y a => g y a^2)]
    calc
      _ ≤ avg p (fun a => r a ^ 2 + (t*r a)/n) := by
        refine mono _ fun a => (second q (f a) hn).trans ?_
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (sq_avg q _ (lo a) (hi a)) (by positivity))
      _ ≤ _ := by
        rw [plus_avg,div_avg,const_avg]
        exact add_le_add (sq_avg p r hr rows) le_rfl
  have h3 := mono (draws q n) fun y => second p (g y) hn
  rw [plus_avg,div_avg] at h3
  apply h3.trans
  apply (add_le_add h1 (div_le_div_of_nonneg_right h2 (show (0:ℝ) ≤ n by positivity))).trans
  change _ ≤ m * _
  exact le_of_eq (by ring)
theorem sparse_square (v : I → ℝ) (k : ℕ) (h : #{i | v i ≠ 0} ≤ k) :
    (∑ i, v i)^2 ≤ k * (∑ i, v i ^2) := by
  let S := univ.filter fun i => v i ≠ 0
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  have hs : ∑ i ∈ S, v i = ∑ i, v i := by
    simp [S,sum_filter]
    exact sum_congr rfl fun i _ => by split <;> simp_all
  have hs' : ∑ i ∈ S, v i^2 = ∑ i, v i^2 := by
    simp [S,sum_filter]
    exact sum_congr rfl fun i _ => by split <;> simp_all
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hs,hs'] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sum_nonneg fun _ _ => sq_nonneg _))

end BitOT.Sampling
end
#print axioms BitOT.Sampling.mean_lists
#print axioms BitOT.Sampling.moment
#print axioms BitOT.Sampling.sparse_square

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Sampling
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {n : ℕ}

theorem list_cauchy (p : Law A) (q : Law B) (hn : 0 < n) (f : I → A → B → ℝ)
    (k : ℕ) (sparse : ∀ x y, #{i | lists n (f i) x y ≠ 0} ≤ k) :
    (∑ i, mass p q (f i))^2 ≤ k *
      ∑ i, sample p q n (fun x y => lists n (f i) x y ^2) := by
  let w (x : Fin n → A) (y : Fin n → B) := ∑ i, lists n (f i) x y
  have linear (g : I → (Fin n → A) → (Fin n → B) → ℝ) :
      sample p q n (fun x y => ∑ i, g i x y) = ∑ i, sample p q n (g i) := by
    have h1 (y : Fin n → B) := sum_avg (draws p n) (fun i x => g i x y)
    simp only [sample,h1]
    exact sum_avg (draws q n) (fun i y => avg (draws p n) fun x => g i x y)
  have h : sample p q n w = ∑ i, mass p q (f i) := by
    unfold w
    rw [linear (fun i => lists n (f i))]
    simp_rw [mean_lists p q hn]
  rw [← h,← linear (fun i x y => lists n (f i) x y^2)]
  refine (sq_le (draws q n) (fun y => avg (draws p n) fun x => w x y)).trans ?_
  unfold sample
  rw [← const_avg]
  refine mono _ fun y => (sq_le (draws p n) fun x => w x y).trans ?_
  rw [← const_avg]
  exact mono _ fun x => sparse_square _ _ (sparse x y)
theorem bin_bound [Nonempty I] (p : Law A) (q : Law B) (hn : 0 < n) (f : I → A → B → ℝ)
    (k : ℕ) (sparse : ∀ x y, #{i | lists n (f i) x y ≠ 0} ≤ k)
    {b e t : ℝ} (lo : ∀ i a y, 0 ≤ f i a y) (hi : ∀ i a y, f i a y ≤ t)
    (rows : ∀ i a, avg q (f i a) ≤ e) (cols : ∀ i y, avg p (fun a => f i a y) ≤ e)
    (cell : ∀ i, mass p q (f i) ≤ b) :
    ∑ i, mass p q (f i) ≤ k * (b+2*e/n+t/(n:ℝ)^2) := by
  let m := ∑ i, mass p q (f i)
  have hm : 0 ≤ m := sum_nonneg fun i _ => avg_nn p fun a => avg_nn q (lo i a)
  have h := (list_cauchy p q hn f k sparse).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => moment p q hn (f i) (lo i) (hi i) (rows i) (cols i) (cell i))
    (Nat.cast_nonneg _))
  rw [← sum_mul] at h
  by_cases hv : m = 0
  · have hv' : 0 ≤ b+2*e/n+t/(n:ℝ)^2 := by
      have hp : Nonempty A := by
        by_contra! hA
        simpa using p.tot
      have hq : Nonempty B := by
        by_contra! hB
        simpa using q.tot
      obtain ⟨a⟩ := hp
      obtain ⟨y⟩ := hq
      let i := Classical.arbitrary I
      have hb := (avg_nn p (fun a => avg_nn q (lo i a))).trans (cell i)
      have he := (avg_nn q (lo i a)).trans (rows i a)
      have ht := (lo i a y).trans (hi i a y)
      positivity
    rw [show (∑ i, mass p q (f i))=0 from hv]
    positivity
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm (Ne.symm hv))
    unfold m
    linarith
lemma likelihood (p q : Law A) {t : ℝ} (ht : 0 < t) :
    avg p (fun i => if t*p.w i < q.w i then 1 else 0) ≤ 1/t := by
  rw [le_div_iff₀ ht,avg,sum_mul,← q.tot]
  refine sum_le_sum fun i _ => ?_
  split
  next h => rw [q.tot,mul_one,mul_comm];exact h.le
  · simpa using q.nn i
lemma posterior (m q : ℝ) (_hm : 0 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 4*m)
    (s : ℝ) (hs : s < 0.22) (a b c : ℝ)
    (h1 : a ≤ 0.03*m) (h2 : b ≤ q*s+0.03*m) (h3 : c ≤ 0.03*m) :
    a+b+c-m ≤ -0.03*m := by nlinarith

end BitOT.Sampling
end
#print axioms BitOT.Sampling.list_cauchy
#print axioms BitOT.Sampling.bin_bound
#print axioms BitOT.Sampling.likelihood
#print axioms BitOT.Sampling.posterior

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Sampling
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {n : ℕ}

open Real
theorem inverse_mean (p q : Law A) : avg p (fun x => (p.w x/q.w x)⁻¹) ≤ 1 := by
  refine le_trans ?_ q.tot.le
  refine sum_le_sum fun x _ => ?_
  dsimp only
  rw [inv_div]
  by_cases h : p.w x = 0
  · simpa [h] using q.nn x
  · exact (mul_div_cancel₀ _ h).le
theorem cell_mean (p : Law A) (f : A → I) :
    avg p (fun x => (avg p (fun y => if f y=f x then 1 else 0))⁻¹) ≤ Fintype.card I := by
  let b (i : I) := avg p (fun y => if f y=i then 1 else 0)
  have h (x : A) : (b (f x))⁻¹ = ∑ i : I, (b i)⁻¹ * (if f x=i then 1 else 0) := by simp
  change avg p (fun x => (b (f x))⁻¹) ≤ _
  simp_rw [h]
  rw [sum_avg p (fun i x => (b i)⁻¹ * (if f x=i then 1 else 0))]
  have he (i : I) : avg p (fun x => (b i)⁻¹ * (if f x=i then 1 else 0)) ≤ 1 := by
    rw [const_avg]
    change (b i)⁻¹ * b i ≤ 1
    by_cases hb : b i = 0
    · simp [hb]
    exact (inv_mul_cancel₀ hb).le
  exact (sum_le_sum fun i _ => he i).trans (by simp)
def info (b r : ℝ) := -logb 2 b - logb 2 r
theorem tail_point {b r K L : ℝ} (hb : 0 < b) (hr : 0 < r) (hl : 0 ≤ L) :
    info b r ≤ L + K*(if L < info b r then 1 else 0) +
      (log 2)⁻¹ * ((2:ℝ)^(-K)*b⁻¹ + r⁻¹) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  split
  · have h₁ := log_le_sub_one_of_pos (show 0 < (2:ℝ)^(-K)*b⁻¹ by positivity)
    have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [log_mul (by positivity) (by positivity),log_inv,log_rpow (by norm_num)] at h₁
    rw [log_inv] at h₂
    rw [info,logb,logb]
    rw [← neg_div,← sub_div,div_le_iff₀ hp,add_mul, mul_right_comm (log 2)⁻¹ _ (log 2),inv_mul_cancel₀ hp.ne']
    nlinarith
  next h =>
    rw [mul_zero,add_zero]
    exact (le_of_not_gt h).trans (le_add_of_nonneg_right (by positivity))
theorem information_tail (p : Law A) (b r : A → ℝ) (hb : ∀ x, 0 < b x) (hr : ∀ x, 0 < r x)
    (L K D δ : ℝ) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (cells : avg p (fun x => (b x)⁻¹) ≤ D) (ratio : avg p (fun x => (r x)⁻¹) ≤ 1)
    (bad : avg p (fun x => if L < info (b x) (r x) then 1 else 0) ≤ δ) :
    avg p (fun x => info (b x) (r x)) ≤ L + K*δ + (log 2)⁻¹ * ((2:ℝ)^(-K)*D+1) := by
  have h := mono p fun x => tail_point (K:=K) (hb x) (hr x) hl
  have hl' : avg p (fun _ => L) = L := by simp [avg,← sum_mul,p.tot]
  rw [plus_avg,plus_avg,hl',const_avg,const_avg,plus_avg,const_avg] at h
  have hp : 0 < log 2 := log_pos (by norm_num)
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left bad hk))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left cells (by positivity)) ratio)
      (by positivity)))
theorem call_bound {m q loss entropy mi : ℝ} (hq : 0 ≤ q) (count : entropy-mi ≤ loss)
    (budget : mi ≤ q*(2*Noise.g-Noise.h-2))
    (leak : 2*m-entropy ≤ 1+2*q*(Noise.g-Noise.h)) :
    3.006085032014 * (m-(1+loss)/2) ≤ q := by
  have ha : 2*m-1-loss ≤ q*Noise.kappa := information m q Noise.h Noise.g loss entropy mi count budget leak
  have hk : 0 < Noise.kappa := by linarith [Noise.constants.2.2.1]
  have h := (lt_div_iff₀ hk).mp Noise.constants.2.2.2.2.1
  linarith only [ha,mul_le_mul_of_nonneg_left h.le hq]

end BitOT.Sampling
end
#print axioms BitOT.Sampling.inverse_mean
#print axioms BitOT.Sampling.cell_mean
#print axioms BitOT.Sampling.information_tail
#print axioms BitOT.Sampling.call_bound

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Sampling
variable {Ω : Type} [Fintype Ω]
structure Space (Ω : Type) [Fintype Ω] extends Law Ω where
  pos : ∀ x, 0 < w x

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nn (P) : 0 ≤ ind P := by unfold ind;split <;> simp
lemma ind_le (P) : ind P ≤ 1 := by unfold ind;split <;> simp
lemma ind_mono {P Q} (h : P → Q) : ind P ≤ ind Q := by
  by_cases H : P
  · simp [ind,H,h H]
  · simpa [ind,H] using ind_nn Q

lemma av_const (p : Law Ω) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg,←sum_mul,p.tot,one_mul]
lemma av_sub (p : Law Ω) (f g : Ω → ℝ) : avg p (fun x => f x-g x) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]
lemma av_le (p : Law Ω) {f : Ω → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : avg p f ≤ c :=
  (mono p (g:=fun _ => c) h).trans_eq (av_const p c)
lemma av_congr (p : Law Ω) {f g : Ω → ℝ} (h : ∀ x, 0 < p.w x → f x = g x) :
    avg p f = avg p g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with e|e
  · rw [←e,zero_mul,zero_mul]
  · rw [h x e]

namespace Space
variable (p : Space Ω) (A B C : Setoid Ω)
def prob (x : Ω) := avg p.toLaw (fun y => ind (A.r x y))
theorem positive (x : Ω) : 0 < p.prob A x := by
  apply lt_of_lt_of_le _ (single_le_sum (s:=univ) (f:=fun y => p.w y * ind (A.r x y))
    (fun y _ => mul_nonneg (p.nn y) (ind_nn _)) (mem_univ x))
  simpa [ind,A.refl x] using p.pos x
theorem same {x y : Ω} (h : A.r x y) : p.prob A x = p.prob A y := by
  exact av_congr _ fun z _ => congrArg ind (propext ⟨A.trans (A.symm h),A.trans h⟩)

def post (x : Ω) := p.prob (A ⊓ B) x / p.prob B x
theorem post_pos (x : Ω) : 0 < p.post A B x := div_pos (p.positive _ _) (p.positive _ _)
theorem post_same {x y : Ω} (h : (A ⊓ B).r x y) : p.post A B x = p.post A B y := by
  rw [post,post,p.same _ h,p.same B h.2]
def δ (x y : Ω) := ind (A.r x y) / p.prob A x
theorem δ_nonneg (x y : Ω) : 0 ≤ p.δ A x y := div_nonneg (ind_nn _) (p.positive _ _).le
theorem δ_swap (x y : Ω) : p.δ A x y = p.δ A y x := by
  by_cases h : A.r x y
  · simp [δ,ind,h,A.symm h,p.same A h]
  · simp [δ,ind,h,show ¬A.r y x from fun e => h (A.symm e)]
theorem δ_avg (x : Ω) : avg p.toLaw (p.δ A x) = 1 := by
  unfold δ
  rw [div_avg]
  exact div_self (p.positive A x).ne'
def given (x : Ω) : Law Ω where
  w y := p.w y * p.δ A x y
  nn _ := mul_nonneg (p.nn _) (p.δ_nonneg _ _ _)
  tot := p.δ_avg A x

theorem cond (x : Ω) (f : Ω → ℝ) : avg (p.given A x) f =
    avg p.toLaw (fun y => p.δ A x y * f y) := by simp [given,avg,mul_assoc]
theorem related {x y : Ω} (h : 0 < (p.given A x).w y) : A.r x y := by
  by_contra he
  simp [given,δ,ind,he] at h
theorem tower (f : Ω → ℝ) : avg p.toLaw (fun x => avg (p.given A x) f) = avg p.toLaw f := by
  simp_rw [cond]
  rw [exchange p.toLaw p.toLaw (fun x y => p.δ A x y * f y)]
  exact av_congr _ fun y _ => by
    simp_rw [fun x => p.δ_swap A x y,mul_comm _ (f y)]
    rw [const_avg,δ_avg,mul_one]
theorem event (x : Ω) : avg (p.given B x) (fun y => ind (A.r x y)) = p.post A B x := by
  rw [cond,post,prob,←div_avg]
  refine av_congr _ (fun y _ => ?_)
  change p.δ B x y * ind (A.r x y) = ind (A.r x y ∧ B.r x y) / _
  by_cases h : A.r x y <;> simp [δ,ind,h]

theorem coarse {B C : Setoid Ω} (h : C ≤ B) (x : Ω) :
    avg (p.given C x) (fun y => (p.post A C y)⁻¹ * p.post A B y) ≤ 1 := by
  let f (y z : Ω) := (p.post A C y)⁻¹ * ind (A.r y z)
  have e (y : Ω) (hy : 0 < (p.given C x).w y) : (p.post A C y)⁻¹ * p.post A B y =
      avg (p.given B x) (f y) := by
    have hb : B.r x y := h (p.related C hy)
    have hpost : avg (p.given B x) (fun z => ind (A.r y z)) = p.post A B y := by
      have hg : p.given B x = p.given B y := by
        have eq : p.δ B x = p.δ B y :=
          funext fun z => by simp only [δ,p.same B hb,show B.r x z ↔ B.r y z from
            ⟨B.trans (B.symm hb),B.trans hb⟩]
        simp [given,eq]
      rw [hg,event]
    unfold f
    rw [const_avg,hpost]
  rw [av_congr _ e,exchange]
  apply av_le
  intro z
  by_cases he : ∃ y, C.r x y ∧ A.r y z
  · obtain ⟨y,hy,hz⟩ := he
    have hg : p.δ C x = p.δ C y :=
      funext fun w => by simp only [δ,p.same C hy,show C.r x w ↔ C.r y w from
        ⟨C.trans (C.symm hy),C.trans hy⟩]
    have gg : p.given C x = p.given C y := by simp [given,hg]
    rw [gg]
    have hw (w) (h : 0 < (p.given C y).w w) :
        f w z = (p.post A C y)⁻¹ * ind (A.r y w) := by
      have eq : A.r w z ↔ A.r y w :=
        ⟨fun e => A.trans hz (A.symm e),fun e => A.trans (A.symm e) hz⟩
      by_cases ha : A.r y w
      · unfold f
        rw [← p.post_same A C (x:=y) (y:=w) ⟨ha,p.related C h⟩,eq]
      · simp [f,eq,ind,ha]
    rw [av_congr _ hw,const_avg,event,inv_mul_cancel₀ (p.post_pos _ _ _).ne']
  · have hw (w) (h : 0 < (p.given C x).w w) : f w z = 0 := by
      simp [f,ind,show ¬A.r w z from fun e => he ⟨_,p.related C h,e⟩]
    rw [av_congr _ hw,av_const];norm_num

theorem ratio {B C : Setoid Ω} (h : C ≤ B) :
    avg p.toLaw (fun y => p.post A B y / p.post A C y) ≤ 1 := by
  simp_rw [div_eq_inv_mul]
  rw [← p.tower C]
  exact av_le _ (p.coarse A h)
end Space
end BitOT.Sampling
end

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Sampling
variable {Ω : Type} [Fintype Ω]
namespace Space
variable (p : Space Ω)
def lg (x : ℝ) := logb 2 x
theorem ld {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x-lg y :=
  logb_div hx.ne' hy.ne'
theorem lm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x+lg y :=
  logb_mul hx.ne' hy.ne'
theorem lm_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  logb_le_logb_of_le (by norm_num) hx h
def H (A : Setoid Ω) := 0 - avg p.toLaw (fun x => lg (p.prob A x))
def HC (A B : Setoid Ω) := p.H (A ⊓ B) - p.H B
def MI (A B C : Setoid Ω) := p.H (A ⊓ C)+p.H (B ⊓ C)-p.H C-p.H (A ⊓ B ⊓ C)
theorem expected (A B : Setoid Ω) : avg p.toLaw (fun x => lg (p.post A B x)) = -p.HC A B := by
  simp only [post,ld (p.positive _ _) (p.positive _ _),av_sub,HC,H];ring
theorem conditioning (A : Setoid Ω) {B C : Setoid Ω} (h : C ≤ B) :
    p.HC A C ≤ p.HC A B := by
  let f := fun y => p.post A B y / p.post A C y
  have hn (y) : 0 < f y := div_pos (p.post_pos _ _ _) (p.post_pos _ _ _)
  have hlg : avg p.toLaw (fun y => lg (f y)) ≤ 0 := by
    have h1 := mono p.toLaw (fun y => div_le_div_of_nonneg_right
      (log_le_sub_one_of_pos (hn y)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    rw [div_avg,div_avg,av_sub,av_const] at h1
    unfold lg logb
    rw [div_avg]
    exact h1.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (p.ratio A h))
      (log_nonneg (by norm_num)))
  simp only [f,ld (p.post_pos _ _ _) (p.post_pos _ _ _),av_sub,expected] at hlg
  linarith
theorem swap (A B C : Setoid Ω) : p.MI A B C = p.MI B A C := by
  unfold MI;rw [inf_comm A B,add_comm]
theorem data (A C : Setoid Ω) {B D : Setoid Ω} (h : D ⊓ C ≤ B) :
    p.MI A B C ≤ p.MI A D C := by
  have h1 := p.conditioning A (le_inf h (show D ⊓ C ≤ C from inf_le_right))
  unfold HC at h1
  rw [←inf_assoc,←inf_assoc] at h1
  unfold MI;linarith

omit [Fintype Ω] in
inductive Chat (L R : Setoid Ω) : Setoid Ω → Prop
  | nil : Chat L R ⊤
  | step {T Q} : Chat L R T → Q ≤ T → (L ⊓ T ≤ Q ∨ R ⊓ T ≤ Q) → Chat L R Q

variable {L R T : Setoid Ω}
omit [Fintype Ω] in
theorem Chat.fixed (h : Chat L R T) : L ⊓ R ≤ T := by
  induction h with
  | nil => exact le_top
  | step _ _ he ih =>
    exact he.elim (fun h => (le_inf inf_le_left ih).trans h) (fun h => (le_inf inf_le_right ih).trans h)
theorem message {Q : Setoid Ω} (W : Setoid Ω) (hq : Q ≤ T) (hl : L ⊓ T ≤ Q) :
    p.MI L R (Q ⊓ W) ≤ p.MI L R (T ⊓ W) := by
  have h : L ⊓ (Q ⊓ W) = L ⊓ (T ⊓ W) := by
    rw [←inf_assoc,←inf_assoc]
    exact congrArg (· ⊓ W) (le_antisymm (inf_le_inf_left _ hq) (le_inf inf_le_left hl))
  have hr : L ⊓ R ⊓ (Q ⊓ W) = L ⊓ R ⊓ (T ⊓ W) := by
    rw [inf_comm L R,inf_assoc,inf_assoc R L,h]
  have he := p.conditioning R (inf_le_inf_right W hq)
  unfold MI
  rw [h,hr];unfold HC at he;linarith
theorem transcript (W : Setoid Ω) (h : Chat L R T) :
    p.MI L R (T ⊓ W) ≤ p.MI L R W := by
  induction h with
  | nil => simp
  | step _ hq he ih =>
    refine le_trans ?_ ih
    rcases he with hl|hr
    · exact p.message W hq hl
    · rw [p.swap,p.swap L R]
      exact p.message W hq hr

theorem residual (D E W : Setoid Ω) (h : Chat L R T) (hd : L ⊓ T ≤ D) (he : R ⊓ T ≤ E)
    (q : ℝ) (base : p.MI L R ⊤ ≤ q) (hw : 3*q ≤ p.H W)
    (hl : p.HC W L = q*Noise.g) (hr : p.HC W R = q*Noise.g)
    (hlr : p.HC W (L ⊓ R) = q*Noise.h) :
    p.MI D E (T ⊓ W) ≤ q*(2*Noise.g-Noise.h-2) := by
  refine (p.data D _ (show R ⊓ (T ⊓ W) ≤ E from (inf_le_inf_left _ inf_le_left).trans he)).trans ?_
  rw [p.swap]
  refine (p.data R _ (show L ⊓ (T ⊓ W) ≤ D from (inf_le_inf_left _ inf_le_left).trans hd)).trans ?_
  rw [p.swap]
  apply (p.transcript W h).trans
  have ht : p.H ⊤ = 0 := by
    have hh (x) : p.prob ⊤ x = 1 := by
      have e : ∀ y, (⊤ : Setoid Ω).r x y := fun _ => trivial
      simp [prob,ind,e,av_const]
    simp [H,hh,lg,av_const]
  simp only [MI,inf_top_eq,ht] at base
  rw [HC,inf_comm] at hl hr hlr
  unfold MI;linarith

theorem loss (X E W : Setoid Ω) (h : Chat L R T) (hx : L ≤ X) (he : R ⊓ T ≤ E)
    (hR : p.HC W (E ⊓ T) ≤ p.HC W R) :
    p.HC X (E ⊓ T) - p.HC X ((E ⊓ T) ⊓ W) ≤ p.HC W R - p.HC W (L ⊓ R) := by
  have hh : L ⊓ R ≤ E ⊓ T := le_inf ((le_inf inf_le_right h.fixed).trans he) h.fixed
  have hc := p.conditioning W (le_inf (inf_le_left.trans hx) hh)
  unfold HC at *
  rw [inf_comm W (E ⊓ T)] at hR
  rw [inf_comm W (X ⊓ _)] at hc
  rw [←inf_assoc X (E ⊓ T)]
  linarith
end Space
end BitOT.Sampling
end

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Sampling.Space
variable {Ω : Type} [Fintype Ω] (p : Space Ω) (S A B : Setoid Ω)
def rel (z : Ω) := p.post B A z * p.prob S z / p.prob B z
theorem rel_pos (z : Ω) : 0 < p.rel S A B z :=
  div_pos (mul_pos (p.post_pos _ _ _) (p.positive _ _)) (p.positive _ _)
theorem rel_same {x y} (ha : A.r x y) (hb : B.r x y) (hs : S.r x y) :
    p.rel S A B x = p.rel S A B y := by
  rw [rel,rel,p.post_same B A (x:=x) (y:=y) ⟨hb,ha⟩,p.same B hb,p.same S hs]
theorem δ_sum {A S : Setoid Ω} (h : A ≤ S) (c z) :
    avg (p.given S c) (fun x => p.δ A x z) * p.prob S z = ind (S.r c z) := by
  rw [cond]
  have hf (x) : p.δ S c x * p.δ A x z = p.δ S c z * p.δ A z x := by
    rw [δ_swap p A x z]
    by_cases hx : A.r z x
    · have hh : S.r c x ↔ S.r c z :=
        ⟨fun q => S.trans q (S.symm (h hx)),fun q => S.trans q (h hx)⟩
      simp only [δ,hh]
    · simp [δ,ind,hx]
  simp_rw [hf]
  rw [const_avg,δ_avg,mul_one,δ]
  by_cases h : S.r c z
  · rw [p.same _ h,div_mul_cancel₀ _ (p.positive _ _).ne']
  · simp [ind,h]
def cross (K : Ω → Prop) (x y : Ω) :=
  avg p.toLaw fun z => p.δ A x z * (p.δ B y z * (p.prob S z * ind (K z)))
theorem flip (K : Ω → Prop) (x y) : p.cross S A B K x y = p.cross S B A K y x :=
  av_congr _ fun _ _ => mul_left_comm ..
theorem cn (K : Ω → Prop) (x y) : 0 ≤ p.cross S A B K x y :=
  avg_nn _ fun _ => mul_nonneg (p.δ_nonneg _ _ _) (mul_nonneg (p.δ_nonneg _ _ _)
    (mul_nonneg (p.positive _ _).le (ind_nn _)))
theorem support {K : Ω → Prop} {x y} (h : p.cross S A B K x y ≠ 0) :
    ∃ z, K z ∧ A.r x z ∧ B.r y z := by
  by_contra! hn
  apply h
  unfold cross
  have hz (z) : p.δ A x z * (p.δ B y z * (p.prob S z * ind (K z))) = 0 := by
    by_cases hk : K z
    · by_cases ha : A.r x z
      · simp [δ,ind,hn z hk ha]
      · simp [δ,ind,ha]
    · simp [ind,hk]
  simp_rw [hz,av_const]

theorem cross_hi {A S : Setoid Ω} (ha : A ≤ S) {K : Ω → Prop} {u : ℝ} (hu : 0 ≤ u)
    (hk : ∀ z, K z → p.rel S A B z ≤ u) (x y) : p.cross S A B K x y ≤ u := by
  by_cases h : p.cross S A B K x y = 0
  · exact h.trans_le hu
  obtain ⟨z,hz,hx,hy⟩ := p.support _ _ _ h
  apply le_trans _ (hk z hz)
  unfold cross
  rw [←cond]
  have hg : p.given A x = p.given A z := by
    have hd : p.δ A x = p.δ A z := funext fun v => by
      simp only [δ,p.same A hx,show A.r x v ↔ A.r z v from ⟨A.trans (A.symm hx),A.trans hx⟩]
    simp [given,hd]
  rw [hg,rel,←event,mul_comm _ (p.prob S z),←const_avg,←div_avg]
  refine le_trans (le_of_eq (av_congr (p.given A z) (g:=fun w =>
    ind (B.r z w) / p.prob B z * (p.prob S z * ind (K w))) (fun w hw => ?_))) ?_
  · have ha' := p.related A hw
    rw [δ,p.same S (S.symm (ha ha')),p.same B hy,show B.r y w ↔ B.r z w from ⟨B.trans (B.symm hy),B.trans hy⟩]
  apply mono
  intro w
  have hn := p.positive S z
  have hn' := p.positive B z
  by_cases hk : K w <;> by_cases hb : B.r z w <;> simp [ind,hk,hb] <;>
    first | positivity | apply le_of_eq;ring

theorem row {B S : Setoid Ω} (h : B ≤ S) {c : Ω} {K : Ω → Prop} (hc : ∀ z, K z → S.r c z) (x) :
    avg (p.given S c) (p.cross S A B K x) = avg (p.given A x) (fun z => ind (K z)) := by
  unfold cross
  rw [exchange (p.given S c) p.toLaw (fun y z => p.δ A x z * (p.δ B y z * (p.prob S z * ind (K z)))),cond p A]
  refine av_congr _ fun z _ => ?_
  rw [const_avg]
  simp_rw [mul_comm _ (p.prob S z * _)]
  rw [const_avg]
  by_cases hk : K z
  · have hz := p.δ_sum h c z
    rw [ind,ite_eq_left (hc z hk)] at hz
    simp only [ind,hk,ite_true,mul_one,one_mul,mul_comm (p.prob S z),hz]
  · simp [ind,hk]
theorem twice {A B S : Setoid Ω} (ha : A ≤ S) (hb : B ≤ S) {c : Ω} {K : Ω → Prop}
    (hc : ∀ z, K z → S.r c z) :
    mass (p.given S c) (p.given S c) (p.cross S A B K) =
      avg (p.given S c) (fun z => ind (K z)) := by
  unfold mass
  simp_rw [p.row A hb hc]
  simp_rw [cond p A]
  rw [exchange (p.given S c) p.toLaw (fun x z => p.δ A x z * ind (K z)),cond]
  refine av_congr _ fun z _ => ?_
  simp_rw [mul_comm _ (ind _)]
  rw [const_avg]
  by_cases hk : K z
  · have hz := p.δ_sum ha c z
    rw [ind,ite_eq_left (hc z hk)] at hz
    rw [δ,p.same S (hc z hk)]
    simp [ind,hk,hc z hk,(eq_div_iff (p.positive S z).ne').mpr hz]
  · simp [ind,hk]
end BitOT.Sampling.Space
end

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Sampling.Space
variable {Ω I : Type} [Fintype Ω] [Fintype I] (p : Space Ω)
theorem cutoff (A B : Setoid Ω) (K : Ω → Prop) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ z, K z → p.post A B z ≤ u) (eq : ∀ z w, K z → K w → A.r z w) (x) :
    avg (p.given B x) (fun w => ind (K w)) ≤ u := by
  by_cases ht : ∃ z, B.r x z ∧ K z
  · obtain ⟨z,hz,hz'⟩ := ht
    have hg : p.given B x = p.given B z := by
      have hd : p.δ B x = p.δ B z := funext fun v => by
        simp only [δ,p.same B hz,show B.r x v ↔ B.r z v from ⟨B.trans (B.symm hz),B.trans hz⟩]
      simp [given,hd]
    rw [hg]
    apply le_trans _ (h z hz')
    rw [←event]
    exact mono _ fun w => ind_mono (eq z w hz')
  · have hw (w) (hw : 0 < (p.given B x).w w) : ind (K w) = 0 := by
      simp [ind,show ¬ K w from fun h => ht ⟨_,p.related B hw,h⟩]
    rw [av_congr _ hw,av_const];exact hu

def sparse (S A B : Setoid Ω) (f : Ω → I) (m : ℕ) :=
  ∀ (n : ℕ) (c : Ω) (x y : Fin n → Ω),
    #{i | ∃ j k z, S.r c z ∧ A.r (x j) z ∧ B.r (y k) z ∧ f z = i} ≤ 24*m*n

theorem numeric {m : ℕ} {d l : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hl : 0 < l) (h : l ≤ d) :
    ∃ n : ℕ, 0 < n ∧ (↑(24*m*n:ℕ):ℝ)*(2*l+2*d^2/n+d^2/l/(n:ℝ)^2) ≤ 240*m*d := by
  let n := ⌈d/l⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have lo : d ≤ n*l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hi : n*l ≤ 2*d := by
    have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ d/l by positivity)).le hl.le
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hh
    linarith
  have h1 : 2*d^2/n ≤ 2*l := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : d^2/l/(n:ℝ)^2 ≤ l :=
    (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hl).mpr (by nlinarith [pow_le_pow_left₀ hd.le lo 2]))
  refine ⟨n,hn,?_⟩
  push_cast
  exact (mul_le_mul_of_nonneg_left (show 2*l+2*d^2/n+d^2/l/(n:ℝ)^2 ≤ 5*l by linarith)
    (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (m:ℝ) by positivity)])

variable [Nonempty I] {S A B X Y : Setoid Ω} {f : Ω → I} {m : ℕ}
set_option maxHeartbeats 650000 in
theorem dyadic (ha : A ≤ S) (hb : B ≤ S) (hf : Setoid.ker f = X ⊓ Y)
    (sp : sparse S A B f m) (hm : 1 ≤ m)
    {d l : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hl : 0 < l)
    (G : Ω → Prop) (hG : ∀ z, G z → p.post Y A z ≤ d^2 ∧ p.post X B z ≤ d^2 ∧
       l ≤ p.post (X ⊓ Y) S z ∧ p.post (X ⊓ Y) S z ≤ 2*l ∧ p.rel S A B z ≤ d^2/l) :
    avg p.toLaw (fun z => ind (G z)) ≤ 240*m*d := by
  rw [←p.tower S]
  apply av_le
  intro c
  let μ := p.given S c
  let K (i : I) (z : Ω) := S.r c z ∧ G z ∧ f z = i
  let F := fun i => p.cross S A B (K i)
  have sub (i z) (h : K i z) : S.r c z := h.1
  have cell (i z w) (hz : K i z) (hw : K i w) : (X ⊓ Y).r z w := by
    rw [←hf]
    exact hz.2.2.trans hw.2.2.symm
  have row' (i x) : avg μ (F i x) ≤ d^2 := by
    rw [show avg μ (F i x) = _ from p.row A hb (sub i) x]
    exact p.cutoff Y A _ (sq_nonneg _) (fun z hz => (hG z hz.2.1).1)
      (fun z w hz hw => (cell i z w hz hw).2) x
  have col' (i y) : avg μ (fun x => F i x y) ≤ d^2 := by
    unfold F μ
    simp_rw [p.flip S A B (K i) _ y,p.row B ha (sub i)]
    exact p.cutoff X B _ (sq_nonneg _) (fun z hz => (hG z hz.2.1).2.1)
      (fun z w hz hw => (cell i z w hz hw).1) y
  have eq (i) : mass μ μ (F i) = avg μ (fun z => ind (K i z)) := p.twice ha hb (sub i)
  have sum : avg μ (fun z => ind (G z)) = ∑ i, mass μ μ (F i) := by
    simp_rw [eq]
    rw [←sum_avg μ (fun i z => ind (K i z))]
    exact av_congr μ (fun z hz => by
      by_cases hg : G z <;> simp [K,ind,hg,p.related S (show 0 < (p.given S c).w z from hz)])
  change avg μ _ ≤ _
  rw [sum]
  by_cases h : l ≤ d
  · obtain ⟨n,hn,hh⟩ := numeric (m:=m) hd hd' hl h
    refine le_trans (bin_bound μ μ hn F _ ?_ (fun i => p.cn _ _ _ _)
      (fun i => p.cross_hi B ha (by positivity : 0 ≤ d^2/l)
        (fun z hz => (hG z (show K i z from hz).2.1).2.2.2.2)) row' col'
      (b:=2*l) ?_) hh
    · intro x y
      refine (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)).trans (sp n c x y)
      by_contra! he
      have h0 (j k) : F i (x j) (y k) = 0 := by
        by_contra hne
        obtain ⟨z,hz,hx,hy⟩ := p.support S A B (K:=K i) hne
        exact he j k z hz.1 hx hy hz.2.2
      exact (mem_filter.mp hi).2 (by simp [lists,mean,h0])
    · intro i
      rw [eq]
      exact p.cutoff (X ⊓ Y) S _ (by positivity) (fun z hz => (hG z hz.2.1).2.2.2.1) (cell i) c
  · have small (i : I) : mass μ μ (F i) ≤ d * avg μ (fun z => ind (f z = i)) := by
      by_cases hh : ∃ z, K i z
      · obtain ⟨z,hz⟩ := hh
        have he : p.given S c = p.given S z := by
          have hd : p.δ S c = p.δ S z := funext fun v => by
            simp only [δ,p.same S hz.1,show S.r c v ↔ S.r z v from ⟨S.trans (S.symm hz.1),S.trans hz.1⟩]
          simp [given,hd]
        have hc : l ≤ avg μ (fun w => ind (f w = i)) := by
          unfold μ
          rw [he]
          apply le_trans (hG z hz.2.1).2.2.1
          rw [←event,←hf]
          exact mono _ fun w => ind_mono fun h => (show f z = f w from h).symm.trans hz.2.2
        exact (av_le μ (row' i)).trans (by rw [sq];exact mul_le_mul_of_nonneg_left ((le_of_not_ge h).trans hc) hd.le)
      · rw [eq]
        have hz (z) : ind (K i z) = 0 := by simp [ind,show ¬K i z from fun e => hh ⟨z,e⟩]
        simp_rw [hz,av_const]
        exact mul_nonneg hd.le (avg_nn _ fun _ => ind_nn _)
    apply (sum_le_sum (fun i _ => small i)).trans
    rw [←mul_sum,←sum_avg μ (fun i z => ind (f z=i))]
    simp [ind,av_const]
    nlinarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
end BitOT.Sampling.Space
end

noncomputable section
open scoped Classical
open Real Finset
namespace BitOT.Sampling.Space
variable {Ω I : Type} [Fintype Ω] [Fintype I] (p : Space Ω)

theorem mass_cells (S : Setoid Ω) (f : Ω → I) :
    avg p.toLaw (fun x => (p.post (Setoid.ker f) S x)⁻¹) ≤ Fintype.card I := by
  rw [←p.tower S]
  refine av_le _ fun c => le_trans (le_of_eq ?_) (cell_mean (p.given S c) f)
  apply av_congr
  intro z hz
  have h := p.related S hz
  have hg : p.given S c = p.given S z := by
    have hd : p.δ S c = p.δ S z := funext fun w => by
      simp only [δ,p.same S h,show S.r c w ↔ S.r z w from ⟨S.trans (S.symm h),S.trans h⟩]
    simp [given,hd]
  rw [hg,←event]
  exact congrArg Inv.inv (av_congr _ (fun y _ => by simp [ind,Setoid.ker_def,eq_comm]))

theorem rel_inv {A B S : Setoid Ω} (ha : A ≤ S) (hb : B ≤ S) :
    avg p.toLaw (fun x => (p.rel S A B x)⁻¹) ≤ 1 := by
  refine le_trans (le_of_eq (av_congr _ ?_)) (p.ratio B ha)
  intro x _
  have he : p.post B S x = p.prob B x / p.prob S x := by rw [post,inf_eq_left.mpr hb]
  rw [rel,he,inv_div,div_div, mul_comm (p.post B A x)]

theorem identity (X A B S : Setoid Ω) :
    avg p.toLaw (fun z => info (p.post X S z) (p.rel S A B z)) = p.HC X S -
      (p.H A+p.H B-p.H S-p.H (A ⊓ B)) := by
  have he (z) : info (p.post X S z) (p.rel S A B z) =
      (0-lg (p.post X S z)) - (lg (p.post B A z)+lg (p.prob S z)-lg (p.prob B z)) := by
    rw [info,rel,zero_sub,←lm (p.post_pos _ _ _) (p.positive _ _),
      ←ld (mul_pos (p.post_pos _ _ _) (p.positive _ _)) (p.positive _ _)]
    rfl
  simp_rw [he,av_sub,plus_avg,av_const,expected]
  unfold HC
  rw [inf_comm B A]
  unfold H
  ring

def level (j : ℕ) := ((2:ℝ)^j)⁻¹
theorem bin_of {x : ℝ} {K : ℕ} (h : level K ≤ x) (h1 : x ≤ 1) :
    ∃ j : Fin (K+1), level j ≤ x ∧ x ≤ 2*level j := by
  have e : ∃ j : ℕ, level j ≤ x := ⟨_,h⟩
  let j := Nat.find e
  refine ⟨⟨j,Nat.lt_succ_of_le (Nat.find_min' e h)⟩,Nat.find_spec e,?_⟩
  change x ≤ 2*level j
  cases hj : j with
  | zero => simp [level];linarith
  | succ i =>
    have hi := not_le.mp (Nat.find_min e (show i < j by omega))
    exact hi.le.trans_eq (by simp [level,pow_succ,mul_comm])

theorem union {A : Type} [Fintype A] (P : A → Prop) :
    ind (∃ i, P i) ≤ ∑ i, ind (P i) := by
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    exact (ind_mono (P:=∃ i, P i) (fun _ => hi)).trans
      (single_le_sum (fun _ _ => ind_nn _) (mem_univ i))
  simp [ind,h]

def allowance (m K N : ℕ) (d β : ℝ) := -lg (d^2) +
  K*(β + (K+1)*(240*m*d)+level K*N) + (log 2)⁻¹ * (level K*N+1)

variable [Nonempty I] {S A B X Y : Setoid Ω} {f : Ω → I} {m : ℕ}
set_option maxHeartbeats 650000 in
theorem count (ha : A ≤ S) (hb : B ≤ S) (hf : Setoid.ker f = X ⊓ Y)
    (sp : sparse S A B f m) (hm : 1 ≤ m) (K : ℕ)
    {d β : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (bad : avg p.toLaw (fun z => ind (d^2 < p.post Y A z ∨ d^2 < p.post X B z)) ≤ β) :
    p.HC (X ⊓ Y) S - (p.H A+p.H B-p.H S-p.H (A ⊓ B)) ≤
      allowance m K (Fintype.card I) d β := by
  let b := p.post (X ⊓ Y) S
  let r := p.rel S A B
  have hp : ∀ z, 0 < b z := p.post_pos _ _
  have hr : ∀ z, 0 < r z := p.rel_pos _ _ _
  have hs : ∀ z, b z ≤ 1 := by
    intro z
    unfold b
    rw [←event]
    exact av_le _ fun _ => ind_le _
  have hc := p.mass_cells S f
  rw [hf] at hc
  have hl : 0 ≤ -lg (d^2) := neg_nonneg.mpr (by
    simpa [lg] using lm_le (show 0 < d^2 by positivity) (pow_le_one₀ (n:=2) hd.le hd'))
  rw [←p.identity,allowance]
  have e : level K = (2:ℝ)^(-(K:ℝ)) := by rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,level]
  rw [e]
  apply information_tail _ _ _ hp hr _ _ _ _ hl (by positivity) hc (p.rel_inv ha hb)
  rw [←e]
  let G (j : Fin (K+1)) (z : Ω) := p.post Y A z ≤ d^2 ∧ p.post X B z ≤ d^2 ∧
    level j ≤ b z ∧ b z ≤ 2*level j ∧ r z ≤ d^2/level j
  have hdg (j : Fin (K+1)) : avg p.toLaw (fun z => ind (G j z)) ≤ 240*m*d :=
    p.dyadic ha hb hf sp hm hd hd' (by unfold level;positivity : 0 < level j) (G j) (fun _ h => h)
  have hj := sum_le_sum (s:=univ) fun i _ => hdg i
  rw [←sum_avg p.toLaw (fun i z => ind (G i z)),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hj
  refine le_trans ?_ (add_le_add (add_le_add bad hj)
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ level K by unfold level;positivity)))
  rw [←const_avg,←plus_avg,←plus_avg]
  apply mono
  intro z
  change ind (-lg (d^2) < info (b z) (r z)) ≤ _ + _ + level K * (b z)⁻¹
  have nn := ind_nn (d^2 < p.post Y A z ∨ d^2 < p.post X B z)
  have nj := sum_nonneg (s:=univ) (f:=fun i => ind (G i z)) (fun _ _ => ind_nn _)
  have ht : 0 ≤ level K*(b z)⁻¹ := mul_nonneg (by unfold level;positivity) (inv_nonneg.mpr (hp z).le)
  by_cases H : -lg (d^2) < info (b z) (r z)
  · rw [ind,ite_eq_left H]
    by_cases hu : d^2 < p.post Y A z ∨ d^2 < p.post X B z
    · rw [ind,ite_eq_left hu];linarith
    push Not at hu
    by_cases h : level K ≤ b z
    · obtain ⟨j,hj,hj'⟩ := bin_of h (hs z)
      have hr' : r z ≤ d^2/level j := by
        apply (le_div_iff₀ (by unfold level;positivity)).mpr
        by_contra! he
        have hx := lm_le (show 0 < d^2 by positivity) (he.le.trans (mul_le_mul_of_nonneg_left hj (hr z).le))
        rw [lm (hr z) (hp z)] at hx
        change -lg (d^2) < -lg (b z) - lg (r z) at H
        linarith
      have hg : G j z := ⟨hu.1,hu.2,hj,hj',hr'⟩
      have hi := union (fun i => G i z)
      rw [ind,ite_eq_left (show ∃ i, G i z from ⟨j,hg⟩)] at hi
      linarith
    · have hv := (one_le_div (hp z)).mpr (le_of_not_ge h)
      rw [div_eq_mul_inv] at hv;linarith
  · rw [ind,ite_eq_right H];linarith
end BitOT.Sampling.Space
end

noncomputable section
open scoped Classical
open Real Finset
namespace BitOT.Sampling.Space
variable {Ω : Type} [Fintype Ω] {p : Space Ω} {q : ℕ}
def center (v : Fin 8 → ℝ) (n : ℝ) (k : Fin 8) := lg (v k / n) + Noise.entropy v n
def var (v : Fin 8 → ℝ) (n : ℝ) := ∑ k, v k / n * (center v n k)^2

/-- Independent translated noise coordinates, expressed on the realized finite space.
Only the one- and two-coordinate marginals are needed for concentration. -/
structure Channel (p : Space Ω) (q : ℕ) (W A : Setoid Ω) (v : Fin 8 → ℝ) (n : ℝ) where
  coord : Fin q → Ω → Fin 8
  law : ∀ z, p.post W A z = ∏ i, v (coord i z)/n
  single : ∀ i (f : Fin 8 → ℝ),
    avg p.toLaw (fun z => f (coord i z)) = ∑ k, v k / n * f k
  pair : ∀ i j, i ≠ j → ∀ f g : Fin 8 → ℝ,
    avg p.toLaw (fun z => f (coord i z) * g (coord j z)) =
      avg p.toLaw (fun z => f (coord i z)) * avg p.toLaw (fun z => g (coord j z))
namespace Channel
variable {W A : Setoid Ω} {v : Fin 8 → ℝ} {n : ℝ} (a : Channel p q W A v n)
theorem mean (i : Fin q) : avg p.toLaw (fun z => lg (v (a.coord i z)/n)) = -Noise.entropy v n := by
  rw [a.single i (fun k => lg (v k/n))]
  unfold Noise.entropy
  rw [sum_div,←sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [show v k / n = (n / v k)⁻¹ by rw [inv_div]]
  unfold lg logb
  rw [log_inv,inv_div]
  ring
theorem logprod (z) : lg (p.post W A z) = ∑ i, lg (v (a.coord i z)/n) := by
  have h := (p.post_pos W A z).ne'
  rw [a.law] at h ⊢
  unfold lg logb
  rw [Real.log_prod (prod_ne_zero_iff.mp h),sum_div]
include a in
theorem cost : p.HC W A = q*Noise.entropy v n := by
  have hh := p.expected W A
  simp_rw [a.logprod] at hh
  rw [sum_avg p.toLaw (fun i z => lg (v (a.coord i z)/n))] at hh
  simp_rw [a.mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

include a in
theorem variance : avg p.toLaw (fun z => (lg (p.post W A z)+q*Noise.entropy v n)^2) =
    q * var v n := by
  let f := center v n
  have h (z) : lg (p.post W A z) + q*Noise.entropy v n = ∑ i, f (a.coord i z) := by
    simp [f,center,a.logprod,sum_add_distrib]
  have h0 (i) : avg p.toLaw (fun z => f (a.coord i z)) = 0 := by
    simp only [f,center,plus_avg,a.mean,av_const,neg_add_cancel]
  have hr (i j) : avg p.toLaw (fun z => f (a.coord i z)*f (a.coord j z)) =
      if i=j then var v n else 0 := by
    by_cases he : i=j
    · subst j
      rw [ite_eq_left rfl,a.single i (fun k => f k * f k)]
      simp only [var,f,sq]
    · rw [a.pair i j he f f,h0,zero_mul,ite_eq_right he]
  simp_rw [h,sq,sum_mul,mul_sum]
  rw [sum_avg p.toLaw (fun i z => ∑ j, f (a.coord i z)*f (a.coord j z))]
  simp_rw [fun i => sum_avg p.toLaw (fun j z => f (a.coord i z)*f (a.coord j z)),hr]
  simp
end Channel

theorem markov {f : Ω → ℝ} (h : ∀ z, 0 ≤ f z) {a : ℝ} (ha : 0 < a)
    {P : Ω → Prop} (he : ∀ z, P z → a ≤ f z) {m : ℝ} (hm : avg p.toLaw f ≤ m) :
    avg p.toLaw (fun z => ind (P z)) ≤ m/a := by
  rw [le_div_iff₀ ha,mul_comm,←const_avg]
  apply le_trans _ hm
  refine mono _ fun z => ?_
  by_cases hz : P z
  · simpa [ind,hz] using he z hz
  · simpa [ind,hz] using h z
def spread := 2*(var Noise.noise 206 + var Noise.plus 412)
theorem noise_tail {W A B : Setoid Ω} (ab : Channel p q W A Noise.noise 206)
    (b : Channel p q W B Noise.plus 412) {a : ℝ} (ha : 0 < a) :
    avg p.toLaw (fun z => ind (q*(Noise.g-Noise.h)+a < lg (p.post W A z)-lg (p.post W B z))) ≤
      q*spread / a^2 := by
  let u (z) := lg (p.post W A z) + q*Noise.h
  let v (z) := lg (p.post W B z) + q*Noise.g
  refine markov (f:=fun z => 2*(u z^2+v z^2)) (fun z => by positivity)
    (by positivity : 0 < a^2) (fun z h => ?_) ?_
  · have he : a ≤ u z-v z := by unfold u v;linarith
    nlinarith [pow_le_pow_left₀ ha.le he 2,sq_nonneg (u z+v z)]
  · unfold u v Noise.h Noise.g spread
    rw [const_avg,plus_avg,ab.variance,b.variance]
    exact le_of_eq (by ring)
end BitOT.Sampling.Space
end

noncomputable section
open scoped Classical
open Real Finset
namespace BitOT.Sampling.Space
variable {Ω : Type} [Fintype Ω] {p : Space Ω} {q m : ℕ}
theorem post_flip (p : Space Ω) (X A W : Setoid Ω) (z) :
    lg (p.post X (A ⊓ W) z) = lg (p.post X A z) + lg (p.post W (X ⊓ A) z) - lg (p.post W A z) := by
  simp only [post,ld (p.positive _ _) (p.positive _ _)]
  rw [←inf_assoc,inf_comm W (X ⊓ A),inf_comm W A]
  ring
theorem lp (j : ℕ) : lg ((2:ℝ)^j) = j := by
  rw [lg,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
def bound (m : ℕ) := (4:ℝ)/2^m
theorem lb : lg (bound m) = 2-m := by
  rw [bound,ld (by norm_num) (by positivity),lp]
  have hh := lp 2
  norm_num at hh
  rw [hh]
def small (m : ℕ) := ((m:ℝ)⁻¹)^4
def error (q m : ℕ) := ( 1/(m:ℝ) + 1/(m:ℝ) + q*spread / ((m:ℝ)/16)^2) + 1/(m:ℝ)

theorem diffuse {X A W B C : Setoid Ω} (hm : 1 ≤ m) (hq : q ≤ 4*m)
    (ht : lg m ≤ (m:ℝ)/200) (hb : 200 ≤ m)
    (ha : C ≤ X ⊓ A) (he : A ≤ B) (hx : avg p.toLaw (p.post X A) ≤ bound m)
    (ab : Channel p q W C Noise.noise 206) (b : Channel p q W B Noise.plus 412) :
    avg p.toLaw (fun z => ind ((small m)^2 < p.post X (A ⊓ W) z)) ≤ error q m := by
  have h0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  let r (z) := p.post W (X ⊓ A) z / p.post W C z
  let s (z) := p.post W B z / p.post W A z
  have rn (z) : 0 < r z := div_pos (p.post_pos _ _ _) (p.post_pos _ _ _)
  have sn (z) : 0 < s z := div_pos (p.post_pos _ _ _) (p.post_pos _ _ _)
  have h1 := markov (p:=p) (fun z => (rn z).le) h0
    (P:=fun z => m < r z) (fun _ h => h.le) (p.ratio W ha)
  have h2 := markov (p:=p) (fun z => (sn z).le) h0
    (P:=fun z => m < s z) (fun _ h => h.le) (p.ratio W he)
  have h3 := noise_tail ab b (by positivity : 0 < (m:ℝ)/16)
  have ht' : 0 < bound m := by unfold bound; positivity
  have h4' := markov (p:=p) (fun z => (p.post_pos X A z).le) (mul_pos h0 ht')
    (P:=fun z => m*bound m < p.post X A z) (fun _ h => h.le) hx
  conv_rhs at h4' => rw [mul_comm (m:ℝ),←div_div,div_self ht'.ne']
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add h1 h2) h3) h4')
  rw [←plus_avg,←plus_avg,←plus_avg]
  apply mono
  intro z
  have u := ind_nn ((m:ℝ)<r z)
  have v := ind_nn ((m:ℝ)<s z)
  let L := q*(Noise.g-Noise.h)+(m:ℝ)/16 < lg (p.post W C z)-lg (p.post W B z)
  have w := ind_nn L
  have a := ind_nn (m*bound m < p.post X A z)
  by_cases l : (small m)^2 < p.post X (A ⊓ W) z
  · rw [ind,ite_eq_left l]
    by_cases i : m < r z
    · rw [ind,ite_eq_left i];linarith
    by_cases j : m < s z
    · change _ ≤ _ + ind _ + ind L + ind _
      rw [show ind ((m:ℝ)<s z) = 1 by simp [ind,j]];linarith
    by_cases k : L
    · change _ ≤ _ + ind L + ind _
      rw [show ind L = 1 by simp [ind,k]];linarith
    have h := lm_le (by unfold small;positivity : 0 < (small m)^2) l.le
    rw [post_flip,small,lg,logb_pow,logb_pow,logb_inv] at h
    have h4 := lm_le (rn z) (le_of_not_gt i)
    have h5 := lm_le (sn z) (le_of_not_gt j)
    unfold r at h4
    unfold s at h5
    rw [ld (p.post_pos _ _ _) (p.post_pos _ _ _)] at h4 h5
    by_cases h6' : m*bound m < p.post X A z
    · rw [show ind (m*bound m < p.post X A z) = 1 by simp [ind,h6']]
      exact le_add_of_nonneg_left (add_nonneg (add_nonneg u v) w)
    have h6 := lm_le (p.post_pos X A z) (le_of_not_gt h6')
    rw [lm h0 ht',lb] at h6
    have hq' : (q:ℝ) ≤ 4*m := by exact_mod_cast hq
    have hq'' : q*(Noise.g-Noise.h) ≤ 4*(m:ℝ)*0.211 :=
      mul_le_mul hq' (by linarith [Noise.constants.2.1]) (by linarith [Noise.constants.1]) (by positivity)
    unfold L at k
    unfold lg at *
    norm_num at h
    exfalso
    linarith only [h,h4,h5,h6,hq'',le_of_not_gt k,ht,show (200:ℝ) ≤ m by exact_mod_cast hb]
  · rw [ind,ite_eq_right l]
    exact add_nonneg (add_nonneg (add_nonneg u v) w) a

theorem prior (A X : Setoid Ω) (h : avg p.toLaw (p.post X A) ≤ bound m) : (m:ℝ)-2 ≤ p.HC X A := by
  have hb : 0 < bound m := by unfold bound;positivity
  have hh (z) : lg (p.post X A z) - lg (bound m) ≤ (p.post X A z/bound m-1)/log 2 := by
    rw [←ld (p.post_pos _ _ _) hb]
    exact div_le_div_of_nonneg_right (log_le_sub_one_of_pos (div_pos (p.post_pos _ _ _) hb))
      (log_nonneg (by norm_num))
  have hh' := mono p.toLaw hh
  rw [av_sub,expected,av_const,lb,div_avg,av_sub,div_avg,av_const] at hh'
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hb).mpr h))
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

theorem disclosure {X A W B C : Setoid Ω} (ha : C ≤ X ⊓ A) (he : A ≤ B)
    (hx : avg p.toLaw (p.post X A) ≤ bound m)
    (ab : Channel p q W C Noise.noise 206) (b : Channel p q W B Noise.plus 412) :
    (m:ℝ)-2-q*(Noise.g-Noise.h) ≤ p.HC X (A ⊓ W) := by
  have h1 := p.conditioning W ha
  have h2 := p.conditioning W he
  have h3 := ab.cost
  have h4 := b.cost
  have h5 := prior A X hx
  unfold HC at *
  rw [inf_comm W (X ⊓ A)] at h1
  rw [inf_comm W A] at h2
  rw [←inf_assoc X A]
  unfold Noise.g Noise.h
  linarith
end BitOT.Sampling.Space
end

noncomputable section
open scoped Classical
open Finset
namespace BitOT.Random
abbrev Input (m : ℕ) := Fin (2^m)
abbrev Cell (m : ℕ) := Input m × Input m
abbrev Tape (q : ℕ) := Fin q → Fin 4
abbrev Left (m q : ℕ) := Input m × Tape q
abbrev Right (m q : ℕ) := Input m × Tape q × Bool
abbrev Lists (m q n : ℕ) := (Fin n → Left m q) × (Fin n → Right m q)
abbrev Graph := (q : ℕ) → Tape q → Tape q → Prop
variable (G : Graph) {m q n : ℕ}

def cells (a : Lists m q n) := univ.filter fun c : Cell m =>
  ∃ i j, G q (a.1 i).2 (a.2 j).2.1 ∧ ((a.1 i).1,(a.2 j).1) = c
def correct (a : Lists m q n) (F : Cell m → Bool) :=
  ∀ i j, G q (a.1 i).2 (a.2 j).2.1 → F ((a.1 i).1,(a.2 j).1) = (a.2 j).2.2

theorem size (m q n : ℕ) : Fintype.card (Lists m q n) ≤ 2^((4*q+2*m+1)*n) := by
  simp only [Lists,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Left,Right,Tape,Input,show 4 = 2^2 by decide]
  simp only [←pow_mul,←pow_add]
  exact le_of_eq (by ring)

def exceptional (m q n : ℕ) := univ.filter fun F : Cell m → Bool =>
  ∃ a : Lists m q n, 24*m*n ≤ (cells G a).card ∧ correct G a F

theorem single (hm : 1 ≤ m) (hq : q ≤ 4*m) (hn : 1 ≤ n) :
    (exceptional G m q n).card * 2^(5*m) ≤ 2^Fintype.card (Cell m) := by
  have h := list_fraction (cells G) (correct G) (m:=m) (q:=q) (n:=n) (by
    intro a f g hf hg c hc
    obtain ⟨i,j,he,rfl⟩ := (mem_filter.mp hc).2
    exact (hf i j he).trans (hg i j he).symm) hq (size m q n)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^n by positivity)
  rw [mul_assoc,←pow_add,mul_comm _ (2^n)]
  apply le_trans _ h
  refine le_trans (Nat.mul_le_mul_left (exceptional G m q n).card (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith : 5*m+n ≤ 6*m*n))) ?_
  apply Nat.mul_le_mul_right
  unfold exceptional
  apply card_le_card
  intro f hf
  simpa only [mem_filter,mem_univ] using hf

def bad (m : ℕ) := (range (4*m+1)).biUnion fun q =>
  (range (Fintype.card (Cell m))).biUnion fun j => exceptional G m q (j+1)
theorem cells_card (m : ℕ) : Fintype.card (Cell m) = 2^(2*m) := by
  simp [Cell,Input,two_mul,pow_add]
theorem random_tables (hm : 1 ≤ m) :
    (bad G m).card * 2^(3*m) ≤ (4*m+1)*2^Fintype.card (Cell m) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(2*m) by positivity)
  rw [mul_assoc,←pow_add,show 3*m+2*m = 5*m by omega]
  unfold bad
  refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
  rw [sum_mul]
  have h (q) (hq : q ∈ range (4*m+1)) :
      ((range (Fintype.card (Cell m))).biUnion (fun j => exceptional G m q (j+1))).card *
        2^(5*m) ≤ (2^Fintype.card (Cell m))*2^(2*m) := by
    refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    apply le_trans (sum_le_sum (fun j _ => single G hm (Nat.le_of_lt_succ (mem_range.mp hq))
      (show 1 ≤ j+1 by omega)))
    rw [sum_const,card_range,smul_eq_mul,mul_comm,cells_card]
  apply le_trans (sum_le_sum h)
  simp [mul_assoc]

theorem all_lists {F : Cell m → Bool} (hf : F ∉ bad G m) (hm : 1 ≤ m)
    (hq : q ≤ 4*m) (a : Lists m q n) (ha : correct G a F) :
    (cells G a).card ≤ 24*m*n := by
  by_cases hn : n = 0
  · subst n; simp [cells]
  by_contra! hh
  have hr : n ≤ Fintype.card (Cell m) :=
    (Nat.le_mul_of_pos_left _ (show 0 < 24*m by omega)).trans (hh.le.trans (card_le_univ _))
  apply hf
  exact mem_biUnion.mpr ⟨q,mem_range.mpr (by omega),mem_biUnion.mpr ⟨n-1,mem_range.mpr (by omega),
    by rw [Nat.sub_add_cancel (show 1 ≤ n by omega)];exact mem_filter.mpr ⟨mem_univ _,a,hh.le,ha⟩⟩⟩

open Sampling
variable {Ω : Type} [Fintype Ω]
theorem sparse_lists {F : Cell m → Bool} (hf : F ∉ bad G m) (hm : 1 ≤ m) (hq : q ≤ 4*m)
    (d : Ω → Left m q) (e : Ω → Right m q) (T W : Setoid Ω)
    (ok : ∀ x, G q (d x).2 (e x).2.1)
    (replay : ∀ x y, T.r x y → G q (d x).2 (e y).2.1 → F ((d x).1,(e y).1) = (e y).2.2) :
    Space.sparse (T ⊓ W) (Setoid.ker d ⊓ T ⊓ W) (Setoid.ker e ⊓ T ⊓ W)
      (fun z => ((d z).1,(e z).1)) m := by
  intro n c x y
  let f (z) := if T.r c z then z else c
  have ht (z) : T.r c (f z) := by unfold f; split; assumption; exact T.refl _
  let a : Lists m q n := (d ∘ f ∘ x,e ∘ f ∘ y)
  have ha : correct G a F := fun i j => replay _ _ (T.trans (T.symm (ht (x i))) (ht (y j)))
  refine (card_le_card ?_).trans (all_lists G hf hm hq a ha)
  intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi
  obtain ⟨j,k,z,hz,hx,hy,rfl⟩ := hi
  have hd : d (x j) = d z := hx.1.1
  have he : e (y k) = e z := hy.1.1
  have hx' : T.r c (x j) := T.trans hz.1 (T.symm hx.1.2)
  have hy' : T.r c (y k) := T.trans hz.1 (T.symm hy.1.2)
  exact mem_filter.mpr ⟨mem_univ _,j,k,by simp [a,f,hx',hy',hd,he,ok]⟩
end BitOT.Random
end

noncomputable section
open scoped Classical
open Filter Real
namespace BitOT.Random
open Sampling.Space
variable {m q : ℕ}

def C := 4+8*3+6*1024*|spread|+2880+3+2*(log 2)⁻¹

theorem log_limit : ∀ᶠ m : ℕ in atTop, lg m ≤ (m:ℝ)/200 := by
  let η := log 2/400
  have hp : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 < η := by unfold η;positivity
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((-log η)/η))] with m h hm
  have hw := log_le_sub_one_of_pos (show 0 < η*m by positivity)
  rw [log_mul ht.ne' (by positivity)] at hw
  rw [lg,logb,div_le_iff₀ hp]
  have hh := (div_lt_iff₀ ht).mp hm
  unfold η at *
  linarith

theorem overhead (hm : 1 ≤ m) (hq : q ≤ 4*m) :
    4 + allowance m (3*m) (2^(2*m)) (small m) (error q m+error q m) ≤ 16*lg m+C := by
  have h0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (q:ℝ) ≤ 4*m := by exact_mod_cast hq
  have he : (m:ℝ)*error q m ≤ 3+1024*|spread| := by
    have hh := (mul_le_mul_of_nonneg_left (le_abs_self spread) (by positivity : (0:ℝ) ≤ q)).trans
      (mul_le_mul_of_nonneg_right hq' (abs_nonneg _))
    unfold error
    field_simp
    linarith
  have hs : (3*(m:ℝ)) * ((3*m+1)*(240*m*small m)) ≤ 2880 := by
    unfold small
    field_simp
    nlinarith
  have hv : level (3*m)*↑(2^(2*m):ℕ) ≤ (m:ℝ)⁻¹ := by
    unfold level
    push_cast
    rw [show 3*m=m+2*m by omega,pow_add,mul_inv, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le h0 (by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le)
  have hx : m*(level (3*m)*↑(2^(2*m):ℕ)) ≤ (1:ℝ) :=
    (mul_le_mul_of_nonneg_left hv h0.le).trans_eq (mul_inv_cancel₀ h0.ne')
  have hy := mul_le_mul_of_nonneg_left
    (hv.trans (inv_le_one_of_one_le₀ h1)) (inv_nonneg.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have hl : -lg (small m ^ 2) = 8 * lg m := by
    rw [small,lg,lg,logb_pow,logb_pow,logb_inv];push_cast;ring
  have ht : 0 ≤ lg m := logb_nonneg (by norm_num) h1
  unfold allowance C
  rw [hl,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [he,hs,hx,hy,ht]
end BitOT.Random
end

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random
open Sampling Sampling.Space
variable {Ω : Type} [Fintype Ω] {m q : ℕ}
def O (d : Ω → Left m q) (e : Ω → Right m q) (z : Ω) : Cell m := ((d z).1,(e z).1)

structure Records (G : Graph) (F : Cell m → Bool) (q : ℕ) (Ω : Type) [Fintype Ω] where
  p : Space Ω
  d : Ω → Left m q
  e : Ω → Right m q
  L : Setoid Ω
  R : Setoid Ω
  W : Setoid Ω
  T : Setoid Ω
  chat : Chat L R T
  left : L ≤ Setoid.ker d
  right : R ⊓ T ≤ Setoid.ker e
  inputs : ∀ z, p.prob (Setoid.ker (O d e)) z = ((2:ℝ)^m * 2^m)⁻¹
  support : ∀ z, G q (d z).2 (e z).2.1
  replay : ∀ x y, T.r x y → G q (d x).2 (e y).2.1 → F ((d x).1,(e y).1) = (e y).2.2
  alice : p.post (Setoid.ker (fun z => (e z).1)) (Setoid.ker d ⊓ T) =
    p.post (Setoid.ker (fun z => (e z).1)) (Setoid.ker (fun z => (d z).1))
  bob : p.post (Setoid.ker (fun z => (d z).1)) (Setoid.ker e ⊓ T) =
    p.post (Setoid.ker (fun z => (d z).1)) (Setoid.ker (fun z => ((e z).1,F (O d e z))))
  base : ∀ z, p.prob (L ⊓ R) z = (2:ℝ)^q * (p.prob L z*p.prob R z)
  uniform : ∀ z, p.prob W z = ((2:ℝ)^(3*q))⁻¹
  a : p.Channel q W (Setoid.ker d) Noise.plus 412
  b : p.Channel q W (Setoid.ker (fun z => (e z).2.1)) Noise.plus 412
  ab : p.Channel q W (L ⊓ R) Noise.noise 206
  localB : R ≤ Setoid.ker (fun z => (e z).2.1)
  freshA : p.post W L = p.post W (Setoid.ker d)
  freshB : p.post W R = p.post W (Setoid.ker (fun z => (e z).2.1))

theorem cells_avg {p : Space Ω} {I : Type} [Fintype I] (f : Ω → I) (X : Setoid Ω)
    (h : ∀ z, p.prob (X ⊓ Setoid.ker f) z = ((2:ℝ)^m * 2^m)⁻¹)
    (hn : Fintype.card I ≤ 4*2^m) :
    avg p.toLaw (p.post X (Setoid.ker f)) ≤ bound m := by
  have ht := p.mass_cells ⊤ f
  have hh (x) : p.prob ⊤ x = 1 := by
    have e : ∀ y, (⊤ : Setoid Ω).r x y := fun _ => trivial
    simp [prob,ind,e,av_const]
  simp only [post,inf_top_eq,hh,div_one] at ht
  have he (z) : p.post X (Setoid.ker f) z =
      ((2:ℝ)^m * 2^m)⁻¹ * (p.prob (Setoid.ker f) z)⁻¹ := by rw [post,h,div_eq_mul_inv]
  rw [funext he,const_avg]
  apply (mul_le_mul_of_nonneg_left (ht.trans (Nat.cast_le.mpr hn)) (by positivity)).trans
  push_cast
  exact le_of_eq (by unfold bound;field_simp)

namespace Records
variable {G : Graph} {F : Cell m → Bool} (r : Records G F q Ω)
abbrev X := Setoid.ker fun z => (r.d z).1
abbrev Y := Setoid.ker fun z => (r.e z).1
abbrev D := Setoid.ker r.d
abbrev E := Setoid.ker r.e
abbrev V := Setoid.ker (fun z => (r.e z).2.1)
theorem cells : Setoid.ker (O r.d r.e) = r.X ⊓ r.Y := by
  ext x y
  exact Prod.ext_iff
theorem alice_avg : avg r.p.toLaw (r.p.post r.Y (r.D ⊓ r.T)) ≤ bound m := by
  rw [Y,D,r.alice]
  apply cells_avg
  · rw [inf_comm,←r.cells]
    exact r.inputs
  · simp [Input]
theorem bob_avg : avg r.p.toLaw (r.p.post r.X (r.E ⊓ r.T)) ≤ bound m := by
  rw [X,E,r.bob]
  apply cells_avg
  · have he : r.X ⊓ Setoid.ker (fun z => ((r.e z).1,F (O r.d r.e z))) = Setoid.ker (O r.d r.e) := by
      ext x y
      change ((r.d x).1 = (r.d y).1 ∧ ((r.e x).1,F (O r.d r.e x)) =
        ((r.e y).1,F (O r.d r.e y))) ↔ O r.d r.e x = O r.d r.e y
      constructor
      · exact fun h => Prod.ext h.1 (Prod.mk.inj h.2).1
      · exact fun h => ⟨(Prod.ext_iff.mp h).1,Prod.ext (Prod.ext_iff.mp h).2 (congrArg F h)⟩
    rw [show Setoid.ker (fun z => (r.d z).1) = r.X from rfl,he]
    exact r.inputs
  · simp [Input];omega

theorem initial : r.p.MI r.L r.R ⊤ ≤ q := by
  have he (z) : lg (r.p.prob (r.L ⊓ r.R) z) = (q:ℝ) + (lg (r.p.prob r.L z)+lg (r.p.prob r.R z)) := by
    rw [r.base,lm (by positivity) (mul_pos (r.p.positive _ _) (r.p.positive _ _)),
      lm (r.p.positive _ _) (r.p.positive _ _),Space.lp]
  have hh (x) : r.p.prob ⊤ x = 1 := by
    have e : ∀ y, (⊤ : Setoid Ω).r x y := fun _ => trivial
    simp [prob,ind,e,av_const]
  simp only [MI,inf_top_eq,H,he,plus_avg,av_const,hh]
  simp [lg]
theorem residual_bound :
    r.p.MI r.D r.E (r.T ⊓ r.W) ≤ q*(2*Noise.g-Noise.h-2) := by
  refine r.p.residual _ _ _ r.chat (inf_le_left.trans r.left) r.right _ r.initial ?_ ?_ ?_ r.ab.cost
  · have hh (z) : lg (r.p.prob r.W z) = -(3*q:ℝ) := by
      rw [r.uniform,lg,logb_inv,←lg,Space.lp]
      push_cast; rfl
    simp [H,hh,av_const]
  · have h := congrArg (fun f => avg r.p.toLaw (fun z => lg (f z))) r.freshA
    rw [expected,expected,r.a.cost] at h
    exact neg_injective h
  · have h := congrArg (fun f => avg r.p.toLaw (fun z => lg (f z))) r.freshB
    rw [expected,expected,r.b.cost] at h
    exact neg_injective h

end Records
end BitOT.Random
end

noncomputable section
open scoped Classical
open Finset Real Filter
namespace BitOT.Random
open Sampling Sampling.Space
variable {Ω : Type} [Fintype Ω] {m q : ℕ} {G : Graph} {F : Cell m → Bool}
namespace Records
variable (r : Records G F q Ω)
theorem dx : r.D ≤ r.X := fun _ _ h => congrArg Prod.fst (show r.d _ = r.d _ from h)
theorem ey : r.E ≤ r.Y := fun _ _ h => congrArg Prod.fst (show r.e _ = r.e _ from h)
theorem ev : r.E ≤ r.V := fun _ _ h => congrArg (fun x : Right m q => x.2.1) (show r.e _ = r.e _ from h)
theorem xfix : r.L ⊓ r.R ≤ r.X ⊓ (r.E ⊓ r.T) :=
  le_inf (inf_le_left.trans (r.left.trans r.dx)) (le_inf ((le_inf inf_le_right r.chat.fixed).trans r.right)
    r.chat.fixed)
theorem yfix : r.L ⊓ r.R ≤ r.Y ⊓ (r.D ⊓ r.T) :=
  le_inf ((le_inf inf_le_right r.chat.fixed).trans (r.right.trans r.ey))
    (le_inf (inf_le_left.trans r.left) r.chat.fixed)

theorem leak : 2*m-4-2*q*(Noise.g-Noise.h) ≤ r.p.HC (r.X ⊓ r.Y) (r.T ⊓ r.W) := by
  have hy := disclosure r.yfix inf_le_left r.alice_avg r.ab r.a
  have hx := disclosure r.xfix (inf_le_left.trans r.ev) r.bob_avg r.ab r.b
  have he := r.p.conditioning r.X
    (show r.E ⊓ r.T ⊓ r.W ≤ r.T ⊓ r.W from inf_le_inf_right _ inf_le_right)
  have hd := r.p.conditioning r.Y (show r.D ⊓ r.T ⊓ r.W ≤ r.X ⊓ (r.T ⊓ r.W) by
    rw [inf_assoc];exact inf_le_inf_right _ r.dx)
  have eq : r.p.HC (r.X ⊓ r.Y) (r.T ⊓ r.W) =
      r.p.HC r.X (r.T ⊓ r.W) + r.p.HC r.Y (r.X ⊓ (r.T ⊓ r.W)) := by
    unfold HC
    rw [←inf_assoc r.Y r.X,inf_comm r.Y r.X];ring
  rw [eq]
  linarith

set_option maxHeartbeats 700000 in
include r in
theorem calls (hm : 200 ≤ m) (ht : lg m ≤ (m:ℝ)/200) (hf : F ∉ bad G m) :
    2*m-16*lg m-C ≤ q*Noise.kappa := by
  by_cases hq : q ≤ 4*m
  · have h1 : 1 ≤ m := by omega
    have h2 : 0 < small m := by have : 0 < m := (by omega); unfold small;positivity
    have h3 : small m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast h1))
    have hx := diffuse h1 hq ht hm r.xfix (inf_le_left.trans r.ev) r.bob_avg r.ab r.b
    have hy := diffuse h1 hq ht hm r.yfix inf_le_left r.alice_avg r.ab r.a
    let A := r.D ⊓ r.T ⊓ r.W
    let B := r.E ⊓ r.T ⊓ r.W
    let S := r.T ⊓ r.W
    have hb : avg r.p.toLaw (fun z => ind (small m ^ 2 < r.p.post r.Y A z ∨
        small m ^ 2 < r.p.post r.X B z)) ≤ error q m + error q m := by
      refine le_trans ?_ (add_le_add hy hx)
      rw [←plus_avg]
      apply mono
      intro z
      change ind (_ ∨ _) ≤ ind (small m ^ 2 < r.p.post r.Y A z) + ind (small m ^ 2 < r.p.post r.X B z)
      unfold ind
      split_ifs <;> norm_num; tauto
    have h := r.p.count (show A ≤ S from inf_le_inf_right _ inf_le_right)
      (show B ≤ S from inf_le_inf_right _ inf_le_right) r.cells
      (sparse_lists G hf h1 hq r.d r.e r.T r.W r.support r.replay) h1 (3*m) h2 h3 hb
    have eq : r.p.MI r.D r.E S = r.p.H A + r.p.H B - r.p.H S - r.p.H (A ⊓ B) := by
      unfold MI A B S
      rw [inf_assoc r.D r.T,inf_assoc r.E r.T,inf_inf_distrib_right]
    rw [←eq,cells_card] at h
    unfold S at h
    have H := r.residual_bound
    have L := r.leak
    unfold Noise.kappa
    linarith only [h,H,L,overhead h1 hq]
  · have h1 : (4:ℝ)*m ≤ q := by exact_mod_cast (not_le.mp hq).le
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hc : 0 ≤ C := by
      have ht : 0 < log 2 := log_pos (by norm_num)
      unfold C;positivity
    have hl : 0 ≤ lg m := logb_nonneg (by norm_num) h2
    linarith [mul_le_mul_of_nonneg_left Noise.constants.2.2.1.le (show (0:ℝ) ≤ q by positivity)]
end Records

theorem typical (G : Graph) :
    ∀ᶠ m : ℕ in atTop, ∃ E : Finset (Cell m → Bool),
      E.card * 2^(3*m) ≤ (4*m+1)*2^Fintype.card (Cell m) ∧
      ∀ F ∉ E, ∀ q, ∀ (Ω : Type) [Fintype Ω], Records G F q Ω →
        2*m-16*lg m-C ≤ q*Noise.kappa := by
  filter_upwards [eventually_ge_atTop 200,log_limit] with m hm ht
  exact ⟨bad G m,random_tables G (by omega),fun _ hf _ _ _ r => r.calls hm ht hf⟩
end BitOT.Random
end
#print axioms BitOT.Sampling.Space.conditioning
#print axioms BitOT.Sampling.Space.transcript
#print axioms BitOT.Sampling.Space.residual
#print axioms BitOT.Sampling.Space.dyadic
#print axioms BitOT.Sampling.Space.count
#print axioms BitOT.Sampling.Space.Channel.variance
#print axioms BitOT.Sampling.Space.diffuse
#print axioms BitOT.Random.random_tables
#print axioms BitOT.Random.sparse_lists
#print axioms BitOT.Random.Records.leak
#print axioms BitOT.Random.Records.calls
#print axioms BitOT.Random.typical

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

def times (p : Space A) (r : Space B) : Space (A × B) where
  w z := p.w z.1*r.w z.2
  nn _ := mul_nonneg (p.nn _) (r.nn _)
  pos _ := mul_pos (p.pos _) (r.pos _)
  tot := by rw [Fintype.sum_prod_type];simp only [←mul_sum,r.tot,mul_one,p.tot]

theorem joint (p : Space A) (r : Space B) (f : A × B → ℝ) :
    avg (times p r).toLaw f = avg p.toLaw (fun a => avg r.toLaw (fun b => f (a,b))) := by
  simp only [avg,times,Fintype.sum_prod_type,mul_sum,mul_assoc]
theorem marginal (p : Space A) (r : Space B) (f : B → ℝ) :
    avg (times p r).toLaw (fun z => f z.2) = avg r.toLaw f := by rw [joint];simp only [av_const]

def tensor (L : Setoid A) (R : Setoid B) : Setoid (A × B) :=
  L.comap Prod.fst ⊓ R.comap Prod.snd
theorem and_ind (a b : Prop) : ind (a ∧ b) = ind a * ind b := by
  by_cases h : a <;> simp [ind,h]
theorem factor (p : Space A) (r : Space B) (L : Setoid A) (R : Setoid B) (z : A × B) :
    (times p r).prob (tensor L R) z = p.prob L z.1 * r.prob R z.2 := by
  rw [prob,joint]
  change avg _ (fun a => avg _ (fun b => ind (L.r z.1 a ∧ R.r z.2 b))) = _
  simp_rw [and_ind,const_avg]
  simp only [prob,avg,mul_assoc,sum_mul]
theorem trivial_mass (p : Space Z) (z : Z) : p.prob ⊤ z = 1 := by
  have he : ∀ y, (⊤ : Setoid Z).r z y := fun _ => trivial
  simp [prob,ind,he,av_const]
theorem tensor_post (p : Space A) (r : Space B) (L : Setoid A) (R S : Setoid B) (z : A × B) :
    (times p r).post (tensor ⊤ S) (tensor L R) z = r.post S R z.2 := by
  have h : tensor (⊤ : Setoid A) S ⊓ tensor L R = tensor L (S ⊓ R) := by
    ext x y
    change ((True ∧ S.r _ _) ∧ L.r _ _ ∧ R.r _ _) ↔ L.r _ _ ∧ S.r _ _ ∧ R.r _ _
    tauto
  rw [post,h,factor,factor,mul_div_mul_left _ _ (p.positive _ _).ne',post]
def iid (p : Space A) (q : ℕ) : Space (Fin q → A) where
  toLaw := draws p.toLaw q
  pos x := by change 0 < ∏ i, p.w (x i);exact prod_pos (fun i _ => p.pos _)
abbrev observe (q : ℕ) (f : A → I) := Setoid.ker (fun x : Fin q → A => f ∘ x)
theorem ind_all (P : Fin q → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i,P i
  · simp [ind,h]
  have e := h
  push Not at e
  obtain ⟨i,hi⟩ := e
  rw [prod_eq_zero (mem_univ i) (by simp [ind,hi])]
  simp [ind,h]
theorem iid_prob (p : Space A) (f : A → I) (z : Fin q → A) :
    (iid p q).prob (observe q f) z = ∏ i, p.prob (Setoid.ker f) (z i) := by
  have he (y) : (observe q f).r z y ↔ ∀ i, f (z i)=f (y i) := funext_iff
  simp only [prob,he,ind_all]
  exact independent p.toLaw (fun i a => ind (f (z i)=f a))
theorem iid_post (p : Space A) (f : A → I) {J : Type} (g : A → J) (z : Fin q → A) :
    (iid p q).post (observe q f) (observe q g) z =
      ∏ i, p.post (Setoid.ker f) (Setoid.ker g) (z i) := by
  have h : observe q f ⊓ observe q g = observe q (fun x => (f x,g x)) := by
    ext x y
    change (f ∘ x = f ∘ y ∧ g ∘ x = g ∘ y) ↔ (fun a => (f a,g a)) ∘ x = (fun a => (f a,g a)) ∘ y
    simp [funext_iff,forall_and]
  have h' : Setoid.ker f ⊓ Setoid.ker g = Setoid.ker (fun x => (f x,g x)) := by
    ext x y;change (f x = f y ∧ g x = g y) ↔ (f x,g x) = (f y,g y);simp
  simp only [post,h,h',iid_prob,prod_div_distrib]

end BitOT.Random.OT
end

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

abbrev E := Fin 8
abbrev Coin := E × Fin 6
def up (k : Fin 6) : E := k.castLE (by decide)
def raw : Space E where
  w _ := 1/8
  nn _ := by norm_num
  pos _ := by norm_num
  tot := by norm_num
def dist : Space (Fin 6) where
  w i := Noise.noise (up i)/206
  nn i := by fin_cases i <;> norm_num [Noise.noise,up]
  pos i := by fin_cases i <;> norm_num [Noise.noise,up]
  tot := by norm_num [Fin.sum_univ_succ,up,Noise.noise]
def coin := times raw dist
def edge (z : Coin) := z.1
def w (z : Coin) := z.1 + up z.2
def left (e : E) : Fin 4 := ⟨e.val/2,by omega⟩
def right (e : E) : Fin 4 := left (e-1)
def start (l : Fin 4) : E := ⟨2*l.val,by omega⟩
def next (l : Fin 4) : E := start l + 1
def Ends (a : E → Fin 4) (b : Fin 4 → E) :=
  ∀ i j, a i = j ↔ i=b j ∨ i=b j+1
theorem endsL : Ends left start := by unfold Ends;decide
theorem endsR : Ends right next := by unfold Ends;decide
theorem offset (f : E → ℝ) :
    avg dist.toLaw (fun z => f (up z)) = ∑ k, Noise.noise k/206 * f k := by
  norm_num [avg,dist,Fin.sum_univ_succ,up,Noise.noise]
theorem unit (e v : E) :
    avg dist.toLaw (fun i => ind (v = w (e,i))) = Noise.noise (v-e)/206 := by
  have hh (i) : v = w (e,i) ↔ v-e = up i := by rw [sub_eq_iff_eq_add',w]
  simp_rw [hh]
  rw [offset (fun k => ind (v-e = k))]
  simp [ind]
theorem at_edge (e : E) (f : Coin → ℝ) :
    avg coin.toLaw (fun z => f z * ind (e = edge z)) =
      (1/8)*avg dist.toLaw (fun i => f (e,i)) := by
  rw [coin,joint,avg,sum_eq_single e]
  · simp [edge,ind,raw]
  · intro j _ hj
    simp [edge,ind,Ne.symm hj,av_const]
  · simp
theorem edge_mass (z : Coin) : coin.prob (Setoid.ker edge) z = 1/8 := by
  simpa [prob,av_const] using at_edge (edge z) (fun _ => 1)
theorem w_mass (z : Coin) : coin.prob (Setoid.ker w) z = 1/8 := by
  rw [prob,coin,joint,exchange]
  apply Eq.trans _ (av_const dist.toLaw (1/8))
  apply av_congr
  intro i _
  change avg raw.toLaw (fun e => ind (w z = e+up i)) = _
  simp only [←sub_eq_iff_eq_add,avg,raw,ind]
  simp
theorem edge_law (z : Coin) :
    coin.post (Setoid.ker w) (Setoid.ker edge) z = Noise.noise (w z-edge z)/206 := by
  rw [post,edge_mass,prob]
  change avg _ (fun y => ind (w z=w y ∧ edge z=edge y)) / _ = _
  simp_rw [and_ind]
  rw [at_edge,unit,mul_div_cancel_left₀ _ (by norm_num)]
variable {a : E → Fin 4} {b : Fin 4 → E}
def tip (a : E → Fin 4) (z : Coin) := a (edge z)
theorem at_tip (h : Ends a b) (l : Fin 4) (f : Coin → ℝ) :
    avg coin.toLaw (fun z => f z * ind (l = tip a z)) =
      (1/8)*avg dist.toLaw (fun i => f (b l,i)) +
      (1/8)*avg dist.toLaw (fun i => f (b l+1,i)) := by
  have e (z) : ind (l = tip a z) = ind (b l=edge z)+ind (b l+1=edge z) := by
    rw [tip,show l = a (edge z) ↔ a (edge z) = l from eq_comm,h]
    have hh : b l ≠ b l+1 := by simp
    by_cases hx : b l=edge z
    · rw [←hx];simp [ind,Ne.symm hh]
    · simp [ind,Ne.symm hx,hx,show edge z=b l+1 ↔ b l+1=edge z from eq_comm]
  simp_rw [e,mul_add,plus_avg,at_edge]
theorem tip_mass (h : Ends a b) (z : Coin) : coin.prob (Setoid.ker (tip a)) z = 1/4 := by
  have g := at_tip h (tip a z) (fun _ => 1)
  simp only [one_mul,av_const] at g
  exact g.trans (by norm_num)
theorem tip_law (h : Ends a b) (z : Coin) :
    coin.post (Setoid.ker w) (Setoid.ker (tip a)) z = Noise.plus (w z-b (tip a z))/412 := by
  rw [post,tip_mass h,prob]
  change avg _ (fun y => ind (w z=w y ∧ tip a z=tip a y)) / _ = _
  simp_rw [and_ind]
  rw [at_tip h,unit,unit,Noise.translate,sub_add_eq_sub_sub]
  ring

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.tip_law

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

theorem edge_test (f : E → ℝ) :
    avg coin.toLaw (fun z => f (w z-edge z)) = ∑ k, Noise.noise k/206*f k := by
  simpa [w,edge,coin,←offset] using marginal raw dist (fun z => f (up z))
theorem plus_test (f : E → ℝ) :
    (avg dist.toLaw (fun i => f (up i)) + avg dist.toLaw (fun i => f (1+up i))) / 2 =
      ∑ k, Noise.plus k/412*f k := by
  have he : avg dist.toLaw (fun i => f (1+up i)) = ∑ k, Noise.noise (k-1)/206*f k := by
    rw [offset (fun k => f (1+k))]
    apply Fintype.sum_equiv (Equiv.addLeft (1:E))
    intro i
    simp
  rw [he,offset,←sum_add_distrib,sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Noise.translate];ring
theorem tip_test {a b} (h : Ends a b) (f : E → ℝ) :
    avg coin.toLaw (fun z => f (w z-b (tip a z))) = ∑ k, Noise.plus k/412*f k := by
  let F (j : Fin 4) z := f (w z-b j) * ind (j=tip a z)
  have h1 (z) : f (w z-b (tip a z)) = ∑ j, F j z := by simp [F,ind]
  have h2 (j) : avg coin.toLaw (F j) = (∑ k, Noise.plus k/412*f k)/4 := by
    unfold F
    rw [at_tip h,←plus_test]
    simp only [w,add_sub_cancel_left,add_assoc]
    ring
  simp_rw [h1]
  rw [sum_avg coin.toLaw F]
  simp [h2];ring
theorem sep (p : Law A) (i j : Fin q) (h : i ≠ j) (f g : A → ℝ) :
    avg (draws p q) (fun x => f (x i)*g (x j)) = avg p f * avg p g := by
  let F (u : A → ℝ) (k l : Fin q) (a : A) := if l=k then u a else 1
  have he := independent p (fun l a => F f i l a * F g j l a)
  have hh (l : Fin q) : avg p (fun a => F f i l a * F g j l a) =
      (if l=i then avg p f else 1)*(if l=j then avg p g else 1) := by
    by_cases u : l=i
    · subst l; simp [F,h]
    by_cases v : l=j
    · subst l; simp [F,h.symm]
    simp [F,u,v,avg,p.tot]
  simp_rw [hh,prod_mul_distrib] at he
  simpa [F] using he
abbrev World (Z : Type) (q : ℕ) := Z × (Fin q → Coin)
def law (p : Space Z) (q : ℕ) := times p (iid coin q)
abbrev obs (Z : Type) (q : ℕ) := tensor (⊤ : Setoid Z) (observe q w)
def channel (p : Space Z) (H : Setoid Z) (q : ℕ) (a : Coin → I) (c : Coin → E) (v : E → ℝ) (n : ℝ)
    (h : ∀ z, coin.post (Setoid.ker w) (Setoid.ker a) z = v (c z)/n)
    (t : ∀ f : E → ℝ, avg coin.toLaw (fun z => f (c z)) = ∑ k, v k/n*f k) :
    (law p q).Channel q (obs Z q) (tensor H (observe q a)) v n where
  coord i z := c (z.2 i)
  law z := by rw [law,obs,tensor_post,iid_post];simp_rw [h]
  single i f := by
    simp only [law,joint,av_const]
    exact (Sampling.single coin.toLaw i (fun z => f (c z))).trans (t f)
  pair i j hij f g := by
    simp only [law,joint,av_const]
    change avg (draws coin.toLaw q) _ = avg (draws coin.toLaw q) _ * avg (draws coin.toLaw q) _
    rw [sep coin.toLaw i j hij (fun z => f (c z)) (fun z => g (c z)),
      Sampling.single coin.toLaw i (fun z => f (c z)),Sampling.single coin.toLaw j (fun z => g (c z))]
theorem uniform (p : Space Z) (x : World Z q) :
    (law p q).prob (obs Z q) x = ((2:ℝ)^(3*q))⁻¹ := by
  rw [law,obs,factor,trivial_mass,one_mul,iid_prob,pow_mul]
  simp [w_mass]
  norm_num

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.channel
#print axioms BitOT.Random.OT.uniform

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

abbrev Pair := Bool × Bool
abbrev Triple := Bool × Pair
/-- Reverse, sender's two bits, receiver's choice. -/
abbrev Call := Bool × Pair × Bool
def readBit (s : Pair) (j : Bool) := if j then s.2 else s.1
def secret (s : Call) (r : Bool) : Pair :=
  if r≠s.1 then (s.2.2,false) else s.2.1
def record (s : Call) (r : Bool) : Pair :=
  if r≠s.1 then (s.2.2,readBit s.2.1 s.2.2) else s.2.1
def tipOf (r : Bool) (e : E) := if r then right e else left e
/-- Each adjacent pair of edges has the same local record. -/
def pads : Fin 4 → Pair := ![(false,false),(true,false),(true,true),(false,true)]
def keys : Fin 4 → Pair := ![(true,false),(false,true),(true,true),(false,false)]
def orient (r : Bool) (e : E) := if r then e-1 else e
def key (s : Call) (e : E) := keys (right (orient s.1 e))
def pad (s : Call) (e : E) := pads (left (orient s.1 e))
def shift (s : Call) (e : E) := xor s.2.2 (key s e).1
def ciphertext (s : Call) (e : E) (j : Bool) :=
  xor (readBit s.2.1 j) (readBit (pad s e) (xor j (shift s e)))
def wire (s : Call) (e : E) : Triple :=
  (shift s e,ciphertext s e false,ciphertext s e true)
def decode (r dir : Bool) (a : Fin 4) (h : Pair) (t : Triple) : Pair :=
  let decrypt := if dir then keys (a-1) else keys a
  if r≠dir then (h.1,xor (readBit t.2 h.1) decrypt.2) else h
theorem correct : ∀ s e r, decode r s.1 (tipOf r e) (secret s r) (wire s e) = record s r := by
  decide
def tell (r dir : Bool) (a : Fin 4) (h : Pair) :=
  if r≠dir then xor h.1 (if dir then keys (a-1) else keys a).1 else false
def reply (r dir : Bool) (a : Fin 4) (h : Pair) (d : Bool) : Pair :=
  if r≠dir then (false,false)
  else (xor h.1 (readBit (pads a) d),xor h.2 (readBit (pads a) (!d)))
theorem local_wire : ∀ s e r,
    tell r s.1 (tipOf r e) (secret s r) = (if r≠s.1 then (wire s e).1 else false) ∧
    reply r s.1 (tipOf r e) (secret s r) (wire s e).1 =
      (if r≠s.1 then (false,false) else (wire s e).2) := by decide
def undoPad : Pair → Fin 4 := fun u =>
  if u.1 then (if u.2 then 2 else 1) else (if u.2 then 3 else 0)
def undoKey : Pair → Fin 4 := fun u =>
  if u.1 then (if u.2 then 2 else 0) else (if u.2 then 1 else 3)
def restore (r dir : Bool) (u : Pair) (t : Triple) : Fin 4 :=
  let v := (xor u.1 t.2.1,xor u.2 t.2.2)
  let k := undoKey (xor u.1 t.1,xor u.2 (readBit t.2 u.1))
  if r≠dir then (if dir then k+1 else k) else undoPad (if t.1 then v.swap else v)
theorem recover : ∀ s e r, restore r s.1 (record s r) (wire s e) = tipOf r e := by decide
theorem unique_edge : ∀ x y, left x = left y → right x = right y → x=y := by decide
theorem permutes (s : Call) : Function.Bijective (wire s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [E,Triple,Pair]⟩
  intro x y h
  have he (r) : tipOf r x = tipOf r y := by rw [←recover s x,←recover s y,h]
  exact unique_edge x y (he false) (he true)

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.correct
#print axioms BitOT.Random.OT.local_wire
#print axioms BitOT.Random.OT.recover
#print axioms BitOT.Random.OT.permutes

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} {m q : ℕ}

/-- Original finite protocol histories. False denotes Alice and true Bob.
The two local histories retain transcripts, choices and delivered bits. -/
inductive Runs (D : Bool → Setoid Z) (c : Fin q → Z → Call) :
    Finset (Fin q) → Setoid Z → (Bool → Setoid Z) → Prop
  | init : Runs D c ∅ ⊤ D
  | say {s P H} (r : Bool) (Q : Setoid Z) : Runs D c s P H → Q ≤ P → H r ≤ Q →
      Runs D c s Q (fun b => H b ⊓ Q)
  | call {s P H} (i : Fin q) : Runs D c s P H → i ∉ s →
      P ≤ Setoid.ker (fun z => (c i z).1) →
      (∀ r, H r ≤ Setoid.ker (fun z => secret (c i z) r)) →
      Runs D c (insert i s) P (fun r => H r ⊓ Setoid.ker (fun z => record (c i z) r))

abbrev liftZ (q : ℕ) (P : Setoid Z) : Setoid (World Z q) := P.comap Prod.fst
abbrev side (q : ℕ) (D : Bool → Setoid Z) (r : Bool) :=
  tensor (D r) (observe q (tip (tipOf r)))
def msg (c : Fin q → Z → Call) (i : Fin q) (x : World Z q) := wire (c i x.1) (edge (x.2 i))
abbrev sent (c : Fin q → Z → Call) (s : Finset (Fin q)) (P : Setoid Z) : Setoid (World Z q) :=
  liftZ q P ⊓ Setoid.ker (fun x (i : s) => msg c i.val x)
theorem sent_iff {c : Fin q → Z → Call} {s P} {x y} :
    (sent c s P).r x y ↔ P.r x.1 y.1 ∧ ∀ i ∈ s, msg c i x = msg c i y :=
  and_congr_right fun _ => ⟨fun h i hi => congrFun h ⟨i,hi⟩,
    fun h => funext fun i => h i.val i.property⟩

variable {L R T Q : Setoid Z}
theorem role_step {r : Bool} (D : Bool → Setoid Z) (h : Chat (D false) (D true) T)
    (hp : Q ≤ T) (he : D r ⊓ T ≤ Q) : Chat (D false) (D true) Q := by
  apply Chat.step h hp
  cases r
  · exact Or.inl he
  · exact Or.inr he

/-- Use one padded public slot on each side when the speaker depends
on the earlier public messages. -/
theorem branch (D : Bool → Setoid Z) (h : Chat (D false) (D true) T)
    (speaker : Z → Bool) (known : T ≤ Setoid.ker speaker)
    (hp : Q ≤ T) (he : ∀ x y, T.r x y → (D (speaker x)).r x y → Q.r x y) :
    Chat (D false) (D true) Q := by
  let M : Setoid Z :=
   { r := fun x y => T.r x y ∧ (speaker x = false → Q.r x y)
     iseqv := {
       refl := fun x => ⟨T.refl x,fun _ => Q.refl x⟩
       symm := fun h => ⟨T.symm h.1,fun e => Q.symm (h.2 ((known h.1).trans e))⟩
       trans := fun a b => ⟨T.trans a.1 b.1,fun e =>
         Q.trans (a.2 e) (b.2 ((known a.1).symm.trans e))⟩ } }
  have hm : Chat (D false) (D true) M := by
    refine Chat.step h (fun _ _ a => a.1) (Or.inl ?_)
    intro x y a
    refine ⟨a.2,fun e => he x y a.2 ?_⟩
    rw [e];exact a.1
  refine Chat.step hm (fun _ _ a => ⟨hp a,fun _ => a⟩) (Or.inr ?_)
  intro x y a
  cases e : speaker x
  · exact a.2.2 e
  · apply he x y a.2.1
    rw [e];exact a.1

variable {D : Bool → Setoid Z} {c : Fin q → Z → Call} {s P H}
theorem history (run : Runs D c s P H) (r : Bool) :
    H r ≤ D r ∧ H r ≤ P ∧ ∀ i ∈ s, P ≤ Setoid.ker (fun z => (c i z).1) ∧
      H r ≤ Setoid.ker (fun z => record (c i z) r) := by
  induction run with
  | init => exact ⟨le_rfl,le_top,by simp⟩
  | say _ _ _ h _ ih =>
    exact ⟨inf_le_left.trans ih.1,inf_le_right,fun i hi =>
      ⟨h.trans (ih.2.2 i hi).1,inf_le_left.trans (ih.2.2 i hi).2⟩⟩
  | call i _ _ d _ ih =>
    refine ⟨inf_le_left.trans ih.1,inf_le_left.trans ih.2.1,fun j hj => ?_⟩
    rcases mem_insert.mp hj with e|e
    · subst j;exact ⟨d,inf_le_right⟩
    · exact ⟨(ih.2.2 j e).1,inf_le_left.trans (ih.2.2 j e).2⟩

theorem mix {x y z : Z} (h : Chat L R T) (t : T.r x y) (a : L.r x z) (b : R.r y z) : T.r x z := by
  induction h with
  | nil => trivial
  | @step S Q _ h e ih =>
    have s := ih (h t)
    rcases e with g|g
    · exact g ⟨a,s⟩
    · exact Q.trans t (g ⟨b,S.trans (S.symm (h t)) s⟩)

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.history
#print axioms BitOT.Random.OT.mix

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

omit [Fintype Z]
variable {D : Bool → Setoid Z} {c : Fin q → Z → Call} {s P H}
theorem same_tip (i : Fin q) {r} {x y : World Z q} (h : (side q D r).r x y) :
    tipOf r (edge (x.2 i)) = tipOf r (edge (y.2 i)) := congrFun h.2 i

theorem expand (run : Runs D c s P H) :
    Chat (side q D false) (side q D true) (sent c s P) ∧
    ∀ r, side q D r ⊓ sent c s P ≤ liftZ q (H r) := by
  induction run with
  | init =>
    have ht : sent c ∅ ⊤ = ⊤ := by
      ext x y
      rw [sent_iff]
      exact ⟨fun _ => trivial,fun _ => ⟨trivial,by simp⟩⟩
    rw [ht]
    exact ⟨Chat.nil,fun _ _ _ h => h.1.1⟩
  | @say s P H r Q _ hp hl ih =>
    have hq : sent c s Q ≤ sent c s P := by
      intro x y h
      obtain ⟨a,b⟩ := sent_iff.mp h
      exact sent_iff.mpr ⟨hp a,b⟩
    refine ⟨role_step (r:=r) (side q D) ih.1 hq ?_,?_⟩
    · intro x y h
      exact sent_iff.mpr ⟨hl (ih.2 r h),(sent_iff.mp h.2).2⟩
    · intro b x y h
      exact ⟨ih.2 b ⟨h.1,hq h.2⟩,(sent_iff.mp h.2).1⟩
  | @call s P H i _ _ dir data ih =>
    let T := sent c s P
    let U := T ⊓ Setoid.ker (fun x => (msg c i x).1)
    let V := sent c (insert i s) P
    let d := fun x : World Z q => (c i x.1).1
    have known {x y} (h : T.r x y) : d x = d y := dir (sent_iff.mp h).1
    have inputs (r : Bool) {x y} (t : T.r x y) (h : (side q D r).r x y) :
        secret (c i x.1) r = secret (c i y.1) r := data r (ih.2 r ⟨h,t⟩)
    have hU : Chat (side q D false) (side q D true) U := by
      refine branch (side q D) ih.1 (fun x => !(d x)) (fun _ _ h => congrArg Bool.not (known h))
        inf_le_left ?_
      intro x y t l
      refine ⟨t,?_⟩
      let r := !(d x)
      have a : r ≠ (c i x.1).1 := Bool.not_ne_self _
      have b : r ≠ (c i y.1).1 := fun e => a (e.trans (known t).symm)
      have e := (local_wire (c i x.1) (edge (x.2 i)) r).1
      rw [ite_eq_left a,show (c i x.1).1 = (c i y.1).1 from known t,same_tip i l,inputs r t l,
        (local_wire _ _ r).1,ite_eq_left b] at e
      exact e.symm
    have keep {x y} (h : V.r x y) : T.r x y ∧ msg c i x = msg c i y := by
      obtain ⟨a,b⟩ := sent_iff.mp h
      exact ⟨sent_iff.mpr ⟨a,fun j hj => b j (mem_insert_of_mem hj)⟩,b i (mem_insert_self ..)⟩
    have hV : Chat (side q D false) (side q D true) V := by
      refine branch (side q D) hU d (fun _ _ h => known h.1)
        (fun _ _ h => ⟨(keep h).1,congrArg Prod.fst (keep h).2⟩) ?_
      intro x y t l
      obtain ⟨hp,hs⟩ := sent_iff.mp t.1
      refine sent_iff.mpr ⟨hp,fun j hj => ?_⟩
      rcases mem_insert.mp hj with hh|hh
      · subst j
        refine Prod.ext t.2 ?_
        let r := d x
        have e := (local_wire (c i x.1) (edge (x.2 i)) r).2
        have hh : (wire (c i x.1) (edge (x.2 i))).1 = (wire (c i y.1) (edge (y.2 i))).1 := t.2
        rw [ite_eq_right (not_not.mpr rfl),show (c i x.1).1 = (c i y.1).1 from known t.1,
          same_tip i l,inputs r t.1 l,hh,(local_wire _ _ r).2,ite_eq_right (not_not.mpr (known t.1))] at e
        exact e.symm
      · exact hs j hh
    refine ⟨hV,fun r x y h => ?_⟩
    obtain ⟨t,e⟩ := keep h.2
    refine ⟨ih.2 r ⟨h.1,t⟩,?_⟩
    change record (c i x.1) r = record (c i y.1) r
    unfold msg at e
    rw [←correct _ (edge (x.2 i)),←correct (c i y.1) (edge (y.2 i)),
      show (c i x.1).1 = (c i y.1).1 from known t,same_tip i h.1,inputs r t h.1,e]

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.expand

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

/-- A test of a full local history, restricted to a fixed local input and
allowed output, gives no more information about the other input. -/
def Private (p : Space Z) (Y H X : Setoid Z) : Prop :=
  ∀ x (f : Z → ℝ), H ≤ Setoid.ker f → (∀ y, ¬ X.r x y → f y=0) →
    avg p.toLaw (fun y => f y * ind (Y.r x y)) = avg p.toLaw f * p.post Y X x

def changeEdge (s t : Call) : E ≃ E :=
  (Equiv.ofBijective (wire s) (permutes s)).trans (Equiv.ofBijective (wire t) (permutes t)).symm
theorem matches_wire (s t : Call) (e : E) : wire t (changeEdge s t e) = wire s e :=
  (Equiv.ofBijective (wire t) (permutes t)).apply_symm_apply _
def align (c : Fin q → Z → Call) (x y : Z) : (Fin q → Coin) ≃ (Fin q → Coin) :=
  Equiv.piCongrRight (fun i => Equiv.prodCongr (changeEdge (c i x) (c i y)) (Equiv.refl (Fin 6)))

variable {D : Bool → Setoid Z} {c : Fin q → Z → Call} {P : Setoid Z} {H : Bool → Setoid Z}
omit [Fintype Z] in
theorem simulation (run : Runs D c univ P H) {r} {x y} (h : (H r).r x y) (z : Fin q → Coin) :
    (side q D r ⊓ sent c univ P).r (x,z) (y,align c x y z) := by
  have e (i) : msg c i (x,z) = msg c i (y,align c x y z) := (matches_wire _ _ _).symm
  obtain ⟨hd,hp,ha⟩ := history run r
  refine ⟨⟨hd h,funext fun i => ?_⟩,sent_iff.mpr ⟨hp h,fun i _ => e i⟩⟩
  obtain ⟨dr,rr⟩ := ha i (mem_univ _)
  change tipOf r (edge (z i)) = tipOf r (edge (align c x y z i))
  have d : (c i x).1 = (c i y).1 := dr (hp h)
  have u : record (c i x) r = record (c i y) r := rr h
  have w' : wire (c i x) (edge (z i)) = wire (c i y) (edge (align c x y z i)) := e i
  rw [←recover (c i x),←recover (c i y),d,u,w']

theorem lift_mass (p : Space Z) (U : Setoid Z) (x : World Z q) :
    (law p q).prob (liftZ q U) x = p.prob U x.1 := by
  rw [prob,law,joint]
  change avg _ (fun y => avg _ (fun _ => ind (U.r x.1 y))) = _
  simp only [av_const,prob]
theorem privacy (p : Space Z) (run : Runs D c univ P H) {r} {Y X : Setoid Z}
    (priv : Private p Y (H r) X) {V : Setoid (World Z q)}
    (h : side q D r ⊓ sent c univ P ≤ V) (hX : V ≤ liftZ q X) :
    (law p q).post (liftZ q Y) V = (law p q).post (liftZ q Y) (liftZ q X) := by
  funext x
  let f y := avg (iid coin q).toLaw (fun z => ind (V.r x (y,z)))
  have hf : H r ≤ Setoid.ker f := by
    intro y y' e
    change f y = f y'
    apply Fintype.sum_equiv (align c y y')
    intro z
    have a := h (simulation run e z)
    have eq : V.r x (y,z) ↔ V.r x (y',align c y y' z) :=
      ⟨fun l => V.trans l a,fun l => V.trans l (V.symm a)⟩
    simp only [eq];rfl
  have hv (y) (hy : ¬X.r x.1 y) : f y = 0 := by
    have hh z : ¬V.r x (y,z) := fun a => hy (hX a)
    simp [f,ind,hh,av_const]
  have e1 : (law p q).prob V x = avg p.toLaw f := joint _ _ _
  have e2 : (law p q).prob (liftZ q Y ⊓ V) x =
      avg p.toLaw (fun y => f y * ind (Y.r x.1 y)) := by
    rw [prob,law,joint]
    refine av_congr _ (fun y _ => ?_)
    change avg _ (fun z => ind (Y.r x.1 y ∧ V.r x (y,z))) = _
    simp_rw [and_ind,const_avg]
    exact mul_comm _ _
  have e3 : liftZ q Y ⊓ liftZ q X = liftZ q (Y ⊓ X) := rfl
  have pos := (law p q).positive V x
  rw [e1] at pos
  rw [post,post,e3,lift_mass,lift_mass,e1,e2,priv _ _ hf hv,mul_div_cancel_left₀ _ pos.ne',post]

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.simulation
#print axioms BitOT.Random.OT.privacy

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

abbrev init (A B : Type) (r : Bool) : Setoid (A × B) :=
  if r then Setoid.ker Prod.snd else Setoid.ker Prod.fst
def graph : Graph := fun _ u v => ∀ i, ∃ e, left e=u i ∧ right e=v i
/-- Local seeds include the corresponding input. Their positive laws
are independent. Messages can have arbitrary finite ranges. -/
structure Protocol (F : Cell m → Bool) (q : ℕ) (A B : Type) [Fintype A] [Fintype B] where
  alice : Space A
  bob : Space B
  X : A → Input m
  Y : B → Input m
  xlaw : ∀ x, alice.prob (Setoid.ker X) x = ((2:ℝ)^m)⁻¹
  ylaw : ∀ y, bob.prob (Setoid.ker Y) y = ((2:ℝ)^m)⁻¹
  c : Fin q → A × B → Call
  P : Setoid (A × B)
  H : Bool → Setoid (A × B)
  run : Runs (init A B) c univ P H
  output : H true ≤ Setoid.ker (fun z => F (X z.1,Y z.2))
  privA : Private (times alice bob) (Setoid.ker (fun z => Y z.2)) (H false)
    (Setoid.ker (fun z => X z.1))
  privB : Private (times alice bob) (Setoid.ker (fun z => X z.1)) (H true)
    (Setoid.ker (fun z => (Y z.2,F (X z.1,Y z.2))))

abbrev L (A B : Type) (q : ℕ) := side q (init A B) false
abbrev R (A B : Type) (q : ℕ) := side q (init A B) true
theorem combined (A B : Type) (q : ℕ) :
    L A B q ⊓ R A B q = tensor (⊥ : Setoid (A × B)) (observe q edge) := by
  ext x y
  change ((x.1.1=y.1.1 ∧ tip left ∘ x.2 = tip left ∘ y.2) ∧
    x.1.2=y.1.2 ∧ tip right ∘ x.2 = tip right ∘ y.2) ↔ x.1=y.1 ∧ edge ∘ x.2 = edge ∘ y.2
  constructor
  · rintro ⟨⟨hx,ha⟩,hy,hb⟩
    exact ⟨Prod.ext hx hy,funext fun i => unique_edge _ _ (congrFun ha i) (congrFun hb i)⟩
  · intro h
    exact ⟨⟨(Prod.ext_iff.mp h.1).1,congrArg (left ∘ ·) h.2⟩,
      (Prod.ext_iff.mp h.1).2,congrArg (right ∘ ·) h.2⟩

theorem ratio (a : Space A) (b : Space B) (z : World (A × B) q) :
    (law (times a b) q).prob (L A B q ⊓ R A B q) z =
      (2:ℝ)^q * ((law (times a b) q).prob (L A B q) z * (law (times a b) q).prob (R A B q) z) := by
  have h : (⊥ : Setoid (A × B)) = tensor (⊥ : Setoid A) (⊥ : Setoid B) := by
    ext x y;exact Prod.ext_iff
  have h1 : init A B false = tensor (⊥ : Setoid A) (⊤ : Setoid B) := by
    ext x y;exact ⟨fun e => ⟨e,trivial⟩,fun e => e.1⟩
  have h2 : init A B true = tensor (⊤ : Setoid A) (⊥ : Setoid B) := by
    ext x y;exact ⟨fun e => ⟨trivial,e⟩,fun e => e.2⟩
  rw [combined,law,factor,h,factor,iid_prob]
  change _ = (2:ℝ)^q * ((times (times a b) (iid coin q)).prob
    (tensor (init A B false) (observe q (tip left))) z *
    (times (times a b) (iid coin q)).prob (tensor (init A B true) (observe q (tip right))) z)
  rw [h1,h2,factor,factor,factor,factor,iid_prob,iid_prob]
  simp only [edge_mass,tip_mass endsL,tip_mass endsR,trivial_mass,mul_one,one_mul,prod_const,
    card_univ,Fintype.card_fin]
  rw [show (1/8:ℝ)=(2:ℝ)*((1/4)*(1/4)) by norm_num,mul_pow,mul_pow]
  ring

namespace Protocol
variable {F : Cell m → Bool} (t : Protocol F q A B)
abbrev T := sent t.c univ t.P
def d (z : World (A × B) q) : Left m q := (t.X z.1.1,tip left ∘ z.2)
def e (z : World (A × B) q) : Right m q :=
  (t.Y z.1.2,tip right ∘ z.2,F (t.X z.1.1,t.Y z.1.2))
theorem chat : Chat (L A B q) (R A B q) t.T := (expand t.run).1
theorem right : R A B q ⊓ t.T ≤ Setoid.ker t.e := by
  intro x y h
  exact Prod.ext (congrArg t.Y h.1.1) (Prod.ext h.1.2 (t.output ((expand t.run).2 true h)))
theorem replay (x y) (eq : t.T.r x y) (h : graph q (t.d x).2 (t.e y).2.1) :
    F ((t.d x).1,(t.e y).1) = (t.e y).2.2 := by
  choose v hv using h
  let z : World (A × B) q := ((x.1.1,y.1.2),fun i => (v i,0))
  have hl : (L A B q).r x z := ⟨rfl,funext fun i => (hv i).1.symm⟩
  have hr : (R A B q).r y z := ⟨rfl,funext fun i => (hv i).2.symm⟩
  have ht := mix t.chat eq hl hr
  have he : t.e y = t.e z := t.right ⟨hr,t.T.trans (t.T.symm eq) ht⟩
  exact (congrArg (fun a : Right m q => a.2.2) he).symm
end Protocol

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.ratio
#print axioms BitOT.Random.OT.Protocol.replay

noncomputable section
open scoped Classical
open Finset Real
namespace BitOT.Random.OT
open Sampling Sampling.Space
variable {Z A B I : Type} [Fintype Z] [Fintype A] [Fintype B] {m q : ℕ}

namespace Protocol
variable {F : Cell m → Bool} (t : Protocol F q A B)
abbrev base := times t.alice t.bob
abbrev X0 := Setoid.ker (fun z : A × B => t.X z.1)
abbrev Y0 := Setoid.ker (fun z : A × B => t.Y z.2)
theorem viewA : Setoid.ker t.d = tensor t.X0 (observe q (tip left)) := by
  ext x y
  change t.d x = t.d y ↔ (t.d x).1 = (t.d y).1 ∧ (t.d x).2 = (t.d y).2
  exact Prod.ext_iff
theorem viewB : Setoid.ker (fun z => (t.e z).2.1) =
    tensor (⊤ : Setoid (A × B)) (observe q (tip OT.right)) := by
  ext x y;exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
theorem initialA : L A B q ≤ Setoid.ker t.d := by
  intro x y h
  exact Prod.ext (congrArg t.X h.1) h.2
theorem inputs (z : World (A × B) q) :
    (law t.base q).prob (Setoid.ker (O t.d t.e)) z = ((2:ℝ)^m*2^m)⁻¹ := by
  have he : Setoid.ker (O t.d t.e) = liftZ q (tensor (Setoid.ker t.X) (Setoid.ker t.Y)) := by
    ext x y;exact Prod.ext_iff
  rw [he,lift_mass,base,factor,t.xlaw,t.ylaw,mul_inv]
set_option maxHeartbeats 800000 in
def records : Records graph F q (World (A × B) q) where
  p := law t.base q
  d := t.d
  e := t.e
  L := L A B q
  R := R A B q
  W := obs (A × B) q
  T := t.T
  chat := t.chat
  left := t.initialA
  right := t.right
  inputs := t.inputs
  support z i := ⟨edge (z.2 i),rfl,rfl⟩
  replay := t.replay
  alice := privacy t.base t.run t.privA (V:=Setoid.ker t.d ⊓ t.T)
    (inf_le_inf_right _ t.initialA)
    (fun _ _ h => congrArg Prod.fst (show t.d _ = t.d _ from h.1))
  bob := privacy t.base t.run t.privB (V:=Setoid.ker t.e ⊓ t.T)
    (le_inf t.right inf_le_right)
    (fun _ _ h => congrArg (fun x : Right m q => (x.1,x.2.2)) (show t.e _ = t.e _ from h.1))
  base := ratio t.alice t.bob
  uniform := uniform _
  a := by
    rw [t.viewA]
    exact channel _ _ _ (tip left) (fun z => w z-start (tip left z)) _ _ (tip_law endsL) (tip_test endsL)
  b := by
    rw [t.viewB]
    exact channel _ _ _ (tip OT.right) (fun z => w z-next (tip OT.right z)) _ _ (tip_law endsR) (tip_test endsR)
  ab := by
    rw [combined]
    exact channel _ _ _ edge (fun z => w z-edge z) _ _ edge_law edge_test
  localB := fun _ _ h => h.2
  freshA := by
    funext z
    rw [t.viewA]
    simp only [obs,L,side,law,tensor_post];rfl
  freshB := by
    funext z
    rw [t.viewB]
    simp only [obs,R,side,law,tensor_post];rfl
end Protocol

open Filter
/-- The exceptional set is chosen before the protocol, tape types and call budget. -/
theorem adaptive :
    ∀ᶠ m : ℕ in atTop, ∃ E : Finset (Cell m → Bool),
      E.card * 2^(3*m) ≤ (4*m+1)*2^Fintype.card (Cell m) ∧
      ∀ F ∉ E, ∀ q, ∀ (A B : Type) [Fintype A] [Fintype B], Protocol F q A B →
        2*m-16*lg m-C ≤ q*Noise.kappa := by
  filter_upwards [typical graph] with m h
  obtain ⟨E,hE,hb⟩ := h
  exact ⟨E,hE,fun F hf q A B _ _ t => hb F hf q _ t.records⟩

end BitOT.Random.OT
end
#print axioms BitOT.Random.OT.Protocol.records
#print axioms BitOT.Random.OT.adaptive
