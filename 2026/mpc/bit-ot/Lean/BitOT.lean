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
