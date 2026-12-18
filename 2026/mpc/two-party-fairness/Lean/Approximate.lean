import Mathlib

namespace Approximate

theorem stopping (v m δ η : ℝ) (lo : 0 ≤ η) (hi : η ≤ 1)
    (bound : |v| ≤ δ + 8*m*η + η^2) :
    |v| ≤ δ + (8*m+1)*η := by nlinarith

/-- Entry in a singular basis. The factor for the larger singular value
is bounded even when the value is arbitrarily close to zero. -/
theorem clip (a c d P η : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ P) (he : 0 ≤ η) (h : |a| ≤ P*(c+d)+η) :
    ∃ t : ℝ, |t| ≤ 2*P ∧ |a - max c d*t| ≤ η := by
  obtain ⟨w, hw, hr⟩ : ∃ w : ℝ, |w| ≤ P*(c+d) ∧ |a-w| ≤ η := by
    have hn : 0 ≤ P*(c+d) := by positivity
    rw [abs_le] at h
    by_cases h₁ : P*(c+d) < a
    · exact ⟨P*(c+d), le_of_eq (abs_of_nonneg hn), abs_le.mpr ⟨by linarith, by linarith⟩⟩
    by_cases h₂ : a < -(P*(c+d))
    · exact ⟨-(P*(c+d)), by rw [abs_neg, abs_of_nonneg hn],
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨a, abs_le.mpr ⟨by linarith, by linarith⟩, by simpa⟩
  have H : |w| ≤ 2*P*max c d := by
    have hcd : c+d ≤ 2*max c d := by linarith [le_max_left c d, le_max_right c d]
    linarith [mul_le_mul_of_nonneg_left hcd hp]
  rcases (le_max_of_le_left hc : 0 ≤ max c d).eq_or_lt with hz | hz
  · have hw0 : w = 0 := abs_nonpos_iff.mp (by simpa [← hz] using H)
    exact ⟨0, by simpa using hp, by simpa [hw0] using hr⟩
  refine ⟨w / max c d, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact H
  · rwa [mul_div_cancel₀ _ hz.ne']

/-- Multiply the signed stopping difference by 1+r to clear denominators. -/
theorem release (n c d p q g k z r : ℝ)
    (centered : n-c*q-p*d+p*q=g+k+z) :
    r*n + (p*q-r*(k+p*(d-q))) - r*c*q - (p*q+r*g) = r*z := by
  linear_combination r * centered

theorem refuse (a z s : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) (hs : 0 ≤ s) :
    |a*(s*z)| ≤ s*|z| := by
  rw [abs_mul, abs_mul, abs_of_nonneg lo, abs_of_nonneg hs]
  exact mul_le_of_le_one_left (by positivity) hi

theorem survival (s : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1-s)^t*s = 1-(1-s)^T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

end Approximate

#print axioms Approximate.stopping
#print axioms Approximate.clip
#print axioms Approximate.release
#print axioms Approximate.refuse
#print axioms Approximate.survival

noncomputable section
open scoped Classical
open Finset
namespace Approximate
open Matrix
variable {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype K]

def len (v : I → ℝ) := Real.sqrt (v ⬝ᵥ v)
lemma nn (v : I → ℝ) : 0 ≤ len v := Real.sqrt_nonneg _
lemma square (v : I → ℝ) : len v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
lemma coord (v : I → ℝ) (i : I) : |v i| ≤ len v := by
  have hi : v i*v i ≤ v ⬝ᵥ v :=
    single_le_sum (f:=fun j => v j*v j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  nlinarith [square v,sq_abs (v i),nn v]
omit [Fintype L] in
lemma dual (C : Matrix I L ℝ) (v : I → ℝ) : Cᵀ *ᵥ v = v ᵥ* C := by
  rw [← vecMul_transpose,transpose_transpose]
def bounded (B : ℝ) (v : I → ℝ) := ∀ i, |v i| ≤ B
theorem preimage (C : Matrix I L ℝ) (v : I → ℝ) {e : ℝ}
    (h : (C*Cᵀ) *ᵥ v = e • v) (he : e = v ⬝ᵥ ((C*Cᵀ) *ᵥ v)) :
    ∃ b : L → ℝ, bounded 1 b ∧ C *ᵥ b = len (v ᵥ* C) • v := by
  let c := len (v ᵥ* C)
  have hs : c^2 = e := by
    rw [he,← mulVec_mulVec,dotProduct_mulVec,dual]
    exact square _
  by_cases h0 : c = 0
  · exact ⟨0,fun _ => by simp,by rw [mulVec_zero,show len (v ᵥ* C)=0 from h0,zero_smul]⟩
  have hp := lt_of_le_of_ne (nn (v ᵥ* C)) (Ne.symm h0)
  refine ⟨c⁻¹ • (v ᵥ* C),fun i => ?_,?_⟩
  · change |c⁻¹ * (v ᵥ* C) i| ≤ 1
    rw [abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
    exact coord _ _
  rw [mulVec_smul,← dual,mulVec_mulVec,h,smul_smul,← hs,sq,inv_mul_cancel_left₀ h0,dual]
theorem singular (C : Matrix I L ℝ) :
    ∃ U : Matrix I I ℝ, U*Uᵀ = 1 ∧ ∀ i, len (U.col i) = 1 ∧
      ∃ b : L → ℝ, bounded 1 b ∧ C *ᵥ b = len (U.col i ᵥ* C) • U.col i := by
  have h : (C*Cᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self C
  let U : Matrix I I ℝ := h.eigenvectorUnitary.val
  have h1 : Uᵀ * U = 1 := by simpa [star_eq_conjTranspose,U] using h.eigenvectorUnitary.property.1
  have h2 : U * Uᵀ = 1 := by simpa [star_eq_conjTranspose,U] using h.eigenvectorUnitary.property.2
  refine ⟨U,h2,fun i => ⟨?_,?_⟩⟩
  · have he : U.col i ⬝ᵥ U.col i = 1 := by
      change (Uᵀ * U) i i = 1
      rw [h1,one_apply_eq]
    rw [len,he,Real.sqrt_one]
  · rw [show U.col i = _ from h.eigenvectorUnitary_col_eq i]
    apply preimage C _ (h.mulVec_eigenvectorBasis i)
    simpa using h.eigenvalues_eq i
def entry (a : I → ℝ) (N : Matrix I J ℝ) (b : J → ℝ) := a ⬝ᵥ (N *ᵥ b)
theorem expand (N : Matrix I J ℝ) {U : Matrix I I ℝ} {W : Matrix J J ℝ}
    (hu : U*Uᵀ=1) (hw : W*Wᵀ=1) :
    N = ∑ i, ∑ j, entry (U.col i) N (W.col j) • vecMulVec (U.col i) (W.col j) := by
  have he : N = U*((Uᵀ*N*W)*Wᵀ) := by
    rw [Matrix.mul_assoc _ W Wᵀ,hw,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.one_mul]
  ext x y
  conv_lhs => rw [he,Matrix.mul_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hij : entry (U.col i) N (W.col j) = (Uᵀ*N*W) i j := by
    rw [entry,dotProduct_mulVec]
    rfl
  rw [hij]
  simp only [transpose_apply,col_apply]
  ring

end Approximate
end
#print axioms Approximate.preimage
#print axioms Approximate.singular
#print axioms Approximate.expand

noncomputable section
open scoped Classical
open Finset
namespace Approximate
open Matrix
variable {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype K]

def small (A : Matrix I J ℝ) (t : ℝ) := ∀ i j, |A i j| ≤ t
def frob (A : Matrix I J ℝ) := len (fun p : I × J => A p.1 p.2)
def size (I J : Type) [Fintype I] [Fintype J] : ℝ := Fintype.card I * (Fintype.card J : ℝ)
theorem frob_bound {A : Matrix I J ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : small A t) :
    frob A ≤ Real.sqrt (size I J) * t := by
  let v (p : I × J) := A p.1 p.2
  have h : len v ^ 2 ≤ size I J * t^2 := by
    rw [square]
    have he (p : I × J) : v p * v p ≤ t^2 := by
      have h1 : |v p| ≤ t := ha _ _
      nlinarith [sq_abs (v p),abs_nonneg (v p)]
    exact (sum_le_sum (s:=univ) fun p _ => he p).trans_eq (by
      simp [size,Fintype.card_prod,nsmul_eq_mul])
  have hn : 0 ≤ size I J := by unfold size;positivity
  have hh : (Real.sqrt (size I J) * t)^2 = size I J * t^2 := by rw [mul_pow,Real.sq_sqrt hn]
  change len v ≤ _
  exact le_of_sq_le_sq (h.trans hh.ge) (by positivity)
omit [Fintype I] [Fintype J] in
lemma term_le {x : I → ℝ} {y : J → ℝ} {a b : ℝ} (hx : bounded 1 x) (hy : bounded 1 y)
    (h : |a| ≤ b) : small (a • vecMulVec x y) b := by
  intro i j
  change |a*(x i*y j)| ≤ b
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans
    (hy j))).trans h
def test (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ) (p e : ℝ) :=
  ∀ a b, len a = 1 → len b = 1 → |entry a N b| ≤ p*(len (a ᵥ* C)+len (D *ᵥ b))+e
theorem local_factor (C : Matrix I L ℝ) (D : Matrix K J ℝ) {p e : ℝ} (hp : 0 ≤ p)
    (he : 0 ≤ e) (a : I → ℝ) (b : J → ℝ) (ha : len a = 1) (hb : len b = 1)
    (ua : ∃ v, bounded 1 v ∧ C *ᵥ v = len (a ᵥ* C) • a)
    (ub : ∃ v, bounded 1 v ∧ v ᵥ* D = len (D *ᵥ b) • b)
    (t : ℝ) (h : |t| ≤ p*(len (a ᵥ* C)+len (D *ᵥ b))+e) :
    ∃ S : Matrix L J ℝ, ∃ R : Matrix I K ℝ, ∃ Z : Matrix I J ℝ,
      t • vecMulVec a b = C*S + R*D + Z ∧ small S (2*p) ∧ small R (2*p) ∧ small Z e := by
  have A : bounded 1 a := fun i => (coord a i).trans_eq ha
  have B : bounded 1 b := fun i => (coord b i).trans_eq hb
  obtain ⟨v,hv,cv⟩ := ua
  obtain ⟨w,hw,dw⟩ := ub
  obtain ⟨r,hr,hz⟩ := clip _ _ _ _ _ (nn _) (nn _) hp he h
  have hz0 {X Y : Type} : small (0 : Matrix X Y ℝ) (2*p) :=
    fun _ _ => by simp [hp]
  rcases le_total (len (D *ᵥ b)) (len (a ᵥ* C)) with hc|hc
  · rw [max_eq_left hc] at hz
    refine ⟨_,0,_,?_,term_le hv B hr,hz0,term_le A B hz⟩
    rw [Matrix.zero_mul,add_zero,Matrix.mul_smul,mul_vecMulVec,cv,smul_vecMulVec,smul_smul,
      ← add_smul,show r*len (a ᵥ* C)+(t-len (a ᵥ* C)*r) = t by ring]
  · rw [max_eq_right hc] at hz
    refine ⟨0,_,_,?_,hz0,term_le A hw hr,term_le A B hz⟩
    rw [Matrix.mul_zero,zero_add,Matrix.smul_mul,vecMulVec_mul,dw,vecMulVec_smul,smul_smul,
      ← add_smul,show r*len (D *ᵥ b)+(t-len (D *ᵥ b)*r) = t by ring]
omit [Fintype L] [Fintype K] in
theorem sum_bound {B : ℝ} {A : I → J → Matrix L K ℝ} (h : ∀ i j, small (A i j) B) :
    small (∑ i, ∑ j, A i j) (size I J*B) := by
  intro l k
  simp only [Matrix.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => h i j l k))
  simp [size,nsmul_eq_mul,mul_assoc]
theorem factor (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (h : test C D N p e) :
    ∃ S : Matrix L J ℝ, ∃ R : Matrix I K ℝ, ∃ Z : Matrix I J ℝ,
      N = C*S + R*D + Z ∧ small S (size I J*(2*p)) ∧ small R (size I J*(2*p)) ∧
      small Z (size I J*e) := by
  obtain ⟨U,hu,f⟩ := singular C
  obtain ⟨W,hw,g⟩ := singular Dᵀ
  have h1 (i : I) (j : J) := local_factor C D hp he (U.col i) (W.col j)
    (f i).1 (g j).1 (f i).2 (by simpa only [dual,transpose_transpose,vecMul_transpose] using (g j).2)
    _ (h _ _ (f i).1 (g j).1)
  choose S R Z hsr using h1
  refine ⟨_,_,_,?_,sum_bound (fun i j => (hsr i j).2.1),
    sum_bound (fun i j => (hsr i j).2.2.1),sum_bound (fun i j => (hsr i j).2.2.2)⟩
  refine (expand N hu hw).trans ?_
  simp only [Matrix.mul_sum,Matrix.sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (hsr i j).1

end Approximate
end
#print axioms Approximate.local_factor
#print axioms Approximate.factor
#print axioms Approximate.frob_bound

noncomputable section
open scoped Classical
open Finset
namespace Approximate
open Matrix
variable {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype K]

theorem cauchy (a : I → ℝ) (N : Matrix I J ℝ) (b : J → ℝ) :
    |entry a N b| ≤ frob N * (len a*len b) := by
  let v (p : I × J) := N p.1 p.2
  let w (p : I × J) := a p.1 * b p.2
  have e : entry a N b = ∑ p, v p*w p := by
    rw [Fintype.sum_prod_type]
    simp only [entry,mulVec,dotProduct,Finset.mul_sum,v,w]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have he : len w = len a * len b := by
    have hs : len w^2 = (len a * len b)^2 := by
      rw [mul_pow,square,square,square]
      simp only [dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,w]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    exact (sq_eq_sq₀ (nn w) (mul_nonneg (nn a) (nn b))).mp hs
  rw [e,← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  change (∑ p, |v p*w p|) ≤ len v * len w
  simpa only [abs_mul,sq_abs,← sq,len,dotProduct] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun p => |v p|) (fun p => |w p|)
def approx (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ) (p e : ℝ) :=
  ∃ S : Matrix L J ℝ, ∃ R : Matrix I K ℝ, ∃ Z : Matrix I J ℝ,
    N = C*S + R*D + Z ∧ frob S + frob R ≤ p ∧ frob Z ≤ e
theorem from_scores (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (h : test C D N p e) :
    approx C D N ((Real.sqrt (size L J)+Real.sqrt (size I K))*(size I J*(2*p)))
      (Real.sqrt (size I J)*(size I J*e)) := by
  obtain ⟨S,R,Z,eq,hS,hR,hZ⟩ := factor C D N hp he h
  rw [add_mul]
  exact ⟨S,R,Z,eq,add_le_add (frob_bound (by unfold size;positivity) hS)
    (frob_bound (by unfold size;positivity) hR),(frob_bound (by unfold size;positivity) hZ)⟩
theorem to_scores (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    {p e : ℝ} (h : approx C D N p e) : test C D N p e := by
  obtain ⟨S,R,Z,rfl,hp,he⟩ := h
  intro a b ha hb
  have h1 := cauchy (a ᵥ* C) S b
  have h2 := cauchy a R (D *ᵥ b)
  have h3 := cauchy a Z b
  rw [hb,mul_one] at h1
  rw [ha,one_mul] at h2
  rw [ha,hb,one_mul,mul_one] at h3
  have hs : 0 ≤ frob S := nn _
  have hr : 0 ≤ frob R := nn _
  have hS := mul_le_mul_of_nonneg_right (show frob S ≤ p by linarith) (nn (a ᵥ* C))
  have hR := mul_le_mul_of_nonneg_right (show frob R ≤ p by linarith) (nn (D *ᵥ b))
  have h4 : entry a (C*S+R*D+Z) b = entry (a ᵥ* C) S b + entry a R (D *ᵥ b) + entry a Z b := by
    simp only [entry,Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec a C]
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1,h2,h3,hS,hR,he,abs_add_le (entry (a ᵥ* C) S b) (entry a R (D *ᵥ b))]

end Approximate
end
#print axioms Approximate.cauchy
#print axioms Approximate.from_scores
#print axioms Approximate.to_scores

noncomputable section
open scoped Classical
open Finset
namespace Approximate
open Matrix
variable {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype K]

/-- Block summation L,W and reinsertion P,Q. The laws at the two
uniform reference inputs enter through P*e=C*v and f*Q=u*D. -/
structure Blocks (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ) where
  A : Matrix K I ℝ
  B : Matrix J L ℝ
  P : Matrix I K ℝ
  Q : Matrix L J ℝ
  e : Matrix K Unit ℝ
  f : Matrix Unit L ℝ
  u : Matrix Unit K ℝ
  v : Matrix L Unit ℝ
  first : A*N = D
  second : N*B = C
  col : A*C = e*f
  row : D*B = e*f
  insA : A*P = 1
  insB : Q*B = 1
  p : P*e = C*v
  q : f*Q = u*D
  mu : u*e = 1
  mv : f*v = 1
variable {C : Matrix I L ℝ} {D : Matrix K J ℝ} {N : Matrix I J ℝ}
theorem center (b : Blocks C D N) {S : Matrix L J ℝ} {R : Matrix I K ℝ}
    {Z : Matrix I J ℝ} (h : N = C*S + R*D + Z) :
    let X := 1-b.P*b.A
    let Y := 1-b.B*b.Q
    let G := (1-b.v*b.f)*S*Y
    let H := X*R*(1-b.e*b.u)
    N - C*b.Q - b.P*D + (C*b.v)*(b.u*D) = C*G + H*D + X*Z*Y ∧
    b.f*G = (0 : Matrix Unit J ℝ) ∧ G*b.B = (0 : Matrix L L ℝ) ∧
    b.A*H = (0 : Matrix K K ℝ) ∧ H*b.e = (0 : Matrix I Unit ℝ) ∧
    b.A*(X*Z*Y) = 0 ∧ (X*Z*Y)*b.B = 0 := by
  intro X Y G H
  have hx : b.A*X = 0 := by
    unfold X; rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,b.insA,Matrix.one_mul,sub_self]
  have hy : Y*b.B = 0 := by
    unfold Y;rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,b.insB,Matrix.mul_one,sub_self]
  have hC : X*C = C*(1-b.v*b.f) := by
    unfold X
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,b.col,← Matrix.mul_assoc,b.p,
      Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  have hD : D*Y = (1-b.e*b.u)*D := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,b.row,Matrix.mul_assoc,b.q,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have hN : X*N*Y = N-C*b.Q-b.P*D+(C*b.v)*(b.u*D) := by
    unfold X Y
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,b.first,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,Matrix.sub_mul,b.second,Matrix.mul_assoc,b.row,← Matrix.mul_assoc b.P,
      b.p,Matrix.sub_mul,Matrix.mul_assoc (C*b.v),b.q]
    abel
  have hf : b.f*(1-b.v*b.f) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,b.mv,Matrix.one_mul,sub_self]
  have he : (1-b.e*b.u)*b.e = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,b.mu,Matrix.mul_one,sub_self]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← hN,h,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,← Matrix.mul_assoc X C,
      hC,Matrix.mul_assoc X (R*D),Matrix.mul_assoc R D,hD]
    simp only [G,H,Matrix.mul_assoc]
  · simp only [G,← Matrix.mul_assoc,hf,Matrix.zero_mul]
  · simp only [G,Matrix.mul_assoc,hy,Matrix.mul_zero]
  · simp only [H,← Matrix.mul_assoc,hx,Matrix.zero_mul]
  · simp only [H,Matrix.mul_assoc,he,Matrix.mul_zero]
  · simp only [← Matrix.mul_assoc,hx,Matrix.zero_mul]
  · rw [Matrix.mul_assoc,hy,Matrix.mul_zero]
omit [Fintype J] [Fintype L] [Fintype K] in
lemma substitute (p d : I → ℝ) (hp : ∑ i, p i = 1) (hd : ∑ i, d i = 0)
    {r B : ℝ} (hr : 0 ≤ r) (low : ∀ i, r*B ≤ p i) (bound : ∀ i, |d i| ≤ B) :
    (∀ i, 0 ≤ p i + r*d i) ∧ ∑ i, (p i+r*d i) = 1 := by
  constructor
  · intro i
    linarith [low i,mul_le_mul_of_nonneg_left (neg_le_abs (d i) |>.trans (bound i)) hr]
  · rw [sum_add_distrib,← Finset.mul_sum,hp,hd,mul_zero,add_zero]
theorem signed_mass (n c d p q g k z r : ℝ) (hr : 0 ≤ r)
    (centered : n-c*q-p*d+p*q=g+k+z) :
    let s := r/(1+r)
    s*n+(1-s)*(p*q-r*(k+p*(d-q))) - s*c*q-(1-s)*(p*q+r*g) = s*z := by
  have h1 : 1+r ≠ 0 := by linarith
  dsimp
  field_simp
  linarith only [release n c d p q g k z r centered]

end Approximate
end
#print axioms Approximate.center
#print axioms Approximate.substitute
#print axioms Approximate.signed_mass

noncomputable section
open scoped Classical
open Finset
namespace Approximate

variable {I H O : Type} [Fintype I] [Fintype H] [Fintype O]
/-- The history and output spaces may include the full private view.
Each substochastic row incorporates refusal and arbitrary postprocessing. -/
def drift (T : ℕ) (s : ℝ) (z : I → ℝ) (w : ℕ → H → ℝ)
    (r : ℕ → H → I → O → ℝ) (o : O) :=
  ∑ t ∈ range T, ∑ h, ∑ i, w t h * (s * z i) * r t h i o

theorem tv (T : ℕ) {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1) (z : I → ℝ) (w : ℕ → H → ℝ)
    (r : ℕ → H → I → O → ℝ) (hw : ∀ t h, 0 ≤ w t h) (hr : ∀ t h i o, 0 ≤ r t h i o)
    (surv : ∀ t, (∑ h, w t h) ≤ (1-s)^t) (rows : ∀ t h i, (∑ o, r t h i o) ≤ 1) :
    (∑ o, |drift T s z w r o|)/2 ≤ (∑ i, |z i|)/2 := by
  let A (t : ℕ) (h : H) (i : I) (o : O) := w t h * (s * z i) * r t h i o
  let L := ∑ i, |z i|
  have nz : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hi (t : ℕ) (h : H) (i : I) :
      (∑ o, |A t h i o|) ≤ w t h * (s*|z i|) := by
    simp only [A,abs_mul,abs_of_nonneg hs,abs_of_nonneg (hr t h i _),
      abs_of_nonneg (hw t h),← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (hw t h) (by positivity)) (rows t h i)
  have ht (t : ℕ) : (∑ o, ∑ h, ∑ i, |A t h i o|) ≤ ((1-s)^t*s)*L := by
    rw [sum_comm]
    calc
      _ ≤ ∑ h, ∑ i, w t h * (s*|z i|) := by
        refine sum_le_sum fun h _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun i _ => hi t h i
      _ ≤ _ := by
        simp only [← mul_sum,← sum_mul,L,mul_assoc]
        exact mul_le_mul_of_nonneg_right (surv t) (mul_nonneg hs nz)
  have ho (o : O) : |drift T s z w r o| ≤ ∑ t ∈ range T, ∑ h, ∑ i, |A t h i o| := by
    unfold drift
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (sum_le_sum fun o _ => ho o)
  rw [sum_comm]
  apply le_trans (sum_le_sum fun t _ => ht t)
  rw [← sum_mul,survival]
  exact mul_le_of_le_one_left nz (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hl) _))
theorem rounded_loss (T : ℕ) (n : ℝ) (s : ℝ) (h : s ≤ 1) (budget : n ≤ T*s) :
    (1-s)^T ≤ Real.exp (-n) := by
  calc
    _ ≤ Real.exp (-s)^T := pow_le_pow_left₀ (sub_nonneg.mpr h)
      (by linarith [Real.add_one_le_exp (-s)]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)

end Approximate
end
#print axioms Approximate.tv
#print axioms Approximate.rounded_loss

noncomputable section
open scoped Classical
open Finset
namespace Approximate

/-- Coordinates for the Boolean families. At size n only levels 0 through n
are used. Row indicators are evaluated on arbitrary real columns. -/
structure Vector where
  star : ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ℕ → ℝ
  d : ℕ → ℝ
namespace Vector
def P (z : Vector) (i : ℕ) := z.a i + z.c i
def Q (z : Vector) (i : ℕ) := z.b i + z.d i
def L (z : Vector) (i : ℕ) := z.b i + z.c i
def T (z : Vector) (i : ℕ) := z.a i + z.b i + z.c (i+1)
def F (z : Vector) (j : ℕ) := z.star + z.c j
def mass (z : Vector) (n : ℕ) := z.star + ∑ i ∈ range (n+1), (z.P i + z.Q i)
def values (r : ℝ) : Vector :=
  ⟨1,fun i => r*2^i,fun i => r*2^i,fun i => -(r*2^i),fun i => -(r*2^i)⟩
theorem residual (n : ℕ) (r : ℝ) :
    let z := values r
    z.mass n = 1 ∧ (∀ i, z.P i = 0 ∧ z.Q i = 0 ∧ z.L i = 0 ∧ z.T i = 0) ∧
    z.F n = 1-r*2^n ∧ z.c 0 = -r := by
  simp [mass,P,Q,L,T,values,F,pow_succ,sub_eq_add_neg]
  intros
  ring
theorem bounded_column (n : ℕ) :
    let z := values ((2:ℝ)^n)⁻¹
    z.mass n = 1 ∧ z.F n = 0 ∧ z.c 0 = -((2:ℝ)^n)⁻¹ ∧
      ∀ i ≤ n, |z.a i| ≤ 1 ∧ |z.b i| ≤ 1 ∧ |z.c i| ≤ 1 ∧ |z.d i| ≤ 1 := by
  intro z
  have h := residual n ((2:ℝ)^n)⁻¹
  refine ⟨h.1, h.2.2.1.trans ?_,h.2.2.2,fun i hi => ?_⟩
  · rw [inv_mul_cancel₀ (by positivity),sub_self]
  · have h' : ((2:ℝ)^n)⁻¹ * 2^i ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact pow_le_pow_right₀ (by norm_num) hi
    simpa [z,values,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_mul,abs_inv] using h'
theorem approximate_rows (z : Vector) (n : ℕ) :
    (∑ i ∈ range (n+1), (z.P i + z.Q i)) + z.F 0 - z.P 0 +
      (∑ i ∈ range n, ((2:ℝ)^(i+1))⁻¹ * (z.T i - z.P (i+1) + z.P i - z.L i)) =
      z.mass n - ((2:ℝ)^n)⁻¹*z.a n := by
  have ht (i : ℕ) :
      ((2:ℝ)^(i+1))⁻¹ * (z.T i - z.P (i+1) + z.P i - z.L i) =
      ((2:ℝ)^i)⁻¹*z.a i - ((2:ℝ)^(i+1))⁻¹*z.a (i+1) := by
    unfold P T L
    rw [pow_succ]; field_simp; ring
  simp_rw [ht]
  rw [sum_range_sub' (fun i => ((2:ℝ)^i)⁻¹*z.a i)]
  simp only [mass,F,P,pow_zero,inv_one,one_mul]
  ring
def recoverV (z : Vector) : ℕ → ℝ
  | 0 => z.c 0
  | i+1 => z.T i - z.P i - z.L i + 2*z.recoverV i
theorem exact_rows (z : Vector) (n : ℕ) :
    (∑ i ∈ range (n+1), (z.P i + z.Q i)) + z.F n - z.recoverV n = z.mass n := by
  have h : z.recoverV n = z.c n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [recoverV,ih];unfold T P L;ring
  rw [h]
  unfold F mass
  ring
theorem injective (z : Vector) (n : ℕ) (h0 : z.c 0 = 0) (hf : z.F n = 0)
    (h : ∀ i ≤ n, z.P i = 0 ∧ z.Q i = 0 ∧ z.L i = 0) (ht : ∀ i < n, z.T i = 0) :
    z.star = 0 ∧ ∀ i ≤ n, z.a i = 0 ∧ z.b i = 0 ∧ z.c i = 0 ∧ z.d i = 0 := by
  have hc (i : ℕ) (hi : i ≤ n) : z.c i = 0 := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      obtain ⟨hp,_,hl⟩ := h i (by omega)
      have hh := ht i (by omega)
      unfold T at hh; unfold P at hp; unfold L at hl
      linarith [ih (by omega)]
  unfold F at hf
  refine ⟨by linarith [hc n le_rfl],?_⟩
  intro i hi
  obtain ⟨hp,hq,hl⟩ := h i hi
  unfold P at hp; unfold Q at hq; unfold L at hl
  exact ⟨by linarith [hc i hi],by linarith [hc i hi],hc i hi,by linarith [hc i hi]⟩
end Vector
/-- Substitution in one Boolean table cell after summing over the
signed mass-one column. -/
theorem boolean_cell (a b m : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hm0 : m=0 ∨ m=1) (h : ℝ) :
    (if a=m ∧ b=m then (1:ℝ) else 0) -
      (b*((if a=m then 1 else 0) - (if a=1 then h else 1-h)) +
        (1-a)*(if b=m then 1 else 0)) = b*(2*a-1)*h := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hm0 with rfl|rfl <;> norm_num

end Approximate
end
#print axioms Approximate.Vector.residual
#print axioms Approximate.Vector.bounded_column
#print axioms Approximate.Vector.approximate_rows
#print axioms Approximate.Vector.exact_rows
#print axioms Approximate.Vector.injective
#print axioms Approximate.boolean_cell
