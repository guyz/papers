import Fairness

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

noncomputable section
open scoped Classical
open Finset Fairness8 Fairness8.Table Fairness8.Necessity
namespace Approximate.Six

def near {E : Type} (real : ℚ) (ideal : E → ℚ) (η : ℝ) :=
  ∃ s : Draw E, Sample s ∧ |(real:ℝ) - s ideal| ≤ η
theorem limit {E : Type} {r : ℚ} {f : E → ℚ} {η b : ℝ} (h : near r f η)
    (hf : ∀ i, |(f i:ℝ)| ≤ b) : |(r:ℝ)| ≤ b+η := by
  obtain ⟨s,hs,he⟩ := h
  have ht {l : Draw E} (h : Sample l) : |(l f:ℝ)| ≤ b := by
    induction h with
    | pure i => exact hf i
    | choose w hw g _ ih =>
      push_cast
      have h0 : ∀ i, 0 ≤ (w i:ℝ) := fun i => by exact_mod_cast hw.1 i
      have hs : ∑ i, (w i:ℝ) = 1 := by exact_mod_cast hw.2
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=fun i => (w i:ℝ)*b) (fun i _ => ?_)) ?_)
      · rw [abs_mul,abs_of_nonneg (h0 i)]
        exact mul_le_mul_of_nonneg_left (ih i) (h0 i)
      · rw [←sum_mul,hs,one_mul]
    | coin r hr _ _ _ _ ih ik =>
      push_cast
      have hp : 0 < (r:ℝ) := by exact_mod_cast hr
      rw [abs_div,abs_of_pos (by positivity : 0 < 1+(r:ℝ)),div_le_iff₀ (by positivity)]
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos hp];nlinarith)
  rw [abs_le] at he ⊢
  constructor <;> linarith [(abs_le.mp (ht hs)).1,(abs_le.mp (ht hs)).2]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J) (P : Protocol I J)
structure Audits (k : Score I) (h : Score J) (δ η : ℝ) : Prop where
  correct : |(terminal P.w (P.a k) (P.b h) P.m:ℝ) - t.productMean k h| ≤ δ
  silentB : near (P.quietB (readout h)) (t.idealA (readout h)) η
  silentA : near (P.quietA (readout k)) (t.idealB (readout k)) η
  sendA : ∀ u, near (P.corruptA k u (readout h)) (t.idealA (readout h)) η
  sendB : ∀ u, near (P.corruptB h u (readout k)) (t.idealB (readout k)) η

theorem six {k : Score I} {h : Score J} {δ η b : ℝ}
    (hk : Bounded k) (a : Audits t P k h δ η)
    (ha : ∀ i, |(t.idealA (readout h) i:ℝ)| ≤ b) (hb : ∀ i, |(t.idealB (readout k) i:ℝ)| ≤ b) :
    |(t.productMean k h:ℝ)| ≤ δ+(8*P.m+1)*(b+η) := by
  let f := fun u => P.corruptA k u (readout h)
  let g := fun u => P.corruptB h u (readout k)
  let ε := max (max |f true| |f false|) (max |g true| |g false|)
  have hε : (ε:ℝ) ≤ b+η := by
    unfold ε f g
    push_cast
    exact max_le (max_le (limit (a.sendA _) ha) (limit (a.sendA _) ha))
      (max_le (limit (a.sendB _) hb) (limit (a.sendB _) hb))
  have ha' (u : Bool) : |(P.m:ℚ)*P.corruptA k u (readout h)| ≤ P.m*ε := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change |f u| ≤ ε
    unfold ε
    cases u <;> simp
  have hb' (u : Bool) : |(P.m:ℚ)*P.corruptB h u (readout k)| ≤ P.m*ε := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change |g u| ≤ ε
    unfold ε
    cases u <;> simp
  have gap := lower P.w P.m (P.a k) (P.b h) ε (P.stable k h)
    (by simpa only [P.chargeA,ite_true] using ha' true)
    (by simpa only [P.chargeA,Bool.false_eq_true,ite_false] using ha' false)
    (by simpa only [P.chargeB,ite_true] using hb' true)
    (by simpa only [P.chargeB,Bool.false_eq_true,ite_false] using hb' false)
  have start : |P.quietA (readout k)| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (fun i _ => ?_)) P.w_prob.2.le)
    rw [abs_mul,abs_of_nonneg (P.w_prob.1 _)]
    exact mul_le_of_le_one_right (P.w_prob.1 _) (hk.read _ _)
  have initial : |(terminal P.w (P.a k) (P.b h) 0:ℝ)| ≤ b+η := by
    rw [P.start,Rat.cast_mul,abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (limit a.silentB ha)
    exact_mod_cast start
  have diff : |(terminal P.w (P.a k) (P.b h) P.m:ℝ) - terminal P.w (P.a k) (P.b h) 0| ≤
      8*P.m*(ε:ℝ) := by exact_mod_cast gap
  have z := a.correct
  rw [abs_le] at initial diff z ⊢
  constructor <;> linarith only [initial,diff,z,
    mul_le_mul_of_nonneg_left hε (show 0 ≤ (P.m:ℝ) by positivity)]
end Approximate.Six
end

noncomputable section
open scoped Classical
open Finset Matrix Fairness8 Fairness8.Table
namespace Approximate.Six
def step (n : ℕ) := ((2:ℝ)^n)⁻¹
def grid (n : ℕ) (x : ℚ) := ∃ i : ℕ, i ≤ 2*2^n ∧ x = i/(2:ℚ)^n - 1
theorem quantize (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ a, grid n a ∧ |a| ≤ 1 ∧ |(a:ℝ)-x| ≤ step n := by
  let y := (x+1)*2^n
  have hl : 0 ≤ y := mul_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  let i := ⌊y⌋₊
  have he : (i:ℝ) ≤ y := Nat.floor_le hl
  have hu : (i:ℝ) ≤ 2*2^n := he.trans (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp hx).2]) (by positivity))
  refine ⟨(i:ℚ)/2^n-1,⟨i,by exact_mod_cast hu,rfl⟩,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith [show 0 ≤ (i:ℚ)/2^n by positivity],
      by linarith [(div_le_iff₀ (by positivity : (0:ℚ) < 2^n)).mpr (show (i:ℚ) ≤ 2*2^n by exact_mod_cast hu)]⟩
  · push_cast
    have h : y < i+1 := Nat.lt_floor_add_one _
    unfold y at *
    unfold step
    rw [abs_le]
    constructor <;> field_simp <;> linarith

variable {A B : Type} [Fintype A] [Fintype B]
def real (M : Matrix A B ℚ) : Matrix A B ℝ := M.map (fun z => (z:ℝ))
omit [Fintype B] in
theorem dot_error {f g w : A → ℝ} {e : ℝ} (h : ∀ i, |f i-g i| ≤ e) (hw : ∀ i, |w i| ≤ 1) :
    |(∑ i, w i*f i) - ∑ i, w i*g i| ≤ Fintype.card A*e := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=fun _ => e) (fun i _ => ?_)) ?_)
  · rw [←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans (h i)
  · simp [nsmul_eq_mul]
theorem entry_error {a a' : A → ℝ} {b b' : B → ℝ} {N : Matrix A B ℝ} {e : ℝ}
    (ha : ∀ i, |a' i-a i| ≤ e) (hb : ∀ j, |b' j-b j| ≤ e)
    (ha' : bounded 1 a) (hb' : bounded 1 b') (hn : small N 1) :
    |entry a' N b' - entry a N b| ≤ size A B*(2*e) := by
  have he (x : A → ℝ) (y : B → ℝ) :
      entry x N y = ∑ p : A × B, N p.1 p.2*(x p.1*y p.2) := by
    simp only [entry,dotProduct,mulVec,mul_sum,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,he]
  have ht (p : A × B) : |a' p.1*b' p.2-a p.1*b p.2| ≤ 2*e := by
    rw [show a' p.1*b' p.2-a p.1*b p.2=(a' p.1-a p.1)*b' p.2+a p.1*(b' p.2-b p.2) by ring,two_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hb' _)).trans (ha _))
      ((mul_le_of_le_one_left (abs_nonneg _) (ha' _)).trans (hb _))
  simpa only [Fintype.card_prod,Nat.cast_mul,size] using dot_error ht
    (w:=fun p => N p.1 p.2) (fun p => hn _ _)

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J)
lemma in_unit {f : A → ℚ} (h : ∀ i, 0 ≤ f i) (s : ∑ i, f i = 1) (i) :
    |(f i:ℝ)| ≤ 1 := by
  have hi := (single_le_sum (s:=univ) (fun j _ => h j) (mem_univ i)).trans_eq s
  exact_mod_cast (show |f i| ≤ 1 by rwa [abs_of_nonneg (h i)])

omit [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] in
theorem unitLaw : small (real t.C) 1 ∧ small (real t.D) 1 ∧ small (real t.N) 1 := by
  have hc (x y i) : 0 ≤ t.c x y i := by
    rw [←t.right];exact sum_nonneg fun _ _ => t.nonnegative _ _ _ _
  have hd (x y j) : 0 ≤ t.d x y j := by
    rw [←t.left];exact sum_nonneg fun _ _ => t.nonnegative _ _ _ _
  refine ⟨fun i y => in_unit (hc i.1 y) (t.sumC i.1 y) i.2,
    fun x j => in_unit (hd x j.1) (t.sumD x j.1) j.2,?_⟩
  intro i j
  have h := (single_le_sum (s:=univ) (fun k _ => t.nonnegative i.1 j.1 i.2 k) (mem_univ j.2)).trans_eq
    (t.right _ _ _)
  rw [show real t.N i j = (t.n i.1 j.1 i.2 j.2:ℝ) from rfl,abs_of_nonneg (by exact_mod_cast t.nonnegative _ _ _ _)]
  exact (Rat.cast_le.mpr h).trans ((le_abs_self _).trans (in_unit (hc _ _) (t.sumC _ _) _))

def val {X : Type} {I : X → Type} (k : Score I) (i : Σ x, I x) := (k i.1 i.2:ℝ)
omit [Nonempty X] [Nonempty Y] in
theorem product (k : Score I) (h : Score J) : (t.pairing k h:ℝ) = entry (val k) (real t.N) (val h) := by
  rw [←t.pairing_eq]
  simp only [entry,real,val,Matrix.map_apply,dotProduct,mulVec,Matrix.mul_apply,Fairness8.row,Fairness8.col,Matrix.of_apply,
    Rat.cast_sum,Rat.cast_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Approximate.Six
end

noncomputable section
open scoped Classical
open Finset Matrix Fairness8 Fairness8.Table
namespace Approximate.Six
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]
    (t : Table I J)
theorem unif_le (X : Type) [Fintype X] [Nonempty X] (v : ℚ) :
    |(↑(uniform X*v):ℝ)| ≤ |(v:ℝ)| := by
  rw [Rat.cast_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by
    rw [uniform,Rat.cast_inv,Rat.cast_natCast,abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α:=X)))

theorem ideal {k : Score I} {h : Score J} {a : (Σ x, I x) → ℝ} {b : (Σ y, J y) → ℝ} {e : ℝ}
    (he : 0 ≤ e) (ha : ∀ i, |val k i-a i| ≤ e) (hb : ∀ j, |val h j-b j| ≤ e) :
    let r := len (a ᵥ* real t.C)+len (real t.D *ᵥ b) +
      (Fintype.card (Σ x, I x) + (Fintype.card (Σ y,J y):ℝ))*e
    (∀ i, |(t.idealA (readout h) i:ℝ)| ≤ r) ∧ (∀ i, |(t.idealB (readout k) i:ℝ)| ≤ r) := by
  intro r
  have hn := nn (a ᵥ* real t.C)
  have hm := nn (real t.D *ᵥ b)
  have hr : 0 ≤ r := by unfold r; positivity
  constructor
  · rintro (_|x)
    · simpa [idealA,readout] using hr
    apply (unif_le Y _).trans
    have ht := dot_error hb (w:=fun j => real t.D x j) (fun j => (unitLaw t).2.1 x j)
    have hd := coord (real t.D *ᵥ b) x
    have hu : |(∑ j, real t.D x j * val h j)| ≤ r := by
      change |∑ j, real t.D x j * b j| ≤ _ at hd
      unfold r
      rw [abs_le] at ht hd ⊢
      constructor <;> linarith [show (0:ℝ) ≤ Fintype.card (Σ x, I x)*e by positivity]
    simpa [real,D,val,Fintype.sum_sigma,readout] using hu
  · rintro (_|y)
    · simpa [idealB,readout] using hr
    apply (unif_le X _).trans
    have ht := dot_error ha (w:=fun i => real t.C i y) (fun i => (unitLaw t).1 i y)
    have hd := coord (a ᵥ* real t.C) y
    change |∑ i, a i * real t.C i y| ≤ _ at hd
    simp_rw [mul_comm (a _) _] at hd
    have hu : |(∑ i, real t.C i y * val k i)| ≤ r := by
      unfold r
      rw [abs_le] at ht hd ⊢
      constructor <;> linarith [show (0:ℝ) ≤ Fintype.card (Σ y, J y)*e by positivity]
    simpa [real,C,val,Fintype.sum_sigma,readout] using hu

def dyadic {X : Type} {I : X → Type} (n : ℕ) (k : Score I) :=
  ∀ x i, grid n (k x i)
theorem stop (P : Protocol I J) {δ η : ℝ} (n : ℕ)
    (tests : ∀ k h, dyadic n k → dyadic n h → Audits t P k h δ η) :
    test (real t.C) (real t.D) (real t.N) (size X Y * (8*P.m+1))
      (size X Y * (δ+(8*P.m+1)*((Fintype.card (Σ x,I x)+(Fintype.card (Σ y,J y):ℝ))*step n+η))
      +size (Σ x,I x) (Σ y,J y)*(2*step n)) := by
  intro a b ha hb
  have hh (i) : |a i| ≤ 1 := (coord a i).trans_eq ha
  have hg (j) : |b j| ≤ 1 := (coord b j).trans_eq hb
  choose v hgv hv he using fun i => quantize n (hh i)
  choose w hgw hw hf using fun j => quantize n (hg j)
  let k : Score I := fun x i => v ⟨x,i⟩
  let h : Score J := fun y j => w ⟨y,j⟩
  have ht := tests k h (fun x i => hgv ⟨x,i⟩) (fun y j => hgw ⟨y,j⟩)
  have hu := ideal t (k:=k) (h:=h) (a:=a) (b:=b) (e:=step n) (by unfold step;positivity) he hf
  have hs := six t P (fun x i => hv ⟨x,i⟩) ht hu.1 hu.2
  have hn := entry_error (a':=val k) (b':=val h) (a:=a) (b:=b) he hf hh
    (fun j => by change |(w j:ℝ)| ≤ 1; exact_mod_cast hw j) (unitLaw t).2.2
  have eq : size X Y * |(t.productMean k h:ℝ)| = |entry (val k) (real t.N) (val h)| := by
    rw [←product,productMean,uniform,uniform,size]
    push_cast
    have hx : (Fintype.card X:ℝ) ≠ 0 := by positivity
    have hy : (Fintype.card Y:ℝ) ≠ 0 := by positivity
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card X:ℝ)⁻¹*(Fintype.card Y:ℝ)⁻¹)]
    field_simp
  have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ size X Y by unfold size; positivity)
  rw [eq] at hl
  rw [abs_le] at hn hl ⊢
  constructor <;> linarith only [hn,hl]
end Approximate.Six
end

noncomputable section
open scoped Classical
open Filter Finset
namespace Approximate
def scale (n : ℕ) := (n:ℝ)+2
theorem two (n) : 2 ≤ scale n := by simp [scale]
theorem one (n) : 1 ≤ scale n := by linarith [two n]
theorem pos (n) : 0 < scale n := by linarith [two n]
def Poly (f : ℕ → ℝ) := ∃ k : ℕ, ∀ n, 0 ≤ f n ∧ f n ≤ scale n ^ k
def Neg (f : ℕ → ℝ) := (∀ n, 0 ≤ f n) ∧
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, f n * scale n ^ k ≤ 1
variable {f g : ℕ → ℝ}
lemma Poly.nn (h : Poly f) (n) : 0 ≤ f n := (h.choose_spec n).1
theorem Poly.fixed {x : ℝ} (hx : 0 ≤ x) : Poly (fun _ => x) := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  exact ⟨k,fun n => ⟨hx,hk.le.trans ((show (k:ℝ) ≤ 2^k by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le).trans
    (pow_le_pow_left₀ (by norm_num) (two n) _))⟩⟩
theorem Poly.index : Poly fun n => n :=
  ⟨1,fun n => ⟨by positivity,by simp [scale]⟩⟩
theorem Poly.mul (h : Poly f) (t : Poly g) : Poly fun n => f n*g n := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := t
  exact ⟨a+b,fun n => ⟨mul_nonneg (ha n).1 (hb n).1,by rw [pow_add];exact mul_le_mul (ha n).2 (hb n).2 (hb n).1 ((ha n).1.trans (ha n).2)⟩⟩
theorem Poly.add (h : Poly f) (t : Poly g) : Poly fun n => f n+g n := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := t
  refine ⟨a+b+1,fun n => ⟨add_nonneg (ha n).1 (hb n).1,?_⟩⟩
  rw [pow_succ']
  apply le_trans _ (mul_le_mul_of_nonneg_right (two n) (pow_nonneg (pos n).le _))
  rw [two_mul]
  exact add_le_add ((ha n).2.trans (pow_le_pow_right₀ (one n) (by omega)))
    ((hb n).2.trans (pow_le_pow_right₀ (one n) (by omega)))
theorem Poly.mono (h : Poly f) (lo : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n) : Poly g :=
  ⟨_,fun n => ⟨lo n,(hg n).trans (h.choose_spec n).2⟩⟩
theorem Poly.sqrt (h : Poly f) : Poly (fun n => Real.sqrt (f n)) := by
  refine (h.add (Poly.fixed zero_le_one)).mono (fun n => Real.sqrt_nonneg _) ?_
  intro n
  nlinarith [h.nn n,Real.sq_sqrt (h.nn n)]

theorem Neg.add (h : Neg f) (t : Neg g) : Neg fun n => f n+g n := by
  refine ⟨fun n => add_nonneg (h.1 _) (t.1 _),fun k => ?_⟩
  filter_upwards [h.2 (k+1),t.2 (k+1)] with n hn ht
  rw [pow_succ] at hn ht
  have u := mul_le_mul_of_nonneg_left (two n) (mul_nonneg (add_nonneg (h.1 n) (t.1 n))
    (pow_nonneg (pos n).le k))
  linarith
theorem Neg.mul (h : Neg f) (t : Poly g) : Neg fun n => g n*f n := by
  obtain ⟨a,ha⟩ := t
  refine ⟨fun n => mul_nonneg (ha n).1 (h.1 n),fun k => ?_⟩
  filter_upwards [h.2 (a+k)] with n hn
  rw [pow_add] at hn
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha n).2 (h.1 n))
    (pow_nonneg (pos n).le _)).trans (by linarith)
theorem Neg.mono (h : Neg f) (lo : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n) : Neg g := by
  refine ⟨lo,fun k => ?_⟩
  filter_upwards [h.2 k] with n hn
  exact (mul_le_mul_of_nonneg_right (hg n) (pow_nonneg (pos n).le _)).trans hn
theorem Neg.step : Neg Six.step := by
  refine ⟨by intro;unfold Six.step;positivity,fun k => ?_⟩
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (show 0 < ((2:ℝ)^k)⁻¹ by positivity)),eventually_ge_atTop 2] with n hn ht
  have hh : scale n ≤ 2*n := by unfold scale;linarith [show (2:ℝ) ≤ n by exact_mod_cast ht]
  unfold Six.step
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos n).le hh k) (by positivity)).trans
  rw [mul_pow,←mul_assoc,mul_right_comm,←div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

/-- A nonuniform test can choose fresh labels at each length. -/
theorem uniform {L : ℕ → Type} [∀ n, Nonempty (L n)] (u : ∀ n, L n → ℝ)
    (hb : ∀ n, BddAbove (Set.range (u n))) (h : ∀ a : ∀ n, L n, Neg (fun n => u n (a n))) :
    ∃ e, Neg e ∧ ∀ n i, u n i ≤ e n := by
  let a := fun n => Classical.arbitrary (L n)
  refine ⟨fun n => ⨆ i, u n i,⟨fun n => (h a).1 n |>.trans (le_ciSup (hb n) _),?_⟩,
    fun n i => le_ciSup (hb n) i⟩
  intro k
  have ht (n) : ∃ i, (∃ j, 1 < u n j * scale n^k) → 1 < u n i * scale n^k := by
    by_cases he : ∃ j, 1 < u n j * scale n^k
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    · exact ⟨a n,fun g => (he g).elim⟩
  choose b hb' using ht
  filter_upwards [(h b).2 k] with n hn
  rw [←le_div_iff₀ (pow_pos (pos n) k)]
  exact ciSup_le fun i => (le_div_iff₀ (pow_pos (pos n) k)).mpr
    (le_of_not_gt fun hv => hn.not_gt (hb' n ⟨i,hv⟩))
end Approximate
end

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate

variable {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype K]
def residue (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    (S : Matrix L J ℚ) (R : Matrix I K ℚ) :=
  N-C*Six.real S-Six.real R*D

omit [Fintype I] [Fintype J] in
theorem discretize (n B : ℕ) (hb : 0 < B) {M : Matrix I J ℝ} (h : small M B) :
    ∃ A : Matrix I J ℚ, small (Six.real A) B ∧ small (Six.real A-M) (B*Six.step n) ∧
      ∀ i j, ∃ k : ℕ, k ≤ 2*2^n ∧ A i j = B*(k/(2:ℚ)^n-1) := by
  have hp : (0:ℝ) < B := by positivity
  choose a hg ha hd using fun i j => Six.quantize n (x:=M i j/B)
    (by rw [abs_div,abs_of_pos hp];exact (div_le_one hp).mpr (h i j))
  let A := Matrix.of (fun i j => (B:ℚ)*a i j)
  refine ⟨A,fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · change |(↑((B:ℚ)*a i j):ℝ)| ≤ _
    rw [Rat.cast_mul,Rat.cast_natCast,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (by exact_mod_cast ha i j)
  · change |(↑((B:ℚ)*a i j):ℝ)-M i j| ≤ _
    rw [Rat.cast_mul,Rat.cast_natCast,←mul_div_cancel₀ (M i j) hp.ne',←mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hd i j) hp.le
  · obtain ⟨k,hk,he⟩ := hg i j
    exact ⟨k,hk,by simp [A,he]⟩

omit [Fintype I] [Fintype J] in
theorem mul_small {A : Matrix I L ℝ} {B : Matrix L J ℝ} {a b : ℝ}
    (ha : small A a) (hb : small B b) :
    small (A*B) (Fintype.card L*(a*b)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=fun _ => a*b) ?_) ?_)
  · intro k _
    rw [abs_mul]
    exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
  · simp [nsmul_eq_mul]

structure feasible (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    (B : ℕ) (S : Matrix L J ℚ) (R : Matrix I K ℚ) (z : ℝ) : Prop where
  nn : 0 ≤ z
  first : small (Six.real S) B
  second : small (Six.real R) B
  third : small (residue C D N S R) z

theorem competitor (n B : ℕ) (hb : 0 < B) {p e : ℝ}
    {C : Matrix I L ℝ} {D : Matrix K J ℝ} {N : Matrix I J ℝ}
    (hc : small C 1) (hd : small D 1) (hp : 0 ≤ p) (he : 0 ≤ e)
    (lim : size I J * (2*p) ≤ B) (h : test C D N p e) :
    ∃ S R, feasible C D N B S R (size I J*e+((Fintype.card L:ℝ)+Fintype.card K)*(B*Six.step n)) ∧
      (∀ i j, ∃ k : ℕ, k ≤ 2*2^n ∧ S i j = B*(k/(2:ℚ)^n-1)) ∧
      ∀ i j, ∃ k : ℕ, k ≤ 2*2^n ∧ R i j = B*(k/(2:ℚ)^n-1) := by
  obtain ⟨S,R,Z,eq,hs,hr,hz⟩ := factor C D N hp he h
  obtain ⟨U,hu,hu',hu''⟩ := discretize n B hb (M:=S) (fun i j => (hs i j).trans lim)
  obtain ⟨V,hv,hv',hv''⟩ := discretize n B hb (M:=R) (fun i j => (hr i j).trans lim)
  refine ⟨U,V,⟨by unfold size Six.step;positivity,hu,hv,?_⟩,hu'',hv''⟩
  have h1 := mul_small hc hu'
  have h2 := mul_small hv' hd
  rw [show residue C D N U V = Z-C*(Six.real U-S)-(Six.real V-R)*D by
    rw [residue,eq,Matrix.mul_sub,Matrix.sub_mul];abel]
  intro i j
  rw [Matrix.sub_apply,Matrix.sub_apply]
  have u := h1 i j
  have v := h2 i j
  have w := hz i j
  rw [abs_le] at u v w ⊢
  constructor <;> linarith

def optimum (C : Matrix I L ℝ) (D : Matrix K J ℝ) (N : Matrix I J ℝ)
    (B : ℕ) (S : Matrix L J ℚ) (R : Matrix I K ℚ) (z : ℝ) :=
  feasible C D N B S R z ∧ ∀ S' R' z', feasible C D N B S' R' z' → z ≤ z'
end Approximate
end

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate
structure Stage where
  I : Type
  J : Type
  K : Type
  L : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fk : Fintype K]
  [fl : Fintype L]
  C : Matrix I L ℝ
  D : Matrix K J ℝ
  N : Matrix I J ℝ
  hc : small C 1
  hd : small D 1
attribute [instance] Stage.fi Stage.fj Stage.fk Stage.fl

abbrev Family := ℕ → Stage
namespace Family
variable (a : Family)
structure Dimensions : Prop where
  i : Poly (fun n => Fintype.card (a n).I)
  j : Poly (fun n => Fintype.card (a n).J)
  k : Poly (fun n => Fintype.card (a n).K)
  l : Poly (fun n => Fintype.card (a n).L)

def scores := ∃ p e, Poly p ∧ Neg e ∧ ∀ n, test (a n).C (a n).D (a n).N (p n) (e n)
def split := ∃ p e, Poly p ∧ Neg e ∧ ∀ n, approx (a n).C (a n).D (a n).N (p n) (e n)
def fit (B : ℕ → ℕ) (e : ℕ → ℝ) :=
  ∀ n, ∃ S R, feasible (a n).C (a n).D (a n).N (B n) S R (e n)
def rational := ∃ B e, Poly (fun n => B n) ∧ Neg e ∧ a.fit B e

theorem recover (dim : a.Dimensions) (hs : a.scores) :
    ∃ k : ℕ, ∃ e, Neg e ∧ a.fit (fun n => (n+2)^k) e ∧
      ∀ n S R z, optimum (a n).C (a n).D (a n).N ((n+2)^k) S R z → z ≤ e n := by
  obtain ⟨p,r,hp,hr,h⟩ := hs
  have hIJ : Poly (fun n => size (a n).I (a n).J) := dim.i.mul dim.j
  obtain ⟨k,hk⟩ := hIJ.mul ((Poly.fixed (by norm_num : (0:ℝ) ≤ 2)).mul hp)
  let B := fun n : ℕ => (n+2)^k
  have hB : Poly (fun n => B n) := ⟨k,fun n => ⟨by positivity,by simp [B,scale]⟩⟩
  let e (n : ℕ) := size (a n).I (a n).J*r n +
    ((Fintype.card (a n).L:ℝ)+Fintype.card (a n).K)*(B n*Six.step n)
  have he : Neg e := (hr.mul hIJ).add ((Neg.step.mul hB).mul (dim.l.add dim.k))
  have hf : a.fit B e := by
    intro n
    have hc : size (a n).I (a n).J * (2*p n) ≤ B n := by simpa only
      [B,scale,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using (hk n).2
    obtain ⟨S,R,hf,-⟩ := competitor n (B n) (by unfold B;positivity) (a n).hc (a n).hd
      (hp.nn n) (hr.1 n) hc (h n)
    exact ⟨S,R,hf⟩
  refine ⟨k,e,he,hf,?_⟩
  intro n S R z opt
  obtain ⟨U,V,h⟩ := hf n
  exact opt.2 U V (e n) h

theorem rational_split (dim : a.Dimensions) (hr : a.rational) : a.split := by
  obtain ⟨B,e,hb,he,h⟩ := hr
  have s := ((dim.l.mul dim.j).sqrt.add (dim.i.mul dim.k).sqrt).mul hb
  have t := he.mul (dim.i.mul dim.j).sqrt
  refine ⟨_,_,s,t,fun n => ?_⟩
  obtain ⟨U,V,hf⟩ := h n
  refine ⟨Six.real U,Six.real V,residue (a n).C (a n).D (a n).N U V,by unfold residue; abel,?_,
    frob_bound hf.nn hf.third⟩
  rw [add_mul]
  exact add_le_add (frob_bound (hb.nn n) hf.first) (frob_bound (hb.nn n) hf.second)
theorem split_scores (h : a.split) : a.scores := by
  obtain ⟨p,e,hp,he,h⟩ := h
  exact ⟨p,e,hp,he,fun n => to_scores _ _ _ (h n)⟩
theorem criterion (dim : a.Dimensions) : (a.scores ↔ a.rational) ∧ (a.scores ↔ a.split) := by
  have hr : a.scores → a.rational := by
    intro h
    obtain ⟨k,e,he,hf,-⟩ := a.recover dim h
    exact ⟨_,e,⟨k,fun n => ⟨by positivity,by simp [scale]⟩⟩,he,hf⟩
  exact ⟨⟨hr,fun h => a.split_scores (a.rational_split dim h)⟩,
    ⟨fun h => a.rational_split dim (hr h),a.split_scores⟩⟩
end Family

namespace Six
open Fairness8
structure Trial where
  X : Type
  Y : Type
  I : X → Type
  J : Y → Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fi : ∀ x, Fintype (I x)]
  [fj : ∀ y, Fintype (J y)]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  t : Table I J
  P : Protocol I J
attribute [instance] Trial.fx Trial.fy Trial.fi Trial.fj Trial.nx Trial.ny
def Trial.stage (u : Trial) : Stage where
  I := Σ x,u.I x
  J := Σ y,u.J y
  K := u.X
  L := u.Y
  C := real u.t.C
  D := real u.t.D
  N := real u.t.N
  hc := (unitLaw u.t).1
  hd := (unitLaw u.t).2.1

theorem necessary (u : ℕ → Trial) (dim : Family.Dimensions (fun n => (u n).stage))
    (slots : Poly (fun n => (u n).P.m)) {δ η : ℕ → ℝ} (hd : Neg δ) (he : Neg η)
    (audit : ∀ n k h, dyadic n k → dyadic n h → Audits (u n).t (u n).P k h (δ n) (η n)) :
    Family.scores (fun n => (u n).stage) := by
  have H := ((Poly.fixed (by norm_num : (0:ℝ) ≤ 8)).mul slots).add (Poly.fixed zero_le_one)
  have p := (dim.k.mul dim.l).mul H
  have z := (Neg.step.mul (dim.i.add dim.j)).add he
  have e := ((hd.add (z.mul H)).mul (dim.k.mul dim.l)).add
    ((Neg.step.mul (Poly.fixed (by norm_num : (0:ℝ) ≤ 2))).mul (dim.i.mul dim.j))
  exact ⟨_,_,p,e,fun n => stop (u n).t (u n).P n (audit n)⟩

end Six
end Approximate
end

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate
variable (a : Stage)
structure Frame (a : Stage) (F : ℝ) extends Blocks a.C a.D a.N where
  x : a.I → a.K
  y : a.J → a.L
  onesK : ∀ k, e k () = 1
  onesL : ∀ l, f () l = 1
  lu : ∀ k, F⁻¹ ≤ u () k ∧ u () k ≤ 1
  lv : ∀ l, F⁻¹ ≤ v l () ∧ v l () ≤ 1
  lp : ∀ i, F⁻¹ ≤ (a.C*v) i ()
  lq : ∀ j, F⁻¹ ≤ (u*a.D) () j
  cq : ∀ i j, (a.C*Q) i j = a.C i (y j) * (u*a.D) () j
  pd : ∀ i j, (P*a.D) i j = (a.C*v) i () * a.D (x i) j
  pos : ∀ i j, 0 ≤ a.C i j
  big : 1 ≤ F
  projA : small (1-P*A) 2
  projB : small (1-B*Q) 2

namespace Frame
variable {a} {F : ℝ} (b : Frame a F)
def pa (i) := (a.C*b.v) i ()
def qb (j) := (b.u*a.D) () j
def α (G : Matrix a.L a.J ℝ) (r : ℝ) (j l) :=
  b.v l () + r * (G l j/b.qb j)
def β (H : Matrix a.I a.K ℝ) (r : ℝ) (i k) :=
  b.u () k + r * (-(H i k/b.pa i + (if b.x i = k then 1 else 0) - b.u () k))
def M (G : Matrix a.L a.J ℝ) (r : ℝ) :=
  (a.C*b.v)*(b.u*a.D) + r • (a.C*G)
include b in
theorem floor : 0 < F⁻¹ := inv_pos.mpr (by linarith [b.big])
theorem alpha {G : Matrix a.L a.J ℝ} {B r : ℝ} (hr : 0 ≤ r)
    (hg : small G B) (hz : b.f*G = 0) (low : r*(B*F+2) ≤ F⁻¹) (j) :
    (∀ l, 0 ≤ b.α G r j l) ∧ (∑ l, b.α G r j l) = 1 := by
  have hq : 0 < b.qb j := b.floor.trans_le (b.lq j)
  apply substitute (fun l => b.v l ()) (fun l => G l j/b.qb j) _ _ hr
    (fun l => low.trans (b.lv l).1)
  · intro l
    rw [abs_div,abs_of_pos hq,div_eq_mul_inv]
    have hh : (b.qb j)⁻¹ ≤ F := by simpa [one_div,pa,qb] using one_div_le_one_div_of_le b.floor (b.lq j)
    exact (mul_le_mul (hg _ _) hh (by positivity) ((abs_nonneg _).trans (hg l j))).trans (by linarith)
  · simpa [Matrix.mul_apply,b.onesL] using congrArg (fun M => M () ()) b.mv
  · rw [←sum_div,show ∑ l, G l j = 0 by
      simpa [Matrix.mul_apply,b.onesL] using congrArg (fun M => M () j) hz,zero_div]

theorem beta {H : Matrix a.I a.K ℝ} {B r : ℝ} (hr : 0 ≤ r)
    (hg : small H B) (hz : H*b.e = 0) (low : r*(B*F+2) ≤ F⁻¹) (i) :
    (∀ k, 0 ≤ b.β H r i k) ∧ (∑ k, b.β H r i k) = 1 := by
  have hp : 0 < b.pa i := b.floor.trans_le (b.lp i)
  have hu : (∑ k, b.u () k) = 1 := by
    simpa [Matrix.mul_apply,b.onesK] using congrArg (fun M => M () ()) b.mu
  apply substitute (fun k => b.u () k)
    (fun k => -(H i k/b.pa i+(if b.x i=k then 1 else 0)-b.u () k)) hu _ hr
    (fun k => low.trans (b.lu k).1)
  · intro k
    have hh : (b.pa i)⁻¹ ≤ F := by simpa [one_div,pa,qb] using one_div_le_one_div_of_le b.floor (b.lp i)
    have h0 : |H i k / b.pa i| ≤ B*F := by
      rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
      exact mul_le_mul (hg _ _) hh (by positivity) ((abs_nonneg _).trans (hg i k))
    rw [abs_neg,abs_le]
    have ht := b.floor.trans_le (b.lu k).1
    split <;> constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(b.lu k).2]
  · rw [sum_neg_distrib,sum_sub_distrib,sum_add_distrib,←sum_div,hu]
    have h : ∑ k, H i k = 0 := by
      simpa [Matrix.mul_apply,b.onesK] using congrArg (fun M => M i ()) hz
    simp [h]

theorem substituteB (G : Matrix a.L a.J ℝ) (r : ℝ) (i j) :
    b.M G r i j = b.qb j * ∑ l, a.C i l * b.α G r j l := by
  have hq : b.qb j ≠ 0 := (b.floor.trans_le (b.lq j)).ne'
  rw [M,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply (M:=a.C) (N:=G)]
  simp only [Fintype.sum_unique,α,mul_add,sum_add_distrib,Matrix.mul_apply (M:=a.C) (N:=b.v),
    show (b.u*a.D) default j = b.qb j from rfl]
  simp_rw [show ∀ l, a.C i l * (r*(G l j/b.qb j)) = r*(a.C i l*G l j)/b.qb j by intro;ring]
  rw [←sum_div,←mul_sum]
  field_simp

theorem marginals {G : Matrix a.L a.J ℝ} (h : b.f*G = 0) (h' : G*b.B = 0) (r : ℝ) :
    b.A*b.M G r = b.e*(b.u*a.D) ∧ b.M G r*b.B = (a.C*b.v)*b.f := by
  unfold M
  constructor
  · rw [Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc b.A,←Matrix.mul_assoc b.A a.C b.v,
      ←Matrix.mul_assoc b.A a.C G,b.col,Matrix.mul_assoc b.e b.f b.v,b.mv,Matrix.mul_one,Matrix.mul_assoc b.e b.f,
      h,Matrix.mul_zero,smul_zero,add_zero]
  · rw [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc b.u,b.row,
      ←Matrix.mul_assoc b.u,b.mu,Matrix.one_mul,Matrix.mul_assoc a.C G,h',Matrix.mul_zero,smul_zero,add_zero]

theorem substituteA (H : Matrix a.I a.K ℝ) (r : ℝ) (i j) :
    b.pa i * (∑ k, b.β H r i k*a.D k j) =
    b.pa i*b.qb j-r*((H*a.D) i j+b.pa i*(a.D (b.x i) j-b.qb j)) := by
  have hp : b.pa i ≠ 0 := (b.floor.trans_le (b.lp i)).ne'
  have he (k) : b.β H r i k*a.D k j =
      b.u () k*a.D k j - r*((H i k*a.D k j)/b.pa i +
        (if b.x i=k then a.D k j else 0) - b.u () k*a.D k j) := by
    unfold β
    split <;> ring
  simp only [he,sum_sub_distrib,←mul_sum,sum_add_distrib,←sum_div,sum_ite_eq,mem_univ,ite_true]
  unfold qb
  rw [Matrix.mul_apply (M:=b.u),Matrix.mul_apply (M:=H)]
  field_simp
  ring
end Frame
end Approximate
end

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate
variable {a : Stage} {F : ℝ}
def charge (a : Stage) (B : ℝ) :=
  4*(size a.L a.J + size a.I a.K)*B
def delay (a : Stage) (F B : ℝ) := F*(charge a B*F+2)

theorem project {I J : Type} [Fintype I] [Fintype J] {X : Matrix I I ℝ}
    {Y : Matrix J J ℝ} {Z : Matrix I J ℝ} {z : ℝ} (hx : small X 2)
    (hy : small Y 2) (hz : small Z z) : small (X*Z*Y) (4*size I J*z) := by
  intro i j
  exact (mul_small (mul_small hx hz) hy i j).trans_eq (by unfold size;ring)

namespace Frame
variable (b : Frame a F)
def valid (r z : ℝ) :=
  let s := r/(1+r)
  ∃ (G : Matrix a.L a.J ℝ) (H : Matrix a.I a.K ℝ) (Z : Matrix a.I a.J ℝ),
    small Z z ∧ (∀ j, (∀ l, 0 ≤ b.α G r j l) ∧ ∑ l, b.α G r j l = 1) ∧
    (∀ i, (∀ k, 0 ≤ b.β H r i k) ∧ ∑ k, b.β H r i k = 1) ∧
    b.A*b.M G r = b.e*(b.u*a.D) ∧ b.M G r*b.B = (a.C*b.v)*b.f ∧
    (∀ i j, 0 ≤ b.M G r i j ∧ b.M G r i j = b.qb j * ∑ l, a.C i l * b.α G r j l) ∧
    ∀ i j, s*a.N i j+(1-s)*(b.pa i*∑ k, b.β H r i k * a.D k j) -
      s*a.C i (b.y j)*b.qb j-(1-s)*b.M G r i j = s*Z i j

theorem budget {B : ℝ} (hB : 0 ≤ B) (hF : 1 ≤ F) : 1 ≤ delay a F B := by
  have hc : 0 ≤ charge a B := by unfold charge size;positivity
  unfold delay
  exact one_le_mul_of_one_le_of_one_le hF (by nlinarith)
theorem centered {S : Matrix a.L a.J ℚ} {R : Matrix a.I a.K ℚ} {z : ℝ} {B : ℕ}
    (fit : feasible a.C a.D a.N B S R z) :
    b.valid (delay a F B)⁻¹ (4*size a.I a.J*z) := by
  let X := 1-b.P*b.A
  let Y := 1-b.B*b.Q
  let G := (1-b.v*b.f)*Six.real S*Y
  let H := X*Six.real R*(1-b.e*b.u)
  let Z := X*residue a.C a.D a.N S R*Y
  have e : a.N = a.C*Six.real S+Six.real R*a.D+residue a.C a.D a.N S R := by unfold residue;abel
  obtain ⟨h,hg,hg',_,hh,_,_⟩ := center b.toBlocks e
  have hv : small (1-b.v*b.f) 2 := by
    intro l k
    rw [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_unique]
    have hx : b.f default k = 1 := b.onesL k
    rw [hx,mul_one]
    change |(if l=k then 1 else 0) - b.v l ()| ≤ 2
    split <;> rw [abs_le] <;> constructor <;> linarith [(b.lv l).2,b.floor.trans_le (b.lv l).1]
  have hu : small (1-b.e*b.u) 2 := by
    intro l k
    rw [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_unique]
    have hx : b.e l default = 1 := b.onesK l
    rw [hx,one_mul]
    change |(if l=k then 1 else 0) - b.u () k| ≤ 2
    split <;> rw [abs_le] <;> constructor <;> linarith [(b.lu k).2,b.floor.trans_le (b.lu k).1]
  have fa : small G (charge a B) := by
    intro i j
    exact (project hv b.projB fit.first i j).trans (by unfold charge;gcongr;exact le_add_of_nonneg_right (by unfold size;positivity))
  have fb : small H (charge a B) := by
    intro i j
    exact (project b.projA hu fit.second i j).trans (by unfold charge;gcongr;exact le_add_of_nonneg_left (by unfold size;positivity))
  let r := (delay a F B)⁻¹
  have hF := b.big
  have hr : 0 ≤ r := inv_nonneg.mpr (zero_le_one.trans (budget (by positivity) hF))
  have low : r*(charge a B*F+2) ≤ F⁻¹ := by
    have hp : 0 < charge a B*F+2 := by unfold charge size;positivity
    exact le_of_eq (by unfold r delay; rw [mul_inv, mul_assoc,inv_mul_cancel₀ hp.ne',mul_one])
  have ha := b.alpha hr fa hg low
  have hm := b.marginals hg hg' r
  refine ⟨G,H,Z,project b.projA b.projB fit.third,ha,b.beta hr fb hh low,hm.1,hm.2,?_,?_⟩
  · intro i j
    refine ⟨?_,b.substituteB G r i j⟩
    rw [b.substituteB]
    exact mul_nonneg (b.floor.trans_le (b.lq j)).le
      (sum_nonneg fun l _ => mul_nonneg (b.pos _ _) ((ha j).1 l))
  · intro i j
    have he : a.N i j-a.C i (b.y j)*b.qb j-b.pa i*a.D (b.x i) j+b.pa i*b.qb j =
        (a.C*G) i j+(H*a.D) i j + Z i j := by
      have hh := congrArg (fun M => M i j) h
      change (a.N - a.C*b.Q - b.P*a.D + (a.C*b.v)*(b.u*a.D)) i j =
        (a.C*G+H*a.D+Z) i j at hh
      simp only [Matrix.add_apply,Matrix.sub_apply,b.cq,b.pd,
        Matrix.mul_apply (M:=a.C*b.v) (N:=b.u*a.D),Fintype.sum_unique] at hh
      exact hh
    rw [b.substituteA,M,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply (M:=a.C*b.v) (N:=b.u*a.D),Fintype.sum_unique]
    exact signed_mass _ _ _ _ _ _ _ _ _ hr he
end Frame
end Approximate
end

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate
namespace Family
structure Schedule (a : Family) (f : ℕ → ℝ) (b : ∀ n, Frame (a n) (f n)) where
  d : ℕ → ℕ
  r : ℕ → ℝ
  z : ℕ → ℝ
  rounds : Poly (fun n => d n)
  surplus : Neg z
  valid : ∀ n, (b n).valid (r n) (z n)
  pos : ∀ n, 0 < r n
  enough : ∀ n, n ≤ d n * (r n/(1+r n))

theorem schedule {a : Family} (dim : a.Dimensions) (h : a.scores) {f : ℕ → ℝ}
    (hf : Poly f) (b : ∀ n, Frame (a n) (f n)) : Nonempty (Schedule a f b) := by
  obtain ⟨B,e,hB,he,hfit⟩ := (a.criterion dim).1.mp h
  have hC : Poly (fun n => charge (a n) (B n)) :=
    ((Poly.fixed (by norm_num : (0:ℝ) ≤ 4)).mul ((dim.l.mul dim.j).add (dim.i.mul dim.k))).mul hB
  let t := fun n => delay (a n) (f n) (B n)
  have ht : Poly t := hf.mul ((hC.mul hf).add (Poly.fixed (by norm_num : (0:ℝ) ≤ 2)))
  have hp (n) : 0 < t n := zero_lt_one.trans_le (Frame.budget (hB.nn n) (b n).big)
  let d (n : ℕ) := ⌈(n:ℝ)*(1+t n)⌉₊
  have hd : Poly (fun n => d n) := by
    have U := Poly.fixed zero_le_one
    apply ((Poly.index.mul (U.add ht)).add U).mono (fun n => Nat.cast_nonneg _)
    exact fun n => (Nat.ceil_lt_add_one (by have := hp n; positivity : 0 ≤ (n:ℝ)*(1+t n))).le
  refine ⟨⟨d,fun n => (t n)⁻¹,_,hd,he.mul ((Poly.fixed (by norm_num : (0:ℝ) ≤ 4)).mul
    (dim.i.mul dim.j)),?_,fun n => inv_pos.mpr (hp n),?_⟩⟩
  · intro n
    obtain ⟨_,_,h⟩ := hfit n
    exact (b n).centered h
  · intro n
    have h := hp n
    have hu : (t n)⁻¹/(1+(t n)⁻¹) = 1/(1+t n) := by field_simp;ring
    rw [hu,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _

variable {a : Family} {f : ℕ → ℝ} {b : ∀ n, Frame (a n) (f n)}
namespace Schedule
variable (s : Schedule a f b)
def rate (n : ℕ) := s.r n/(1+s.r n)
def budget (n : ℕ) := (4*s.d n+6)*Six.step n + (1-s.rate n)^s.d n +
  size (a n).I (a n).J*s.z n
theorem feasible (n) : 0 ≤ s.rate n ∧ s.rate n ≤ 1 := by
  have := s.pos n
  exact ⟨by unfold rate;positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
theorem tail : Neg (fun n => (1-s.rate n)^s.d n) := by
  apply Neg.step.mono (fun n => pow_nonneg (sub_nonneg.mpr (s.feasible n).2) _)
  intro n
  apply (rounded_loss _ n _ (s.feasible n).2 (s.enough n)).trans
  rw [Real.exp_neg,Six.step]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [←mul_one (n:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
theorem negligible (dim : a.Dimensions) : Neg s.budget :=
  ((Neg.step.mul (((Poly.fixed (by norm_num : (0:ℝ) ≤ 4)).mul s.rounds).add
    (Poly.fixed (by norm_num : (0:ℝ) ≤ 6)))).add s.tail).add (s.surplus.mul (dim.i.mul dim.j))

/-- An arbitrary history-dependent continuation, including postprocessing
by the final test. Its output is a subprobability kernel. -/
structure Refusal (n : ℕ) (s : Schedule a f b) where
  H : Type
  [fin : Fintype H]
  Z : Matrix (a n).I (a n).J ℝ
  hz : small Z (s.z n)
  w : ℕ → H → ℝ
  r : ℕ → H → ((a n).I × (a n).J) → Unit → ℝ
  hw : ∀ t h, 0 ≤ w t h
  hr : ∀ t h i o, 0 ≤ r t h i o
  surv : ∀ t, (∑ h, w t h) ≤ (1-s.rate n)^t
  rows : ∀ t h i, (∑ o, r t h i o) ≤ 1
attribute [instance] Refusal.fin
variable {s}
def Refusal.gap {n : ℕ} (x : Refusal n s) :=
  drift (s.d n) (s.rate n) (fun i => x.Z i.1 i.2) x.w x.r ()
theorem Refusal.bound {n : ℕ} (x : Refusal n s) :
    |x.gap| ≤ size (a n).I (a n).J*s.z n := by
  have h := tv (s.d n) (s.feasible n).1 (s.feasible n).2
    (fun i => x.Z i.1 i.2) x.w x.r x.hw x.hr x.surv x.rows
  rw [Fintype.sum_unique,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)] at h
  exact h.trans ((sum_le_sum (s:=univ) (fun i _ => x.hz i.1 i.2)).trans_eq (by
    simp [size,nsmul_eq_mul]))

end Schedule
end Family
end Approximate
end

noncomputable section
open scoped Classical
open Finset
namespace Approximate

/-- A pair of experiments, indexed by security parameter and test.
Admissibility can restrict uniform computation and advice across lengths. -/
structure Games where
  Test : ℕ → Type
  allowed : (∀ n, Test n) → Prop
  gap : ∀ n, Test n → ℝ
  unit : ∀ n u, |gap n u| ≤ 1

def Games.secure (g : Games) :=
  ∀ d, g.allowed d → Neg (fun n => |g.gap n (d n)|)

structure Chain (g : Games) (u : ℕ → ℝ) where
  m : ℕ → ℕ
  polynomial : Poly (fun n => m n)
  value : ℕ → ℕ → ℝ
  first : ∀ n, value n 0 = u n
  test : ∀ n, Fin (m n + 1) → g.Test n
  contexts : ∀ i : ∀ n, Fin (m n+1), g.allowed (fun n => test n (i n))
  replace : ∀ n i (hi : i < m n), |value n i - value n (i+1)| ≤
    |g.gap n (test n ⟨i,by omega⟩)|

theorem Chain.loss {g : Games} {u : ℕ → ℝ} (c : Chain g u) (hg : g.secure) :
    Neg (fun n => |u n-c.value n (c.m n)|) := by
  obtain ⟨e,he,h⟩ := uniform (fun n i => |g.gap n (c.test n i)|)
    (fun n => ⟨1,by rintro _ ⟨i,rfl⟩;exact g.unit _ _⟩) (fun i => hg _ (c.contexts i))
  apply (he.mul c.polynomial).mono (fun _ => abs_nonneg _)
  intro n
  rw [←c.first,←sum_range_sub' (c.value n)]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun i hi => (c.replace n i (mem_range.mp hi)).trans (h n _))).trans_eq
    (by simp [nsmul_eq_mul])

namespace Family
variable {a : Family} {f : ℕ → ℝ} {b : ∀ n, Frame (a n) (f n)}
variable (s : Schedule a f b)

/-- The finite comparison ends with the signed refusal term, the packet and sampling
errors, and possible truncation. Simulators are fixed before choosing a test. -/
def reduces (base target : Games) :=
  ∀ d, target.allowed d → ∃ (c : Chain base (fun n => target.gap n (d n))),
    ∀ n, ∃ x : Schedule.Refusal n s,
      |c.value n (c.m n) - x.gap| ≤ (4*s.d n+6)*Six.step n + (1-s.rate n)^s.d n

theorem transfer (dim : a.Dimensions) {base target : Games} (hb : base.secure)
    (h : reduces s base target) : target.secure := by
  intro d hd
  obtain ⟨c,hc⟩ := h d hd
  apply ((c.loss hb).add (s.negligible dim)).mono (fun _ => abs_nonneg _)
  intro n
  obtain ⟨x,hx⟩ := hc n
  have he := x.bound
  have ha := abs_sub_abs_le_abs_sub (target.gap n (d n)) (c.value n (c.m n))
  have ht := abs_sub_abs_le_abs_sub (c.value n (c.m n)) x.gap
  unfold Schedule.budget
  linarith

/-- The underlying malicious implementation is an explicit premise. The same
simulator and its reductions handle every permitted auxiliary test. -/
theorem sufficient {Adv Sim : Type} {base : Games} (hb : base.secure)
    (dim : a.Dimensions) (hs : a.scores) (hf : Poly f)
    (target : Schedule a f b → Adv → Sim → Games)
    (implementation : ∀ v u, ∃ w, reduces v base (target v u w)) :
    ∃ v, ∀ u, ∃ w, (target v u w).secure := by
  obtain ⟨v⟩ := schedule dim hs hf b
  refine ⟨v,fun u => ?_⟩
  obtain ⟨w,hw⟩ := implementation v u
  exact ⟨w,transfer v dim hb hw⟩
end Family

namespace Six
variable (u : ℕ → Trial)
abbrev Label (n : ℕ) := {k : Fairness8.Score (u n).I // dyadic n k} ×
    {h : Fairness8.Score (u n).J // dyadic n h}
instance (n : ℕ) : Nonempty (Label u n) :=
  ⟨⟨fun _ _ => -1,fun _ _ => ⟨0,by omega,by simp⟩⟩,⟨fun _ _ => -1,fun _ _ => ⟨0,by omega,by simp⟩⟩⟩
theorem necessity (dim : Family.Dimensions (fun n => (u n).stage))
    (slots : Poly (fun n => (u n).P.m)) (err : ∀ n, Label u n → ℝ)
    (bounded : ∀ n l, err n l ≤ 2)
    (safe : ∀ a : ∀ n, Label u n, Neg (fun n => err n (a n)))
    (audit : ∀ n (l : Label u n), Audits (u n).t (u n).P l.1.val l.2.val (err n l) (err n l)) :
    Family.scores (fun n => (u n).stage) := by
  obtain ⟨e,he,h⟩ := uniform err (fun n => ⟨2,by rintro _ ⟨i,rfl⟩;exact bounded n i⟩) safe
  apply necessary u dim slots he he
  intro n k h' hk hh
  let l : Label u n := (⟨k,hk⟩,⟨h',hh⟩)
  have t := audit n l
  have sub {E : Type} {r : ℚ} {f : E → ℚ} (a : near r f (err n l)) :
      near r f (e n) := by
    obtain ⟨s,hs,hg⟩ := a
    exact ⟨s,hs,hg.trans (h n l)⟩
  exact ⟨t.correct.trans (h n l),sub t.silentB,sub t.silentA,fun i => sub (t.sendA i),fun i => sub (t.sendB i)⟩
end Six
end Approximate
end
#print axioms Approximate.Six.six
#print axioms Approximate.Six.quantize
#print axioms Approximate.Six.stop
#print axioms Approximate.uniform
#print axioms Approximate.Six.necessity
#print axioms Approximate.competitor
#print axioms Approximate.Family.recover
#print axioms Approximate.Family.criterion
#print axioms Approximate.Frame.centered
#print axioms Approximate.Family.schedule
#print axioms Approximate.Family.Schedule.Refusal.bound
#print axioms Approximate.Chain.loss
#print axioms Approximate.Family.transfer
#print axioms Approximate.Family.sufficient

noncomputable section
open scoped Classical
open Finset Matrix Fairness8 Fairness8.Table
namespace Approximate.Six.Trial
variable (t : Trial)
abbrev A := Σ x,t.I x
abbrev B := Σ y,t.J y
def c : Matrix t.A t.Y ℝ := real t.t.C
def d : Matrix t.X t.B ℝ := real t.t.D
def w : Matrix t.A t.B ℝ := real t.t.N
def u : Matrix Unit t.X ℝ := Matrix.of fun _ _ => (Fintype.card t.X : ℝ)⁻¹
def v : Matrix t.Y Unit ℝ := Matrix.of fun _ _ => (Fintype.card t.Y : ℝ)⁻¹
def P0 (i) := (t.c*t.v) i ()
def Q0 (j) := (t.u*t.d) () j
def left : Matrix t.X t.A ℝ := Matrix.of fun x i => if x=i.1 then 1 else 0
def right : Matrix t.B t.Y ℝ := Matrix.of fun j y => if y=j.1 then 1 else 0
def liftA : Matrix t.A t.X ℝ := Matrix.of fun i x => if x=i.1 then t.P0 i else 0
def liftB : Matrix t.Y t.B ℝ := Matrix.of fun y j => if y=j.1 then t.Q0 j else 0

theorem ca (i y) : 0 ≤ t.c i y ∧ t.c i y ≤ 1 := by
  refine ⟨?_,(le_abs_self _).trans ((unitLaw t.t).1 i y)⟩
  change 0 ≤ (t.t.c i.1 y i.2:ℝ)
  rw [←t.t.right]
  exact Rat.cast_nonneg.mpr (sum_nonneg (fun j _ => t.t.nonnegative _ _ _ _))
theorem db (x j) : 0 ≤ t.d x j ∧ t.d x j ≤ 1 := by
  refine ⟨?_,(le_abs_self _).trans ((unitLaw t.t).2.1 x j)⟩
  change 0 ≤ (t.t.d x j.1 j.2:ℝ)
  rw [←t.t.left]
  exact Rat.cast_nonneg.mpr (sum_nonneg (fun i _ => t.t.nonnegative _ _ _ _))
theorem boundP (i) : t.P0 i ≤ 1 := by
  have h := sum_le_sum (s:=univ) (fun y _ => (t.ca i y).2)
  simp at h
  simpa [P0,Matrix.mul_apply,v,←div_eq_mul_inv,sum_div] using
    (div_le_one (show (0:ℝ) < Fintype.card t.Y by positivity)).mpr h
theorem boundQ (j) : t.Q0 j ≤ 1 := by
  have h := sum_le_sum (s:=univ) (fun x _ => (t.db x j).2)
  simp at h
  simpa [Q0,Matrix.mul_apply,u,←div_eq_inv_mul,sum_div] using
    (div_le_one (show (0:ℝ) < Fintype.card t.X by positivity)).mpr h

def Floor (F : ℝ) := (Fintype.card t.X:ℝ) ≤ F ∧ (Fintype.card t.Y:ℝ) ≤ F ∧
  (∀ i, F⁻¹ ≤ t.P0 i) ∧ ∀ j, F⁻¹ ≤ t.Q0 j
theorem deterministic (hc : ∀ x y i, t.t.c x y i = 0 ∨ t.t.c x y i = 1)
    (hd : ∀ x y j, t.t.d x y j = 0 ∨ t.t.d x y j = 1) :
    t.Floor (Fintype.card t.X+(Fintype.card t.Y:ℝ)) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro i
    obtain ⟨y,hy⟩ := t.t.attC i.1 i.2
    have he : t.c i y = 1 := by
      change (t.t.c i.1 y i.2:ℝ) = 1
      exact_mod_cast (hc _ _ _).resolve_left hy.ne'
    rw [P0,Matrix.mul_apply]
    apply le_trans _ (single_le_sum (f:=fun z => t.c i z*t.v z ()) (s:=univ)
      (fun z _ => mul_nonneg (t.ca _ _).1 (by simp [v])) (mem_univ y))
    rw [he,one_mul]
    exact (inv_le_inv₀ (by positivity) (by positivity : 0 < (Fintype.card t.Y:ℝ))).mpr (by simp)
  · intro j
    obtain ⟨x,hx⟩ := t.t.attD j.1 j.2
    have he : t.d x j = 1 := by
      change (t.t.d x j.1 j.2:ℝ) = 1
      exact_mod_cast (hd _ _ _).resolve_left hx.ne'
    rw [Q0,Matrix.mul_apply]
    apply le_trans _ (single_le_sum (f:=fun z => t.u () z*t.d z j) (s:=univ)
      (fun z _ => mul_nonneg (by simp [u]) (t.db _ _).1) (mem_univ x))
    rw [he,mul_one]
    exact (inv_le_inv₀ (by positivity) (by positivity : 0 < (Fintype.card t.X:ℝ))).mpr (by simp)

def Aligned {F : ℝ} (b : Frame t.stage F) :=
  (∀ x, (∑ i : t.I x, b.pa (⟨x,i⟩ : t.A)) = 1) ∧
  (∀ y, (∑ j : t.J y, b.qb (⟨y,j⟩ : t.B)) = 1) ∧
  (∀ j : t.B, b.y j = j.1) ∧ b.A = t.left ∧ b.B = t.right ∧ b.u = t.u ∧ b.v = t.v

set_option maxHeartbeats 900000 in
theorem aligned {F : ℝ} (h : t.Floor F) : ∃ b : Frame t.stage F, t.Aligned b := by
  let e := Matrix.of (fun (_ : t.X) (_ : Unit) => (1:ℝ))
  let f := Matrix.of (fun (_ : Unit) (_ : t.Y) => (1:ℝ))
  have hc : t.left*t.c = e*f := by
    ext x y
    simp [left,c,real,C,e,f,Matrix.mul_apply,Fintype.sum_sigma,ite_mul,sum_ite_irrel,←Rat.cast_sum,t.t.sumC]
  have hd : t.d*t.right = e*f := by
    ext x y
    simp [right,d,real,D,e,f,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,sum_ite_irrel,←Rat.cast_sum,t.t.sumD]
  have hx : 1 ≤ (Fintype.card t.X:ℝ) := by exact_mod_cast Fintype.card_pos (α:=t.X)
  have hy : 1 ≤ (Fintype.card t.Y:ℝ) := by exact_mod_cast Fintype.card_pos (α:=t.Y)
  have hu : t.u*e = 1 := by ext; simp [u,e,Matrix.mul_apply,nsmul_eq_mul,Fintype.card_ne_zero]
  have hv : f*t.v = 1 := by ext; simp [v,f,Matrix.mul_apply,nsmul_eq_mul,Fintype.card_ne_zero]
  have hF := hx.trans h.1
  have h0 : 0 < F := by linarith
  have hp (x) : ∑ i, t.P0 ⟨x,i⟩ = 1 := by
    have hs : t.left*(t.c*t.v) = e := by rw [←Matrix.mul_assoc,hc,Matrix.mul_assoc,hv,Matrix.mul_one]
    have ht := congrArg (fun M => M x ()) hs
    change (t.left*(t.c*t.v)) x () = 1 at ht
    rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single x] at ht
    · simpa [left,P0] using ht
    · intro y _ h
      simp [left,Ne.symm h]
    · simp
  have hq (y) : ∑ j, t.Q0 ⟨y,j⟩ = 1 := by
    have hs : (t.u*t.d)*t.right = f := by rw [Matrix.mul_assoc,hd,←Matrix.mul_assoc,hu,Matrix.one_mul]
    have ht := congrArg (fun M => M () y) hs
    change (t.u*t.d*t.right) () y = 1 at ht
    rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single y] at ht
    · simpa [right,Q0] using ht
    · intro z _ h
      simp [right,Ne.symm h]
    · simp
  refine ⟨⟨⟨t.left,t.right,t.liftA,t.liftB,e,f,t.u,t.v,?_,?_,hc,hd,?_,?_,?_,?_,hu,hv⟩,
    Sigma.fst,Sigma.fst,fun _ => rfl,fun _ => rfl,
    fun _ => ⟨(inv_le_inv₀ h0 (by positivity : (0:ℝ) < Fintype.card t.X)).mpr h.1,inv_le_one_of_one_le₀ hx⟩,
    fun _ => ⟨(inv_le_inv₀ h0 (by positivity : (0:ℝ) < Fintype.card t.Y)).mpr h.2.1,inv_le_one_of_one_le₀ hy⟩,
    h.2.2.1,h.2.2.2,?_,?_,fun i j => (t.ca i j).1,hF,?_,?_⟩,hp,hq,fun _ => rfl,rfl,rfl,rfl,rfl⟩
  · change t.left*t.w=t.d
    ext x j
    simp [left,w,d,real,N,D,Matrix.mul_apply,Fintype.sum_sigma,ite_mul,sum_ite_irrel,←Rat.cast_sum,t.t.left]
  · change t.w*t.right=t.c
    ext i y
    simp [right,w,c,real,N,C,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,sum_ite_irrel,←Rat.cast_sum,t.t.right]
  · change t.left*t.liftA = 1
    ext x y
    simp [left,liftA,Matrix.mul_apply,Fintype.sum_sigma,ite_mul,sum_ite_irrel,Matrix.one_apply,eq_comm]
    by_cases h : x=y <;> simp [h,hp]
  · change t.liftB*t.right = 1
    ext y z
    simp [right,liftB,Matrix.mul_apply,Fintype.sum_sigma,mul_ite,sum_ite_irrel,Matrix.one_apply,eq_comm]
    by_cases h : y=z <;> simp [h,hq]
  · change t.liftA*e=t.c*t.v
    ext i u
    cases u
    simp [liftA,e,Matrix.mul_apply,P0]
  · change f*t.liftB=t.u*t.d
    ext u j
    cases u
    simp [liftB,f,Matrix.mul_apply,Q0]
  · change ∀ (i : t.A) (j : t.B), (t.c*t.liftB) i j = t.c i j.1*t.Q0 j
    intro i j
    rw [Matrix.mul_apply]
    simp [liftB,mul_ite]
  · change ∀ (i : t.A) (j : t.B), (t.liftA*t.d) i j = t.P0 i*t.d i.1 j
    intro i j
    rw [Matrix.mul_apply]
    simp [liftA,ite_mul]
  · let : DecidableEq t.A := fun x y => Classical.propDecidable (x=y)
    change small ((1:Matrix t.A t.A ℝ)-t.liftA*t.left) 2
    intro i j
    simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,liftA,left,Matrix.of_apply,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp only [mul_ite,mul_one,mul_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h.2.2.1 i,t.boundP i,inv_pos.mpr h0]
  · let : DecidableEq t.B := fun x y => Classical.propDecidable (x=y)
    change small ((1:Matrix t.B t.B ℝ)-t.right*t.liftB) 2
    intro i j
    simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,liftB,right,Matrix.of_apply,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,ite_true,one_mul]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h.2.2.2 j,t.boundQ j,inv_pos.mpr h0]
theorem frame {F : ℝ} (h : t.Floor F) : Nonempty (Frame t.stage F) :=
  (t.aligned h).nonempty

end Approximate.Six.Trial
end
#print axioms Approximate.Six.Trial.frame
#print axioms Approximate.Six.Trial.deterministic

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate
variable {I J : Type} [Fintype I] [Fintype J]
/-- A refusal rule and arbitrary terminal tests after fixing the
auxiliary input and the local strategy's private randomness.
The current observation is prepended to the previous observations. -/
structure Strategy (I J : Type) where
  send : List I → Bool
  stop : List I → J → ℝ
  bounded : ∀ h j, |stop h j| ≤ 1
  marked : ℕ → List I → J → ℝ
  last : List I → J → ℝ

namespace Strategy
variable (a : Strategy I J)
def refuse (h : List I) (i : I) (j : J) :=
  if a.send (i::h) then 0 else a.stop (i::h) j
def weight (p : I → ℝ) (h : List I) (i : I) :=
  if a.send (i::h) then p i else 0
def play (p : I → ℝ) (q : J → ℝ) (N U : Matrix I J ℝ) (s : ℝ) : ℕ → List I → ℝ
  | 0,h => ∑ j, q j * a.last h j
  | n+1,h =>
      (∑ i, ∑ j, U i j * a.refuse h i j) +
      (∑ i, ∑ j, if a.send (i::h) then s*N i j*a.marked n (i::h) j else 0) +
      (1-s) * ∑ i, a.weight p h i * play p q N U s n (i::h)

/-- Unmarked continuation has total mass at most one before
the factor 1-s. The bound is independent of the horizon. -/
theorem compare {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hh : ∑ i, p i = 1)
    (q : J → ℝ) (N : Matrix I J ℝ) {U V : Matrix I J ℝ} {s z : ℝ}
    (ht : s ≤ 1) (hz : 0 ≤ z)
    (hu : ∀ i j, |U i j - V i j| ≤ s*z) (n : ℕ) (h : List I) :
    |a.play p q N U s n h-a.play p q N V s n h| ≤ size I J*z := by
  have hl : 0 ≤ size I J*z := by unfold size;positivity
  induction n generalizing h with
  | zero => simpa [play] using hl
  | succ n ih =>
    let D := fun i => a.play p q N U s n (i::h)-a.play p q N V s n (i::h)
    have hw (i) : |a.weight p h i * D i| ≤ p i*(size I J*z) := by
      unfold weight
      split
      · rw [abs_mul,abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (ih _) (hp i)
      · simpa using mul_nonneg (hp i) hl
    have he : |∑ i, a.weight p h i * D i| ≤ size I J*z := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hw i).trans_eq ?_)
      rw [←sum_mul,hh,one_mul]
    have hu' (i j) : |(U i j-V i j)*a.refuse h i j| ≤ s*z := by
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (hu i j)
      unfold refuse
      split
      · simp
      · exact a.bounded _ _
    have hr : |∑ i, ∑ j, (U i j - V i j)*a.refuse h i j| ≤ s*(size I J*z) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hu' i j)).trans_eq ?_
      simp [size,nsmul_eq_mul];ring
    rw [play,play,add_sub_add_comm,add_sub_add_right_eq_sub,←mul_sub]
    simp_rw [←sum_sub_distrib,←sub_mul,←mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (add_le_add hr (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht))).trans_eq (by ring)
end Strategy
end Approximate
end
#print axioms Approximate.Strategy.compare

noncomputable section
open scoped Classical
open Finset Matrix
namespace Approximate.Six.Trial
/-- A single release rule for all inputs, stopping strategies and tests. -/
structure Rule (t : Trial) (s z : ℝ) where
  M : Matrix t.A t.B ℝ
  α : t.B → t.Y → ℝ
  β : t.A → t.X → ℝ
  alpha : ∀ j, (∀ y, 0 ≤ α j y) ∧ ∑ y, α j y = 1
  beta : ∀ i, (∀ x, 0 ≤ β i x) ∧ ∑ x, β i x = 1
  nn : ∀ i j, 0 ≤ M i j
  row : ∀ (i : t.A) (y : t.Y), ∑ j : t.J y, M i ⟨y,j⟩ = t.P0 i
  col : ∀ (x : t.X) (j : t.B), ∑ i : t.I x, M ⟨x,i⟩ j = t.Q0 j
  prob : ∀ x, (∑ i : t.I x, t.P0 ⟨x,i⟩) = 1
  law : ∀ y, (∑ j : t.J y, t.Q0 ⟨y,j⟩) = 1
  pos : ∀ i, 0 < t.P0 i
  pos' : ∀ j, 0 < t.Q0 j
  first : ∀ i j, |(s*t.w i j + (1-s)*(t.P0 i*∑ k, β i k*t.d k j)) -
    (s*t.c i j.1*t.Q0 j+(1-s)*M i j)| ≤ s*z
  second : ∀ i j, M i j = t.Q0 j * ∑ l, t.c i l * α j l
  upper : s ≤ 1
  bound : 0 ≤ z

variable {t : Trial} {F s z r : ℝ}
set_option maxHeartbeats 900000 in
theorem rules {b : Frame t.stage F} (a : t.Aligned b) (v : b.valid r z)
    (hs : 0 ≤ r/(1+r)) (ht : r/(1+r) ≤ 1) (hz : 0 ≤ z) : Nonempty (Rule t (r/(1+r)) z) := by
  obtain ⟨hp,hq,hy,hA,hB,hu,hv⟩ := a
  obtain ⟨G,H,Z,hZ,ha,hb,hc,hd,hm,he⟩ := v
  have pa (i : t.A) : b.pa i = t.P0 i := by unfold Frame.pa;rw [hv];rfl
  have qb (j : t.B) : b.qb j = t.Q0 j := by unfold Frame.qb;rw [hu];rfl
  let M : Matrix t.A t.B ℝ := b.M G r
  refine ⟨⟨M,b.α G r,b.β H r,ha,hb,fun i j => (hm i j).1,?_,?_,?_,?_,?_,?_,?_,?_,ht,hz⟩⟩
  · intro i y
    rw [hB] at hd
    have h : (M*t.right) i y = t.P0 i := by
      have w := congrArg (fun X => X i y) hd
      change (M*t.right) i y = ((t.stage.C*b.v)*b.f) i y at w
      refine w.trans ?_
      erw [Matrix.mul_apply,Fintype.sum_unique,b.onesL,mul_one]
      exact pa i
    rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single y] at h
    · simpa [right] using h
    · intro v _ he; simp [right,Ne.symm he]
    · simp
  · intro x j
    rw [hA] at hc
    have h : (t.left*M) x j = t.Q0 j := by
      have w := congrArg (fun X => X x j) hc
      change (t.left*M) x j = (b.e*(b.u*t.stage.D)) x j at w
      refine w.trans ?_
      erw [Matrix.mul_apply,Fintype.sum_unique,b.onesK,one_mul]
      exact qb j
    rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single x] at h
    · simpa [left] using h
    · intro v _ he; simp [left,Ne.symm he]
    · simp
  · simpa only [pa] using hp
  · simpa only [qb] using hq
  · intro i;rw [←pa];exact b.floor.trans_le (b.lp i)
  · intro j;rw [←qb];exact b.floor.trans_le (b.lq j)
  · intro i j
    have g := he i j
    rw [pa,qb,hy] at g
    rw [←sub_sub]
    exact (congrArg abs g).trans_le (by rw [abs_mul,abs_of_nonneg hs];exact mul_le_mul_of_nonneg_left (hZ i j) hs)
  · intro i j
    rw [←qb]
    exact (hm i j).2

namespace Rule
variable (u : Rule t s z) (x : t.X) (y : t.Y)
def ideal : Matrix (t.I x) (t.J y) ℝ := Matrix.of fun i j =>
  s*t.w ⟨x,i⟩ ⟨y,j⟩ + (1-s)*(t.P0 ⟨x,i⟩*∑ k, u.β ⟨x,i⟩ k*t.d k ⟨y,j⟩)
def actual : Matrix (t.I x) (t.J y) ℝ := Matrix.of fun i j =>
  s*t.c ⟨x,i⟩ y*t.Q0 ⟨y,j⟩ + (1-s)*u.M ⟨x,i⟩ ⟨y,j⟩
def run (a : Strategy (t.I x) (t.J y)) (U : Matrix (t.I x) (t.J y) ℝ) (s : ℝ) :=
  a.play (fun i => t.P0 ⟨x,i⟩) (fun j => t.Q0 ⟨y,j⟩)
    (Matrix.of fun i j => t.w ⟨x,i⟩ ⟨y,j⟩) U s
theorem alice (a : Strategy (t.I x) (t.J y)) (d : ℕ) (h : List (t.I x)) :
    |run x y a (u.ideal x y) s d h - run x y a (u.actual x y) s d h| ≤
      size t.A t.B*z := by
  apply (a.compare (fun i => (u.pos ⟨x,i⟩).le) (u.prob x) _ _ u.upper u.bound
    (U:=u.ideal x y) (V:=u.actual x y) (fun i j => u.first ⟨x,i⟩ ⟨y,j⟩) d h).trans
  have ha := Fintype.card_le_of_injective (fun i : t.I x => (⟨x,i⟩ : t.A)) (by
    intro i j h;simpa using h)
  have hb := Fintype.card_le_of_injective (fun j : t.J y => (⟨y,j⟩ : t.B)) (by
    intro i j h;simpa using h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr ha)
    (Nat.cast_le.mpr hb) (by positivity) (by positivity)) u.bound

/-- Any subsequent use of the old label and the current history has
the same value with the conditional backup as with the substitute. -/
theorem bob {V : Type} (k : (t.B → t.A → ℝ) → V) :
    k (fun j i => u.M i j/t.Q0 j) = k (fun j i => ∑ l, t.c i l * u.α j l) := by
  refine congrArg k (funext fun j => funext fun i => ?_)
  rw [u.second,mul_div_cancel_left₀ _ (u.pos' j).ne']
end Rule
end Approximate.Six.Trial
end
#print axioms Approximate.Six.Trial.rules
#print axioms Approximate.Six.Trial.Rule.alice
#print axioms Approximate.Six.Trial.Rule.bob

noncomputable section
open scoped Classical
open Finset
namespace Approximate.Six.Trial
open Family

/-- A signed acceptance difference in the release experiment. Mixtures
allow initial randomness, including the local tape and the backup. -/
inductive Result {t : Trial} {s z : ℝ} (u : Rule t s z) (d : ℕ) : ℝ → Prop
  | alice (x y) (a : Strategy (t.I x) (t.J y)) (h) :
      Result u d (Rule.run x y a (u.ideal x y) s d h - Rule.run x y a (u.actual x y) s d h)
  | bob (k : (t.B → t.A → ℝ) → ℝ) :
      Result u d (k (fun j i => u.M i j/t.Q0 j) - k (fun j i => ∑ l, t.c i l*u.α j l))
  | symm {v} : Result u d v → Result u d (-v)
  | mix {v w p : ℝ} : 0 ≤ p → p ≤ 1 → Result u d v → Result u d w → Result u d (p*v+(1-p)*w)
theorem Result.bound {t : Trial} {s z v : ℝ} {u : Rule t s z} {d} (h : Result u d v) :
    |v| ≤ size t.A t.B*z := by
  induction h with
  | alice x y a l => exact u.alice x y a d l
  | bob k =>
    rw [u.bob k,sub_self,abs_zero]
    exact mul_nonneg (by unfold size; positivity) u.bound
  | symm _ ih => simpa using ih
  | @mix v w p hp hq _ _ a b =>
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hq)]
    exact (add_le_add (mul_le_mul_of_nonneg_left a hp)
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hq))).trans_eq (by ring)

variable (u : ℕ → Trial)
abbrev stages : Family := fun n => (u n).stage
structure Release where
  d : ℕ → ℕ
  s : ℕ → ℝ
  z : ℕ → ℝ
  rule : ∀ n, Rule (u n) (s n) (z n)
  poly : Poly (fun n => d n)
  pos : ∀ n, 0 < s n
  rounds : ∀ n, n ≤ d n*s n
  error : Neg (fun n => (4*d n+6)*step n+(1-s n)^d n+size (u n).A (u n).B*z n)
theorem construct (dim : (stages u).Dimensions) (hs : (stages u).scores)
    {f} (hf : Poly f) (floor : ∀ n, (u n).Floor (f n)) : Nonempty (Release u) := by
  choose b hb using fun n => (u n).aligned (floor n)
  obtain ⟨v⟩ := Family.schedule dim hs hf b
  have hr (n) := rules (hb n) (v.valid n) (v.feasible n).1 (v.feasible n).2 (v.surplus.1 n)
  exact ⟨⟨v.d,v.rate,v.z,fun n => Classical.choice (hr n),v.rounds,
    fun n => by have := v.pos n;unfold Schedule.rate; positivity,v.enough,v.negligible dim⟩⟩

variable {u}
def Release.reduction (v : Release u) (g t : Games) :=
  ∀ d, t.allowed d → ∃ (c : Chain g (fun n => t.gap n (d n))),
    ∀ n, ∃ x, Result (v.rule n) (v.d n) x ∧
      |c.value n (c.m n) - x| ≤ (4*v.d n+6)*step n + (1-v.s n)^v.d n
theorem Release.secure {g t : Games} {v : Release u} (hg : g.secure)
    (h : v.reduction g t) : t.secure := by
  intro d hd
  obtain ⟨c,hc⟩ := h d hd
  apply ((c.loss hg).add v.error).mono (fun _ => abs_nonneg _)
  intro n
  obtain ⟨x,hx,he⟩ := hc n
  have hu := abs_sub_abs_le_abs_sub (t.gap n (d n)) (c.value n (c.m n))
  have hw := abs_sub_abs_le_abs_sub (c.value n (c.m n)) x
  linarith [hx.bound]

theorem implement {Adv Sim : Type} {g : Games} (hg : g.secure)
    (dim : (stages u).Dimensions) (hs : (stages u).scores) {f} (hf : Poly f)
    (floor : ∀ n, (u n).Floor (f n)) (target : Release u → Adv → Sim → Games)
    (realize : ∀ (v : Release u) a, ∃ w, v.reduction g (target v a w)) :
    ∃ v, ∀ a, ∃ w, (target v a w).secure := by
  obtain ⟨v⟩ := construct u dim hs hf floor
  refine ⟨v,fun a => ?_⟩
  obtain ⟨w,hw⟩ := realize v a
  exact ⟨w,Release.secure hg hw⟩
end Approximate.Six.Trial
end
#print axioms Approximate.Six.Trial.Result.bound
#print axioms Approximate.Six.Trial.construct
#print axioms Approximate.Six.Trial.Release.secure
#print axioms Approximate.Six.Trial.implement
