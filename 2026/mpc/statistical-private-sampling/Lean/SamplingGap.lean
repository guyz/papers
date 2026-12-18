import PrivateSampling

/-! Algebraic and quantitative lemmas for the nine-output example. -/
namespace SamplingGap

/-- The coefficient of the old basis vector cancels. -/
theorem split (q : ℝ) (h : 0 < q) (hb : q ≤ 1/4) :
    -2 * (q/(1-q)) + (1-q/(1-q)) * (2*q/(1-2*q)) = 0 := by
  have h₁ : 1-q ≠ 0 := by linarith
  have h₂ : 1-2*q ≠ 0 := by linarith
  field_simp
  ring

theorem masses (q : ℝ) (hb : q ≤ 1/4) :
    let p := q/(1-q)
    let r := 2*q/(1-2*q)
    let w := (1-q)^2
    w*p*(1-p) = q*(1-2*q) ∧ w*p*p = q^2 ∧
    w*(1-p)*p*(1-r) = q*(1-4*q) ∧ w*(1-p)*p*r = 2*q^2 ∧
    w*(1-p)^2 = (1-2*q)^2 := by
  have h₁ : 1-q ≠ 0 := by linarith
  have h₂ : 1-2*q ≠ 0 := by linarith
  have h₃ : 1-q*2 ≠ 0 := by linarith
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A single term of the one-coordinate potential inequality. -/
theorem charge (a b l : ℝ) (ha : 0 ≤ a) :
    a*b ≤ a*l + a*max (b-l) 0 := by
  have ht := mul_le_mul_of_nonneg_left (le_max_left (b-l) (0 : ℝ)) ha
  linarith

/-- Iterate a one-step bound for the expected product potential. -/
theorem iterate_bound (V : ℕ → ℝ) (δ : ℝ) (_hd : 0 ≤ δ)
    (h0 : V 0 = 0) (hstep : ∀ t, V (t+1) ≤ 5*V t+δ) (t : ℕ) :
    V t ≤ ((5:ℝ)^t-1)*δ/4 := by
  induction t with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ]
    linarith [hstep n]

/-- The off-axis probability minus the discrepancy that can occur at finished leaves. -/
theorem tail_bound (V : ℕ → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (h0 : V 0 = 0) (step : ∀ t, V (t+1) ≤ 5*V t+δ)
    (p : ℕ → ℝ) (off : ∀ t, 1/2 - δ ≤ p t + V t + δ) (t : ℕ) :
    1/2 - 2*δ - ((5:ℝ)^t-1)*δ/4 ≤ p t := by
  linarith [iterate_bound V δ hd h0 step t, off t]

theorem no_exact (V p : ℕ → ℝ) (h0 : V 0 = 0)
    (step : ∀ t, V (t+1) ≤ 5*V t)
    (off : ∀ t, 1/2 ≤ p t + V t)
    (stop : Filter.Tendsto p Filter.atTop (nhds 0)) : False := by
  have h := stop.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n, hn⟩ := h.exists
  have hh := iterate_bound V 0 le_rfl h0 (by simpa using step) n
  change p n < 1/2 at hn
  linarith [off n]

end SamplingGap

#print axioms SamplingGap.split
#print axioms SamplingGap.masses
#print axioms SamplingGap.charge
#print axioms SamplingGap.iterate_bound
#print axioms SamplingGap.tail_bound
#print axioms SamplingGap.no_exact

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset
abbrev X := Fin 3
abbrev Z := Fin 9
abbrev Vec := X → ℝ
def u : Vec := fun _ => 1/3
def xy (x y : ℝ) : Vec := ![(4+x)/12,(4+y)/12,(4-x-y)/12]
def t : Z → Pair X X := ![(xy (-2) 1,u), (xy (-2) 1,xy 0 1), (u,xy (-2) 1),
  (xy 1 0,xy (-2) 1),(xy 1 (-2),u),(xy 1 (-2),xy 1 0),(u,xy 1 (-2)),
  (xy 0 1,xy 1 (-2)),(xy 1 0,xy 1 0)]
def m (z : Z) : ℝ := ![12,4,4,8,8,1,6,2,15] z / 60
def G (a b : X) (z : Z) := 9*m z*(t z).1 a*(t z).2 b
set_option maxHeartbeats 4000000 in
theorem floor (a b : X) (z : Z) : 1/160 ≤ G a b z := by
  fin_cases a <;> fin_cases b <;> fin_cases z <;> norm_num [G,m,t,xy,u]
theorem uniform : IsPosProb u := by
  exact ⟨⟨fun i => by norm_num [u], by norm_num [u,Fin.sum_univ_succ]⟩,fun i => by norm_num [u]⟩
set_option maxHeartbeats 5000000 in
theorem model : Model G u u m t := by
  have h (a b : X) (z : Z) : 0 < G a b z := lt_of_lt_of_le (by norm_num) (floor a b z)
  refine ⟨uniform,uniform,fun a b => ⟨⟨fun z => (h a b z).le,?_⟩,h a b⟩,?_,?_,?_,?_⟩
  · fin_cases a <;> fin_cases b <;> norm_num [G,m,t,xy,u,Fin.sum_univ_succ]
  · have r (z : Z) : 0 < m z := by fin_cases z <;> norm_num [m]
    exact ⟨⟨fun z => (r z).le, by norm_num [m,Fin.sum_univ_succ]⟩,r⟩
  · intro z
    have r (x : X) : 0 < (t z).1 x := by fin_cases z <;> fin_cases x <;> norm_num [t,u,xy]
    exact ⟨⟨fun x => (r x).le, by fin_cases z <;> norm_num [t,u,xy,Fin.sum_univ_succ]⟩,r⟩
  · intro z
    have r (x : X) : 0 < (t z).2 x := by fin_cases z <;> fin_cases x <;> norm_num [t,u,xy]
    exact ⟨⟨fun x => (r x).le, by fin_cases z <;> norm_num [t,u,xy,Fin.sum_univ_succ]⟩,r⟩
  · intros; unfold u G; ring

abbrev I := Fin 4
abbrev Lin := Vec →ₗ[ℝ] ℝ
def linear (i : X) : Lin where
  toFun x := 12*x i - 4*wt x
  map_add' x y := by simp only [Pi.add_apply,wt_add]; ring
  map_smul' c x := by simp only [wt,Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]; ring
def g : I → Lin := ![linear 0, -linear 0, linear 1,-linear 1]
def ell : I → Lin := ![linear 0 + (5:ℝ) • linear 1,linear 1,
  linear 1 + (5:ℝ) • linear 0,linear 0]
def k : I → Lin := ![linear 1 + (5:ℝ) • linear 0,linear 0,
  linear 0 + (5:ℝ) • linear 1,linear 1]
def p (i : I) (a : Vec) := max (g i a) 0
def E (a : Vec) := ∑ i, p i a
def loss (l : Lin) (a : Vec) := max (E a - l a) 0
def bad (l : I → Lin) (a b : Vec) := ∑ i, p i a * loss (l i) b
def F (a b : Vec) := bad ell a b + bad k b a
def V (a b : Vec) := E a * E b
def D (a : Vec) := ∑ i, |a i|
def cost (a b : Vec) := 20000 * (wt a * wt b)
def off (z : Z) : ℝ := ![0,1,0,1,0,1,0,1,1] z
theorem p0 (i : I) (a : Vec) : 0 ≤ p i a := le_max_right _ _
theorem E0 (a : Vec) : 0 ≤ E a := sum_nonneg fun _ _ => p0 _ _
theorem loss0 (l : Lin) (a : Vec) : 0 ≤ loss l a := le_max_right _ _
theorem bad0 (l : I → Lin) (a b : Vec) : 0 ≤ bad l a b :=
  sum_nonneg fun i _ => mul_nonneg (p0 i a) (loss0 _ _)
theorem F0 (a b : Vec) : 0 ≤ F a b := add_nonneg (bad0 ..) (bad0 ..)
theorem V0 (a b : Vec) : 0 ≤ V a b := mul_nonneg (E0 a) (E0 b)
theorem energy (a : Vec) : E a = |linear 0 a| + |linear 1 a| := by
  simp only [E,p,g,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    LinearMap.neg_apply,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp [← add_assoc]
theorem init : V u u = 0 := by
  norm_num [V,energy,linear,wt,u,Fin.sum_univ_succ]
set_option maxHeartbeats 8000000 in
theorem marks (z : Z) : F (t z).1 (t z).2 = 0 ∧ off z ≤ V (t z).1 (t z).2 := by
  fin_cases z <;>
    norm_num [F,bad,loss,V,energy,p,g,k,ell,t,xy,linear,wt,u,off,Fin.sum_univ_succ,
      max_def,abs_of_neg,abs_of_nonneg]
end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.model
#print axioms SamplingGap.Nine.floor
#print axioms SamplingGap.Nine.marks

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

theorem E_bound (a : Vec) : E a ≤ 32 * D a := by
  have h (i : X) : |linear i a| ≤ 16*D a := by
    have hw : |wt a| ≤ D a := abs_sum_le_sum_abs _ _
    have hi : |a i| ≤ D a := single_le_sum (f := fun j => |a j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
    change |12 * a i - 4 * wt a| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  rw [energy]
  linarith [h 0,h 1]
theorem D_wt {a : Vec} (ha : ∀ i, 0 ≤ a i) : D a = wt a :=
  sum_congr rfl fun i _ => abs_of_nonneg (ha i)
def legal (l : I → Lin) := ∀ i a, |l i a| ≤ 5*E a
theorem forms : legal ell ∧ legal k := by
  constructor <;> intro i a <;> fin_cases i <;>
    simp [ell,k,energy] <;>
    first | linarith [abs_nonneg (linear 0 a),abs_nonneg (linear 1 a)]
          | rw [abs_le]; constructor <;>
            linarith [le_abs_self (linear 0 a),neg_le_abs (linear 0 a),
              le_abs_self (linear 1 a),neg_le_abs (linear 1 a)]
theorem bad_bound {l : I → Lin} (h : legal l) (a b : Vec) : bad l a b ≤ E a * (6*E b) := by
  conv_rhs => lhs; unfold E
  rw [sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (max_le ?_ ?_) (p0 i a)
  · linarith [(neg_le_abs (l i b)).trans (h i b)]
  · exact mul_nonneg (by norm_num) (E0 b)
theorem FV (a b : Vec) : F a b ≤ 12*V a b := by
  unfold F V
  linarith [bad_bound forms.1 a b,bad_bound forms.2 b a]
theorem cap (a b : Vec) : V a b ≤ 1024 * (D a * D b) := by
  have h := mul_le_mul (E_bound a) (E_bound b) (E0 b) ((E0 a).trans (E_bound a))
  unfold V
  linarith
theorem subP (i : I) (a b : Vec) : p i (a+b) ≤ p i a + p i b := by
  unfold p
  rw [map_add]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) (add_nonneg (p0 _ _) (p0 _ _))
theorem subE (a b : Vec) : E (a+b) ≤ E a + E b := by
  unfold E
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => subP i _ _
theorem subL (l : Lin) (a b : Vec) : loss l (a+b) ≤ loss l a + loss l b := by
  unfold loss
  rw [map_add]
  apply max_le _ (add_nonneg (loss0 _ _) (loss0 _ _))
  unfold loss
  linarith [subE a b,le_max_left (E a - l a) 0,le_max_left (E b - l b) 0]
theorem leftB (l : I → Lin) (a b c : Vec) : bad l (a+b) c ≤ bad l a c + bad l b c := by
  unfold bad
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (subP ..) (loss0 ..)
theorem rightB (l : I → Lin) (a b c : Vec) : bad l c (a+b) ≤ bad l c a + bad l c b := by
  unfold bad
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (subL ..) (p0 ..)
theorem leftF (a b c : Vec) : F (a+b) c ≤ F a c + F b c := by
  unfold F
  linarith [leftB ell a b c,rightB k a b c]
theorem rightF (a b c : Vec) : F c (a+b) ≤ F c a + F c b := by
  unfold F
  linarith [leftB k a b c,rightB ell a b c]
theorem homE (a : Vec) {c : ℝ} (hc : 0 ≤ c) : E (c • a) = c*E a := by
  simp only [energy,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hc,mul_add]
theorem homP (i : I) (a : Vec) {c : ℝ} (hc : 0 ≤ c) : p i (c • a) = c*p i a := by
  simp only [p,map_smul,smul_eq_mul,mul_max_of_nonneg _ _ hc,mul_zero]
theorem homL (l : Lin) (a : Vec) {c : ℝ} (hc : 0 ≤ c) : loss l (c • a) = c*loss l a := by
  simp only [loss,homE a hc,map_smul,smul_eq_mul,mul_max_of_nonneg _ _ hc,mul_zero,mul_sub]
theorem normF (a b : Vec) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    F (c • a) (d • b) = (c*d)*F a b := by
  simp only [F,bad,homL _ _ hc,homL _ _ hd,homP _ _ hc,homP _ _ hd,mul_add,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring
def bill (l : I → Lin) (a : Vec) : Lin := ∑ i, p i a • l i
theorem pay (l : I → Lin) (a b : Vec) : V a b ≤ bill l a b + bad l a b := by
  simp only [bill,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,bad,← sum_add_distrib]
  unfold V
  conv_lhs => lhs; unfold E
  rw [sum_mul]
  exact sum_le_sum fun i _ => charge _ _ _ (p0 i a)
theorem bill_le {l : I → Lin} (h : legal l) (a b : Vec) : |bill l a b| ≤ 5*V a b := by
  simp only [bill,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [show 5*V a b = (∑ i, p i a) * (5*E b) by change 5*(E a*E b) = E a*_;ring,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (p0 ..)]
  exact mul_le_mul_of_nonneg_left (h i b) (p0 ..)

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.FV
#print axioms SamplingGap.Nine.pay
#print axioms SamplingGap.Nine.bill_le

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

def H (a b : Vec) := F a b - cost a b
theorem Hn {a b : Vec} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) : H a b ≤ 0 := by
  have h := cap a b
  rw [D_wt ha,D_wt hb] at h
  unfold H cost
  linarith [FV a b,V0 a b]
variable {K : Type}
theorem part (f : Vec → ℝ) (sub : ∀ a b, f (a+b) ≤ f a + f b)
    (neg : ∀ a, (∀ i, 0 ≤ a i) → f a ≤ 0)
    (a : Vec) (S : Finset K) (d : K → Vec) (hd : ∀ i, ∑ j ∈ S, d j i ≤ a i) :
    f a ≤ ∑ j ∈ S, f (d j) := by
  classical
  have h (T : Finset K) : f (∑ j ∈ T, d j) ≤ ∑ j ∈ T, f (d j) := by
    induction T using Finset.induction_on with
    | empty => simpa using neg 0 (fun _ => le_rfl)
    | @insert j T hj ih =>
      rw [sum_insert hj,sum_insert hj]
      exact (sub ..).trans (add_le_add le_rfl ih)
  let r := a - ∑ j ∈ S, d j
  have hr : ∀ i, 0 ≤ r i := by
    intro i
    simp only [r,Pi.sub_apply,Finset.sum_apply]
    exact sub_nonneg.mpr (hd _)
  have he := sub r (∑ j ∈ S, d j)
  rw [show r + ∑ j ∈ S, d j = a from sub_add_cancel _ _] at he
  linarith [neg r hr,h S]
def Step {J : Type} (S : Finset J) (a b : Vec) (d e : J → Vec) : Prop :=
  H a b ≤ ∑ i ∈ S, H (d i) (e i) ∧
  ∑ i ∈ S, V (d i) (e i) ≤ 5*V a b + (∑ i ∈ S, H (d i) (e i)) + cost a b
theorem account {l : I → Lin} (hl : legal l) (a b : Vec) (ha : ∀ i, 0 ≤ a i)
    (S : Finset K) (d : K → Vec) (hd : ∀ i, ∑ j ∈ S, d j i ≤ b i) :
    (∑ j ∈ S, V a (d j)) ≤ 5*V a b +
      (∑ j ∈ S, (bad l a (d j) - cost a (d j))) + cost a b := by
  have h := part (fun x => -(bill l a x) - cost a x)
    (by intro x y; simp only [map_add,cost,wt_add]; exact le_of_eq (by ring))
    (by
      intro x hx
      have hc := cap a x
      rw [D_wt ha,D_wt hx] at hc
      unfold cost
      linarith [(neg_le_abs _).trans (bill_le hl a x), V0 a x]) b S d hd
  have hh : (∑ j ∈ S, V a (d j)) + (∑ j ∈ S, (-(bill l a (d j)) - cost a (d j))) ≤
      ∑ j ∈ S, (bad l a (d j) - cost a (d j)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith [pay l a (d j)]
  linarith [(le_abs_self _).trans (bill_le hl a b)]
theorem stepA (a b : Vec) (hb : ∀ i, 0 ≤ b i)
    (S : Finset K) (d : K → Vec) (hd : ∀ i, ∑ j ∈ S, d j i ≤ a i) :
    Step S a b d (fun _ => b) := by
  constructor
  · refine part (fun x => H x b) ?_ (fun _ hx => Hn hx hb) a S d hd
    intro x y
    simp only [H,cost,wt_add]
    linarith [leftF x y b]
  · have h := account forms.2 b a hb S d hd
    have hV (x : Vec) : V b x = V x b := mul_comm ..
    have hc (x : Vec) : cost b x = cost x b := by unfold cost;rw [mul_comm (wt b)]
    simp only [hV,hc] at h
    refine h.trans (add_le_add (add_le_add le_rfl (sum_le_sum ?_)) le_rfl)
    exact fun j _ => sub_le_sub (le_add_of_nonneg_left (bad0 ell (d j) b)) le_rfl
theorem stepB (a b : Vec) (ha : ∀ i, 0 ≤ a i)
    (S : Finset K) (d : K → Vec) (hd : ∀ i, ∑ j ∈ S, d j i ≤ b i) :
    Step S a b (fun _ => a) d := by
  constructor
  · refine part (fun x => H a x) ?_ (fun _ hx => Hn ha hx) b S d hd
    intro x y
    simp only [H,cost,wt_add]
    linarith [rightF x y a]
  · refine (account forms.1 a b ha S d hd).trans (add_le_add (add_le_add le_rfl (sum_le_sum ?_)) le_rfl)
    exact fun j _ => sub_le_sub (le_add_of_nonneg_right (bad0 k (d j) a)) le_rfl
variable (P : Protocol X X Z K)
theorem report_step (v : List K) :
    Step univ (P.ax u v) (P.byy u v) (P.reported u v) (fun _ => P.byy u v) := by
  refine stepA _ _ (P.byy_nn model.hv.toIsProb v) _ _ ?_
  intro i
  simp only [Protocol.reported,← mul_sum,(P.outA v i).total,mul_one,le_refl]
theorem next_step (S : Finset K) (v : List K) (h : P.stop v = false) :
    Step S (P.ax u v) (P.byy u v) (fun j => P.ax u (j::v)) (fun j => P.byy u (j::v)) := by
  rcases P.step v h with ⟨r,q⟩ | ⟨r,q⟩
  · have he (j : K) : P.byy u (j::v) = P.byy u v := by ext; simp only [Protocol.byy,q]
    simp only [he]
    refine stepA _ _ (P.byy_nn model.hv.toIsProb v) _ _ ?_
    intro i
    simp only [Protocol.ax,← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_hasSum S (fun j _ => P.nnA (j::v) i) (r i)) (uniform.nn i)
  · have he (j : K) : P.ax u (j::v) = P.ax u v := by ext; simp only [Protocol.ax,q]
    simp only [he]
    refine stepB _ _ (P.ax_nn model.hu.toIsProb v) _ _ ?_
    intro i
    simp only [Protocol.byy,← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_hasSum S (fun j _ => P.nnB (j::v) i) (r i)) (uniform.nn i)

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.report_step
#print axioms SamplingGap.Nine.next_step

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

variable {K : Type} [DecidableEq K] (P : Protocol X X Z K)
def leaf (f : Vec → Vec → ℝ) (v : List K) := ∑ z, f (P.reported u v z) (P.byy u v)
def reserve (S : Finset K) (n : ℕ) (v : List K) :=
  (∑ s ∈ P.cut S n v, leaf P H s) + cost (P.ax u v) (P.byy u v)
theorem keep (S : Finset K) (n : ℕ) (v : List K) :
    H (P.ax u v) (P.byy u v) ≤ ∑ s ∈ P.cut S n v, leaf P H s := by
  induction n generalizing v with
  | zero =>
    cases h : P.stop v with
    | false =>
      simp only [Protocol.cut,h,Bool.false_eq_true,ite_false,sum_empty]
      exact Hn (P.ax_nn uniform.toIsProb v) (P.byy_nn uniform.toIsProb v)
    | true =>
      rw [P.cut_stop S _ h,sum_singleton]
      exact (report_step P v).1
  | succ n ih =>
    cases h : P.stop v with
    | true =>
      rw [P.cut_stop S _ h,sum_singleton]
      exact (report_step P v).1
    | false =>
      rw [P.cut_succ S _ h]
      exact (next_step P S v h).1.trans (sum_le_sum fun j _ => ih _)
theorem reserve_nn (S : Finset K) (n : ℕ) (v : List K) : 0 ≤ reserve P S n v := by
  have h := keep P S n v
  unfold H at h
  unfold reserve H
  linarith [F0 (P.ax u v) (P.byy u v)]
theorem advance (S : Finset K) (n : ℕ) (v : List K) (h : P.stop v = false) :
    (∑ j ∈ S, (V (P.ax u (j::v)) (P.byy u (j::v)) + reserve P S n (j::v))) ≤
      5 * (V (P.ax u v) (P.byy u v) + reserve P S (n+1) v) := by
  have h1 := (next_step P S v h).2
  have h2 := sum_le_sum (s := S) fun j _ => keep P S n (j::v)
  have hc (w : List K) : cost (P.ax u w) (P.byy u w) =
      20000 * ∑ i : X × X, pairMass u u i * P.reach w i.1 i.2 := by
    unfold cost
    rw [← pair_sum]
    congr 1
    apply sum_congr rfl
    intros
    unfold pairMass Protocol.ax Protocol.byy Protocol.reach
    ring
  have h3 : (∑ j ∈ S, cost (P.ax u (j::v)) (P.byy u (j::v))) ≤
      cost (P.ax u v) (P.byy u v) := by
    simp only [hc,← mul_sum]
    rw [sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun i _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (P.sum_reach_le S h i.1 i.2)
        ((uniform.toIsProb.pair uniform.toIsProb).nn _)
  have h4 := reserve_nn P S (n+1) v
  simp only [reserve,P.cut_succ S n h,sum_add_distrib,H,sum_sub_distrib] at h1 h2 h4 ⊢
  linarith
theorem growth (S : Finset K) (n d : ℕ) (v : List K) :
    (∑ s ∈ P.cut S n v, leaf P V s) ≤
      5^(n+1)*(V (P.ax u v) (P.byy u v) + reserve P S (n+d) v) := by
  have stop (j : ℕ) (s : List K) (hs : P.stop s = true) :
      (∑ r ∈ P.cut S j s, leaf P V r) ≤
        5^(j+1)*(V (P.ax u s) (P.byy u s) + reserve P S (j+d) s) := by
    have nr := reserve_nn P S (j+d) s
    have hp := mul_le_mul_of_nonneg_right
      (show (5:ℝ) ≤ 5^(j+1) by exact le_self_pow₀ (by norm_num) (by omega))
      (add_nonneg (V0 (P.ax u s) (P.byy u s)) nr)
    apply le_trans _ hp
    simp only [reserve,P.cut_stop S _ hs,sum_singleton,leaf] at nr ⊢
    linarith [(report_step P s).2]
  induction n generalizing v with
  | zero =>
    cases h : P.stop v with
    | true => exact stop _ _ h
    | false =>
      simp only [Protocol.cut,h,Bool.false_eq_true,ite_false,sum_empty]
      exact mul_nonneg (by norm_num) (add_nonneg (V0 ..) (reserve_nn ..))
  | succ n ih =>
    cases h : P.stop v with
    | true => exact stop _ _ h
    | false =>
      rw [P.cut_succ S _ h,show n + 1 + d = n + d + 1 by omega,pow_succ (5:ℝ) (n+1),mul_assoc]
      refine (sum_le_sum fun j _ => ih (j::v)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (advance P S (n+d) v h) (by positivity)

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.keep
#print axioms SamplingGap.Nine.advance
#print axioms SamplingGap.Nine.growth

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

theorem marginals {a b x y : Vec} (ha : IsProb a) (hb : IsProb b) (hx : IsProb x) (hy : IsProb y) :
    D (a-x) ≤ prodGap (a,b) (x,y) ∧ D (b-y) ≤ prodGap (a,b) (x,y) := by
  simp only [prodGap,Fintype.sum_prod_type,D,Pi.sub_apply]
  constructor
  · refine sum_le_sum fun i _ => ?_
    simpa only [sum_sub_distrib,← mul_sum,hb.total,hy.total,mul_one] using
      abs_sum_le_sum_abs (fun j => a i*b j - x i*y j) univ
  · rw [sum_comm (f := fun i j => |a i * b j - x i * y j|)]
    refine sum_le_sum fun j _ => ?_
    simpa only [sum_sub_distrib,← sum_mul,ha.total,hx.total,one_mul] using
      abs_sum_le_sum_abs (fun i => a i*b j - x i*y j) univ
theorem normalized {a b : Vec} (ha : IsProb a) (hb : IsProb b) (z : Z) :
    F a b ≤ 25000 * prodGap (a,b) (t z) ∧
    off z ≤ V a b + 25000 * prodGap (a,b) (t z) := by
  let x := (t z).1
  let y := (t z).2
  have hx : IsProb x := (model.hp z).toIsProb
  have hy : IsProb y := (model.hq z).toIsProb
  have h := marginals ha hb hx hy
  have ha' : D a = 1 := (D_wt ha.nn).trans ha.total
  have hb' : D b = 1 := (D_wt hb.nn).trans hb.total
  have hx' : D x = 1 := (D_wt hx.nn).trans hx.total
  have hy' : D y = 1 := (D_wt hy.nn).trans hy.total
  have d := prodGap_nn (a,b) (t z)
  have A := cap (a-x) b
  have B := cap x (b-y)
  rw [hb',mul_one] at A
  rw [hx',one_mul] at B
  constructor
  · have l := leftF (a-x) x b
    have r := rightF (b-y) y x
    rw [sub_add_cancel] at l r
    have hz : F x y = 0 := (marks z).1
    linarith [FV (a-x) b,FV x (b-y),h.1,h.2]
  · have l := mul_le_mul_of_nonneg_right (subE (x-a) a) (E0 y)
    have r := mul_le_mul_of_nonneg_left (subE (y-b) b) (E0 a)
    rw [sub_add_cancel,add_mul] at l
    rw [sub_add_cancel,mul_add] at r
    have hD (i j : Vec) : D (i-j) = D (j-i) :=
      sum_congr rfl fun r _ => abs_sub_comm (i r) (j r)
    have C := cap (x-a) y
    have W := cap a (y-b)
    rw [hD x,hy',mul_one] at C
    rw [hD y,ha',one_mul] at W
    have hz : off z ≤ V x y := (marks z).2
    unfold V at C W hz ⊢
    linarith [h.1,h.2]
variable {K : Type} (P : Protocol X X Z K)
theorem terminal (v : List K) (z : Z) :
    F (P.reported u v z) (P.byy u v) ≤ 25000 * P.leafError u u t v z ∧
    off z * P.leafMass u u v z ≤ V (P.reported u v z) (P.byy u v) + 25000 * P.leafError u u t v z := by
  let a := P.reported u v z
  let b := P.byy u v
  have ha : ∀ i, 0 ≤ a i := P.reported_nn uniform.toIsProb v z
  have hb : ∀ i, 0 ≤ b i := P.byy_nn uniform.toIsProb v
  have h := normalized (post_prob uniform.toIsProb ha) (post_prob uniform.toIsProb hb) z
  have ea : wt a • post u a = a := funext (wt_mul_post u ha)
  have eb : wt b • post u b = b := funext (wt_mul_post u hb)
  have hf := normF (post u a) (post u b) (wt_nn ha) (wt_nn hb)
  have hv : V a b = (wt a * wt b) * V (post u a) (post u b) := by
    have A := homE (post u a) (wt_nn ha)
    have B := homE (post u b) (wt_nn hb)
    rw [ea] at A
    rw [eb] at B
    unfold V
    exact (congrArg₂ (· * ·) A B).trans (mul_mul_mul_comm ..)
  rw [ea,eb] at hf
  have he : (wt a * wt b) * prodGap (post u a,post u b) (t z) =
      P.leafError u u t v z := scaled_gap ha hb _
  have nn := mul_nonneg (wt_nn ha) (wt_nn hb)
  change F a b ≤ _ ∧ off z * (wt a * wt b) ≤ V a b + _
  rw [hf,hv,← he]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 nn,mul_le_mul_of_nonneg_left h.2 nn]

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.marginals
#print axioms SamplingGap.Nine.normalized
#print axioms SamplingGap.Nine.terminal

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

variable {K : Type} [DecidableEq K] (P : Protocol X X Z K)
def finish (S : Finset K) (n : ℕ) :=
  ∑ z, ∑ v : ↥(P.cut S n []), P.leafMass u u v.val z
def onAxis (S : Finset K) (n : ℕ) :=
  ∑ z, ∑ v : ↥(P.cut S n []), (1-off z)*P.leafMass u u v.val z
theorem axis {ε : ℝ} (h : P.Simulates G ε) (S : Finset K) (n : ℕ) :
    onAxis P S n ≤ 1/2 + 2*ε := by
  obtain ⟨U,_,hu,_,ha,_⟩ := h
  have h1 (x y : X) :
      (∑ z, ∑ v : ↥(P.cut S n []), (1-off z)*P.report x y v.val z) ≤
        (∑ z, (1-off z)*G x y z) + 2*ε := by
    refine le_trans ?_ (add_le_add le_rfl (Protocol.Error.project P (ha x y) S n))
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have ho : 0 ≤ 1-off z ∧ 1-off z ≤ 1 := by fin_cases z <;> norm_num [off]
    have hu' : ∑ v : ↥(P.cut S n []), U x z v.val ≤ 1 := by
      rw [← show (P.cut S n []).attach = univ from rfl,sum_attach]
      exact (hu x z).2.1 S n
    have hg := mul_nonneg ho.1 ((model.hg x y).nn z)
    have hg' := mul_le_of_le_one_right hg hu'
    rw [mul_sum] at hg'
    refine le_trans ?_ (add_le_add hg' le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have hw := mul_le_mul_of_nonneg_left
      (le_abs_self (P.report x y v.val z - G x y z*U x z v.val)) ho.1
    linarith only [hw,mul_le_of_le_one_left
      (abs_nonneg (P.report x y v.val z - G x y z*U x z v.val)) ho.2]
  let w := pairMass u u
  have hp : IsProb w := uniform.toIsProb.pair uniform.toIsProb
  have hg (z : Z) : ∑ i : X × X, w i * G i.1 i.2 z = m z := by
    simp only [w,pairMass,model.bayes,Fintype.sum_prod_type,← mul_sum,
      (model.hq z).total,(model.hp z).total,mul_one]
  have he : (∑ i : X × X, w i * ((∑ z, (1-off z)*G i.1 i.2 z) + 2*ε)) =
      1/2 + 2*ε := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hp.total,one_mul]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ z, (1-off z)*m z := by
        refine sum_congr rfl fun z _ => ?_
        rw [← hg z,mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by norm_num [off,m,Fin.sum_univ_succ]
  rw [← he]
  refine le_trans ?_ (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h1 i.1 i.2) (hp.nn i))
  unfold onAxis
  simp_rw [← P.leaf_mass_sum,mul_sum]
  rw [sum_comm (s := (univ : Finset (X × X)))]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold w
  ring
theorem reindex (f : Vec → Vec → ℝ) (S : Finset K) (n : ℕ) :
    ∑ v ∈ P.cut S n [], leaf P f v =
      ∑ z, ∑ v : ↥(P.cut S n []), f (P.reported u v.val z) (P.byy u v.val) := by
  unfold leaf
  rw [← sum_attach,sum_comm]
  rfl
theorem budget {ε : ℝ} (h : P.Simulates G ε) (S : Finset K) (n : ℕ) :
    reserve P S n [] ≤ 48150000*ε + 20000 * (1-finish P S n) ∧
    finish P S n ≤ 1/2 + 2*ε + (∑ v ∈ P.cut S n [], leaf P V v) + 48150000*ε := by
  have he : (∑ z, ∑ v : ↥(P.cut S n []), 25000 * P.leafError u u t v.val z) ≤ 48150000*ε := by
    simp only [← mul_sum]
    linarith [P.cut_error model (by norm_num : (0:ℝ)<1/160) floor h S n]
  constructor
  · have hc : cost (P.ax u []) (P.byy u []) = 20000 := by
      simp [cost,Protocol.ax,Protocol.byy,P.rootA,P.rootB,wt,u]

    rw [reserve,reindex,hc]
    have h1 := sum_le_sum (s := (univ : Finset Z)) fun z _ =>
      sum_le_sum (s := (univ : Finset ↥(P.cut S n []))) fun v _ => (terminal P v.val z).1
    simp only [H,cost,sum_sub_distrib,← mul_sum,finish,Protocol.leafMass] at h1 he ⊢
    linarith
  · rw [reindex]
    have h2 : finish P S n - onAxis P S n ≤
        (∑ z, ∑ v : ↥(P.cut S n []), V (P.reported u v.val z) (P.byy u v.val)) +
        (∑ z, ∑ v : ↥(P.cut S n []), 25000 * P.leafError u u t v.val z) := by
      simp only [finish,onAxis,← sum_sub_distrib,← sum_add_distrib]
      refine sum_le_sum fun z _ => sum_le_sum fun v _ => ?_
      linarith only [(terminal P v.val z).2]
    linarith [axis P h S n]

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.axis
#print axioms SamplingGap.Nine.budget

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

variable {K : Type} [DecidableEq K] (P : Protocol X X Z K)
theorem finish_mono {S R : Finset K} {n d : ℕ} (h : S ⊆ R) (hd : n ≤ d) :
    finish P S n ≤ finish P R d := by
  simp only [finish,P.cut_mass]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    ((uniform.toIsProb.pair uniform.toIsProb).nn i)
  exact sum_le_sum_of_subset_of_nonneg (P.cut_mono h hd _) fun v _ _ => P.reach_nn v _ _
theorem tail {ε : ℝ} (ht : P.Terminates) (h : P.Simulates G ε) (S : Finset K) (n : ℕ) :
    1/2 - (48150002 + 5^(n+1)*48150000)*ε ≤ 1 - finish P S n := by
  by_contra! he
  let δ := (1/2 - (48150002 + 5^(n+1)*48150000)*ε - (1 - finish P S n)) /
    (40000 * 5^(n+1))
  have hp : 0 < (5:ℝ)^(n+1) := by positivity
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨R,d,hr⟩ := ht δ hd
  have hf : 1-δ ≤ finish P R d := P.cut_mass_lower uniform.toIsProb uniform.toIsProb R d δ hr
  have h1 := hf.trans (finish_mono P (subset_union_right (s₁:=S)) (Nat.le_add_left d n))
  have h2 := finish_mono P (subset_union_left (s₂:=R) (s₁:=S)) (le_refl n)
  have h3 := (budget P h (S ∪ R) n).2
  have h4 := (budget P h (S ∪ R) (n+d)).1
  have h5 := growth P (S ∪ R) n d []
  have h0 : V (P.ax u []) (P.byy u []) = 0 := by
    have a : P.ax u [] = u := by ext; simp [Protocol.ax,P.rootA]
    have b : P.byy u [] = u := by ext; simp [Protocol.byy,P.rootB]
    rw [a,b,init]
  rw [h0,zero_add] at h5
  have hi := mul_le_mul_of_nonneg_left
    (show reserve P (S ∪ R) (n+d) [] ≤ 48150000*ε + 20000*δ by linarith) hp.le
  have hδ : δ * (40000 * 5^(n+1)) =
      1/2 - (48150002 + 5^(n+1)*48150000)*ε - (1 - finish P S n) :=
    div_mul_cancel₀ _ (by positivity)
  linarith
theorem depth_cost {ε : ℝ} (ht : P.Terminates) (h : P.Simulates G ε) (S : Finset K) (n : ℕ)
    (he : (48150002 + 5^(n+1)*48150000)*ε ≤ 1/4) :
    (n:ℝ)/4 ≤ (n:ℝ)*(1-finish P S n) := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [tail P ht h S n]) (by positivity)
theorem impossible : ¬ Perfect G := by
  rintro ⟨K,_,_,Q,hq,hs⟩
  obtain ⟨S,n,hn⟩ := hq (1/4) (by norm_num)
  have hf : 1-1/4 ≤ finish Q S n := Q.cut_mass_lower uniform.toIsProb uniform.toIsProb S n _ hn
  linarith [tail Q hq hs S n]
theorem tape_impossible : ¬ TapePerfect G := fun h => impossible (tape_perfect_iff.mp h)

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.tail
#print axioms SamplingGap.Nine.depth_cost
#print axioms SamplingGap.Nine.impossible
#print axioms SamplingGap.Nine.tape_impossible

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

def q (n : ℕ) := (1/4:ℝ)*(1/2:ℝ)^n
lemma q_step (n : ℕ) : q (n+1) = q n/2 := by unfold q;rw [pow_succ];ring
lemma q_bounds (n : ℕ) : 0 < q n ∧ q n ≤ 1/4 := by
  unfold q
  exact ⟨by positivity,mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))⟩
def odd (n : ℕ) : Bool := decide (n%2 = 1)
lemma flip (n : ℕ) : odd (n+1) = !odd n := by
  apply Bool.eq_iff_iff.mpr
  simp only [odd,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega
def block (s r : ℝ) : Fin 4 → ℝ := ![s-2*r,r,s-4*r,2*r]
def tailMass (b : Bool) (x : ℝ) : Z → ℝ :=
  let A := block (4*x/3) (16*x^2/15)
  let B := block (2*x/3) (4*x^2/15)
  let C := if b then B else A
  let D := if b then A else B
  ![C 0,C 1,C 2,C 3,D 0,D 1,D 2,D 3,0]
def exits (b : Bool) (x : ℝ) : Z → ℝ :=
  let A := block x (x^2)
  if b then ![0,0,0,0,A 0,A 1,A 2,A 3,0] else ![A 0,A 1,A 2,A 3,0,0,0,0,0]
def success (n : ℕ) := m - tailMass (odd n) (q n)
def unitMass (z : Z) (w : ℝ) : Z → ℝ := fun j => if j = z then w else 0
lemma success_zero : success 0 = unitMass 8 (1/4) := by
  ext z
  fin_cases z <;> norm_num [success,m,tailMass,odd,q,block,unitMass]
lemma recurrence (n : ℕ) : success (n+1) = exits (odd n) (q n) + success n := by
  unfold success
  rw [flip,q_step]
  funext z
  simp only [Pi.sub_apply,Pi.add_apply]
  generalize q n = x
  cases odd n <;> fin_cases z <;> norm_num [exits,block,tailMass,m] <;> ring1
lemma tail_nn (b : Bool) {x : ℝ} (h : 0 < x) (hx : x ≤ 1/4) (z : Z) : 0 ≤ tailMass b x z := by
  have h2 : x^2 ≤ x/4 := by nlinarith
  cases b <;> fin_cases z <;> norm_num [tailMass,block] <;> nlinarith
lemma exit_nn (b : Bool) {x : ℝ} (h : 0 < x) (hx : x ≤ 1/4) (z : Z) : 0 ≤ exits b x z := by
  have h2 : x^2 ≤ x/4 := by nlinarith
  cases b <;> fin_cases z <;> norm_num [exits,block] <;> nlinarith
theorem dominated (n : ℕ) (z : Z) : 0 ≤ success n z ∧ success n z ≤ m z := by
  constructor
  · induction n with
    | zero => rw [success_zero];unfold unitMass; split <;> norm_num
    | succ n ih =>
      rw [recurrence]
      exact add_nonneg (exit_nn _ (q_bounds n).1 (q_bounds n).2 _) ih
  · exact sub_le_self _ (tail_nn _ (q_bounds n).1 (q_bounds n).2 _)
def live (n : ℕ) := (1-2*q n)^2
theorem total (n : ℕ) : ∑ z, success n z = live n := by
  unfold success live
  simp only [Pi.sub_apply,sum_sub_distrib,model.hmass.total]
  cases odd n <;> norm_num [tailMass,block,Fin.sum_univ_succ] <;> ring
theorem deficit (n : ℕ) : 1-live n < (1/2:ℝ)^n := by
  have h : 4*q n = (1/2:ℝ)^n := by unfold q;ring
  unfold live
  nlinarith [sq_pos_of_pos (q_bounds n).1]
def good (n : ℕ) (a b : X) (z : Z) := 9*success n z*(t z).1 a*(t z).2 b
def residue (n : ℕ) (a b : X) (z : Z) := G a b z - good n a b z
lemma ratio (n : ℕ) (a b : X) (z : Z) :
    G a b z * (success n z / m z) = good n a b z := by
  have hn := (model.hmass.pos z).ne'
  unfold G good
  field_simp
lemma residue_nn (n : ℕ) (a b : X) (z : Z) : 0 ≤ residue n a b z := by
  unfold residue
  rw [← ratio]
  exact sub_nonneg.mpr (mul_le_of_le_one_right ((model.hg a b).nn z)
    ((div_le_one (model.hmass.pos z)).mpr (dominated n z).2))
theorem repair (n : ℕ) (a b : X) :
    ∃ r : Z → ℝ, IsProb r ∧ (∀ z, good n a b z + (∑ j, residue n a b j)*r z = G a b z) ∧
      ∑ j, residue n a b j ≤ 9*(1/2:ℝ)^n := by
  refine ⟨post m (residue n a b), post_prob model.hmass.toIsProb (residue_nn n a b),?_,?_⟩
  · intro z
    rw [show ∑ j, residue n a b j = wt (residue n a b) from rfl,wt_mul_post m (residue_nn n a b)]
    unfold residue
    ring
  · calc
      _ ≤ ∑ z, 9*(m z - success n z) := by
        refine sum_le_sum fun z _ => ?_
        have h := mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (sub_nonneg.mpr (dominated n z).2)
        have hp := (model.hp z).toIsProb
        have hq := (model.hq z).toIsProb
        unfold residue G good
        linarith only [mul_le_of_le_one_right h
          ((mul_le_of_le_one_left (hq.nn b) (hp.le_one a)).trans (hq.le_one b))]
      _ ≤ _ := by
        rw [← mul_sum,sum_sub_distrib,model.hmass.total,total]
        exact mul_le_mul_of_nonneg_left (deficit n).le (by norm_num)

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.recurrence
#print axioms SamplingGap.Nine.dominated
#print axioms SamplingGap.Nine.total
#print axioms SamplingGap.Nine.deficit
#print axioms SamplingGap.Nine.ratio
#print axioms SamplingGap.Nine.repair

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

/-- A finite binary posterior tree of depth at most d. Each edge conserves
the other marginal, and the two child masses preserve the sender's mean.
The final index records the successful masses of all nine labels. -/
inductive Splits : ℕ → ℝ → Vec → Vec → (Z → ℝ) → Prop where
  | mark {d : ℕ} (z : Z) {w : ℝ} (hw : 0 ≤ w) :
      Splits d w (t z).1 (t z).2 (unitMass z w)
  | discard {d : ℕ} {a b : Vec} {w : ℝ} (hw : 0 ≤ w) (ha : IsProb a) (hb : IsProb b) :
      Splits d w a b 0
  | alice {d : ℕ} {a b c e : Vec} {w f g : ℝ} {r s : Z → ℝ}
      (ha : IsProb a) (hw : f+g=w) (he : ∀ i, f*c i + g*e i = w*a i)
      (left : Splits d f c b r) (right : Splits d g e b s) :
      Splits (d+1) w a b (r+s)
  | bob {d : ℕ} {a b c e : Vec} {w f g : ℝ} {r s : Z → ℝ}
      (hb : IsProb b) (hw : f+g=w) (he : ∀ i, f*c i + g*e i = w*b i)
      (left : Splits d f a c r) (right : Splits d g a e s) :
      Splits (d+1) w a b (r+s)
def ray (b : Bool) (r : ℝ) := if b then xy 0 r else xy r 0
def anchor (b : Bool) (x : ℝ) := ray b (2*x/(1-2*x))
lemma ray_prob (b : Bool) {r : ℝ} (hl : -1 ≤ r) (hu : r ≤ 1) : IsProb (ray b r) := by
  constructor
  · intro i
    cases b <;> fin_cases i <;> norm_num [ray,xy] <;> linarith
  · cases b <;> norm_num [ray,xy,Fin.sum_univ_succ] <;> ring
lemma ac_prob (b : Bool) {x : ℝ} (hl : 0 < x) (hu : x ≤ 1/4) : IsProb (anchor b x) := by
  have h : 0 < 1-2*x := by linarith
  exact ray_prob b ((le_div_iff₀ h).mpr (by linarith)) ((div_le_iff₀ h).mpr (by linarith))
set_option maxHeartbeats 2000000 in
lemma stage (b : Bool) (x : ℝ) (hl : 0 < x) (hu : x ≤ 1/4) {d : ℕ} {r : Z → ℝ}
    (rest : Splits (d+1) ((1-2*x)^2) (anchor b x) (anchor b x) r) :
    Splits (d+3) ((1-2*(x/2))^2) (anchor (!b) (x/2)) (anchor (!b) (x/2)) (exits b x+r) := by
  have hp := ac_prob b hl hu
  have hq := ac_prob (!b) (show 0 < x/2 by linarith) (by linarith)
  have h0 : 1-x*2 ≠ 0 := by linarith
  have h1 : 1-2*x ≠ 0 := by linarith
  have h2 : 1-x ≠ 0 := by linarith
  have h3 : 0 ≤ x*(1-4*x) := mul_nonneg hl.le (by linarith)
  have h4 : 0 ≤ x*(1-2*x) := mul_nonneg hl.le (by linarith)
  let j : Fin 4 → Z := if b then ![4,5,6,7] else ![0,1,2,3]
  have e : exits b x+r =
      (unitMass (j 0) (x*(1-2*x)) + unitMass (j 1) (x^2)) +
      ((unitMass (j 2) (x*(1-4*x)) + unitMass (j 3) (2*x^2)) + r) := by
    funext z
    cases b <;> fin_cases z <;> norm_num [unitMass,exits,block,j] <;> ring1
  rw [e]
  refine Splits.alice (f:=x*(1-x)) (g:=(1-x)*(1-2*x)) (c:=(t (j 0)).1) (e:=anchor b x)
    hq (by ring) ?_ (Splits.bob (e:=(t (j 1)).2) (g:=x^2) hq (by ring) ?_ (Splits.mark (j 0) h4) ?_)
      (Splits.bob (c:=(t (j 2)).2) (f:=x*(1-2*x)) hq (by ring) ?_
        (Splits.alice (e:=(t (j 3)).1) (g:=2*x^2) hp (by ring) ?_ (Splits.mark (j 2) h3) ?_) rest)
  all_goals
    first
    | have he : (t (j 0)).1 = (t (j 1)).1 := by cases b <;> rfl
      rw [he]
      exact Splits.mark _ (sq_nonneg _)
    | have he : (t (j 2)).2 = (t (j 3)).2 := by cases b <;> rfl
      rw [he]
      exact Splits.mark _ (by positivity)
    | intro i
      cases b <;> fin_cases i <;>
        norm_num [anchor,ray,xy,u,t,j,show 2*(x/2)=x by ring] <;> field_simp <;> ring

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.stage

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

theorem stages (n : ℕ) : Splits (2*n+1) (live n) (anchor (odd n) (q n))
    (anchor (odd n) (q n)) (success n) := by
  induction n with
  | zero =>
    have h : anchor (odd 0) (q 0) = xy 1 0 := by norm_num [anchor,odd,q,ray]
    have hw : live 0 = 1/4 := by norm_num [live,q]
    rw [success_zero,h,hw]
    exact Splits.mark 8 (by norm_num)
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+3 by omega,recurrence,live,flip,q_step]
    exact stage _ _ (q_bounds n).1 (q_bounds n).2 ih
lemma initial (b : Bool) (x : ℝ) (hl : 0 < x) (hu : x ≤ 1/4) {d : ℕ} {r : Z → ℝ}
    (tree : Splits d ((1-2*x)^2) (anchor b x) (anchor b x) r) :
    Splits (d+2) 1 u u r := by
  have h1 : 1-2*x ≠ 0 := by linarith
  have h2 : 1-x*2 ≠ 0 := by linarith
  have hn := ray_prob b (r := -1) le_rfl (by norm_num)
  have hp := uniform.toIsProb
  have he : ∀ i, 2*x*ray b (-1) i + (1-2*x)*anchor b x i = u i := by
    intro i
    cases b <;> fin_cases i <;> norm_num [anchor,ray,xy,u] <;> field_simp <;> ring
  have hq := ac_prob b hl hu
  rw [← zero_add r,← zero_add (0+r)]
  refine Splits.alice (f:=2*x) (g:=1-2*x) hp (by ring) (by simpa using he)
    (Splits.discard (by linarith) hn hp) (Splits.bob (f:=2*x*(1-2*x))
      hp (by ring) ?_ (Splits.discard (by nlinarith) hq hn) tree)
  intro i
  linarith only [congrArg (fun z => (1-2*x)*z) (he i)]
theorem construction (n : ℕ) : Splits (2*n+3) 1 u u (success n) :=
  initial (odd n) (q n) (q_bounds n).1 (q_bounds n).2 (stages n)
/-- Realizing one edge on an actual input. Its contribution is the
child mass times the child's posterior. -/
theorem implement {a c e : Vec} (ha : IsPosProb a) (hc : IsProb c) (he : IsProb e)
    {w f g : ℝ} (hw : 0 < w) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hm : ∀ i, f*c i + g*e i = w*a i) :
    ∃ p : Vec, ∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ w*a i*p i = f*c i ∧ w*a i*(1-p i) = g*e i := by
  refine ⟨fun i => f*c i/(w*a i), fun i => ?_⟩
  have h := mul_pos hw (ha.pos i)
  have h1 := mul_div_cancel₀ (f*c i) h.ne'
  refine ⟨div_nonneg (mul_nonneg hf (hc.nn i)) h.le, (div_le_one h).mpr ?_,h1,?_⟩
  · linarith [hm i,mul_nonneg hg (he.nn i)]
  · rw [mul_sub,mul_one,h1]
    linarith [hm i]
theorem matching (n : ℕ) (a b : X) (z : Z) {J : Type} [Fintype J] (mass : J → ℝ)
    (tot : ∑ i, mass i = success n z) :
    (∑ i, mass i / m z) ≤ 1 ∧ ∀ i,
    G a b z * (mass i / m z) = 9*mass i*(t z).1 a*(t z).2 b := by
  rw [← sum_div,tot]
  refine ⟨(div_le_one (model.hmass.pos z)).mpr (dominated n z).2, fun i => ?_⟩
  have hn := (model.hmass.pos z).ne'
  unfold G
  field_simp
theorem arbitrarily_small {ε : ℝ} (h : 0 < ε) :
    ∃ n, Splits (2*n+3) 1 u u (success n) ∧ ∀ a b, ∃ r : Z → ℝ, IsProb r ∧
      (∀ z, good n a b z + (∑ j, residue n a b j)*r z = G a b z) ∧
      ∑ j, residue n a b j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/9 by positivity) (show (1/2:ℝ)<1 by norm_num)
  refine ⟨n,construction n,fun a b => ?_⟩
  obtain ⟨r,hr,hs,hb⟩ := repair n a b
  exact ⟨r,hr,hs,by linarith⟩

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.construction
#print axioms SamplingGap.Nine.implement
#print axioms SamplingGap.Nine.matching
#print axioms SamplingGap.Nine.arbitrarily_small

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

/-- Binary protocol. A tip has a public output and its successful prior
mass. At a fork, true designates Alice, and false designates Bob. -/
inductive Plan where
  | tip (j : Z) (w : ℝ) (hw : 0 ≤ w)
  | fork (i : Bool) (p : Vec) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (l r : Plan)

namespace Plan
def depth : Plan → ℕ
  | tip .. => 0
  | fork _ _ _ l r => max l.depth r.depth + 1
def mass : Plan → Z → ℝ
  | tip j w _ => unitMass j w
  | fork _ _ _ l r => l.mass + r.mass
def out (x y : X) (z : Z) : Plan → ℝ
  | tip j _ _ => if z = j then 1 else 0
  | fork i p _ l r =>
    p (if i then x else y)*out x y z l + (1-p (if i then x else y))*out x y z r
def covers (x y : X) : Plan → ℝ → Prop
  | tip j w _, a => 9*w*(t j).1 x*(t j).2 y ≤ a
  | fork i p _ l r, a =>
    covers x y l (a*p (if i then x else y)) ∧ covers x y r (a*(1-p (if i then x else y)))

theorem coin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a/(a+b) ∧ a/(a+b) ≤ 1 ∧
    (a+b)*(a/(a+b)) = a ∧ (a+b)*(1-a/(a+b)) = b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1,h2]
  · exact ⟨div_nonneg ha h.le,(div_le_one h).mpr (by linarith),mul_div_cancel₀ a h.ne',
      by rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']; ring⟩

def Empty (D : Plan) := D.mass = 0 ∧ ∀ x y a, 0 ≤ a → D.covers x y a

theorem empty_tip (j : Z) : (tip j 0 le_rfl).Empty := by
  simp [Empty,mass,covers,unitMass,funext_iff]

theorem empty_fork {l r : Plan} (hl : l.Empty) (hr : r.Empty) (i : Bool) (p : Vec)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) : (fork i p hp l r).Empty := by
  refine ⟨by simp [mass,hl.1,hr.1],fun x y a ha => ?_⟩
  exact ⟨hl.2 _ _ _ (mul_nonneg ha (hp _).1),hr.2 _ _ _ (mul_nonneg ha (sub_nonneg.mpr (hp _).2))⟩

/-- Bob can draw any row supported on at most 2^d labels by sending d bits.
The invariant is homogeneous even for rows of mass zero. -/
theorem draw (f : X → Z → ℝ) (hf : ∀ y z, 0 ≤ f y z)
    (d : ℕ) (S : Finset Z) (hc : S.card ≤ 2^d) :
    ∃ D : Plan, D.Empty ∧ D.depth ≤ d ∧ ∀ y x z,
      (∑ j ∈ S, f y j) * D.out x y z = if z ∈ S then f y z else 0 := by
  induction d generalizing S with
  | zero =>
    rw [pow_zero] at hc
    rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
    · exact ⟨_,empty_tip 0,le_rfl,by simp [h]⟩
    · have he : S = {j} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa using hc) |>.symm
      refine ⟨_,empty_tip j,le_rfl,fun y x z => ?_⟩
      by_cases h : z = j <;> simp [h,he,out]
  | succ d ih =>
    rw [pow_succ] at hc
    obtain ⟨L,hL,hcL⟩ := exists_subset_card_eq (s:=S) (min_le_right (2^d) S.card)
    let R := S \ L
    have hcR : R.card ≤ 2^d := by
      dsimp [R]
      rw [card_sdiff_of_subset hL,hcL]
      omega
    obtain ⟨l,hl,hd,he⟩ := ih L (hcL.le.trans (min_le_left ..))
    obtain ⟨r,hr,hg,hk⟩ := ih R hcR
    let a (y : X) := ∑ j ∈ L, f y j
    let b (y : X) := ∑ j ∈ R, f y j
    have hab (y : X) : a y + b y = ∑ j ∈ S, f y j := by
      rw [add_comm]
      exact sum_sdiff hL
    have h (y : X) := coin (a:=a y) (b:=b y)
      (sum_nonneg fun _ _ => hf _ _) (sum_nonneg fun _ _ => hf _ _)
    refine ⟨_, empty_fork hl hr false (fun y => a y/(a y+b y)) (fun y => ⟨(h y).1,(h y).2.1⟩),
      Nat.succ_le_succ (max_le hd hg), fun y x z => ?_⟩
    simp only [out,Bool.false_eq_true,ite_false,←hab y,mul_add,←mul_assoc,(h y).2.2.1,(h y).2.2.2]
    change (∑ j ∈ L, f y j) * l.out x y z + (∑ j ∈ R, f y j) * r.out x y z = _
    rw [he,hk]
    by_cases hz : z ∈ L
    · simp [hz,hL hz,R]
    · simp [hz,R]
end Plan
end SamplingGap.Nine
end

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

namespace Plan
/-- Alice first sends her input. Bob then draws and announces the label. -/
theorem fallback (f : X → X → Z → ℝ) (hf : ∀ x y, IsProb (f x y)) :
    ∃ D : Plan, D.Empty ∧ D.depth ≤ 6 ∧ ∀ x y z, D.out x y z = f x y z := by
  choose D hD hd he using fun x => draw (f x) (fun y => (hf x y).nn) 4 univ (by decide)
  have h (x y a : X) (z : Z) : (D x).out a y z = f x y z := by
    simpa [(hf x y).total] using he x y a z
  let p (i x : X) : ℝ := if x = i then 1 else 0
  have hp (i x : X) : 0 ≤ p i x ∧ p i x ≤ 1 := by unfold p; split <;> norm_num
  refine ⟨_,empty_fork (hD 0) (empty_fork (hD 1) (hD 2) true (p 1) (hp 1)) true (p 0) (hp 0),
    Nat.succ_le_succ (max_le ((hd 0).trans (by decide)) (Nat.succ_le_succ (max_le (hd 1) (hd 2)))),
    fun x y z => ?_⟩
  fin_cases x <;> norm_num [out,p,h]

def load (r : Z → ℝ) (x y : X) (z : Z) := 9*r z*(t z).1 x*(t z).2 y

structure Realizes (D : Plan) (d : ℕ) (v : X → X → ℝ) (r : Z → ℝ)
    (f : X → X → Z → ℝ) : Prop where
  height : D.depth ≤ d + 6
  weights : D.mass = r
  matchLaw : ∀ x y, D.covers x y (v x y)
  output : ∀ x y z, v x y * D.out x y z =
    load r x y z + (v x y - ∑ j, load r x y j)*f x y z

theorem join {d : ℕ} {v a b : X → X → ℝ} {r s : Z → ℝ} {l k : Plan}
    {f : X → X → Z → ℝ} (hl : l.Realizes d a r f) (hk : k.Realizes d b s f)
    (i : Bool) (p : Vec) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (he : ∀ x y, v x y*p (if i then x else y) = a x y ∧ v x y*(1-p (if i then x else y)) = b x y) :
    (fork i p hp l k).Realizes (d+1) v (r+s) f := by
  refine ⟨Nat.succ_le_succ (max_le hl.height hk.height),by rw [mass,hl.weights,hk.weights],?_,?_⟩
  · intro x y
    rw [covers,(he x y).1,(he x y).2]
    exact ⟨hl.matchLaw _ _,hk.matchLaw _ _⟩
  · intro x y z
    have h (j : Z) : load (r+s) x y j = load r x y j + load s x y j := by
      simp only [load,Pi.add_apply]; ring
    rw [out,mul_add,←mul_assoc,←mul_assoc,(he x y).1,(he x y).2,hl.output,hk.output]
    simp only [h,sum_add_distrib]
    have hh := (he x y).1
    have hg := (he x y).2
    have hm : v x y = a x y + b x y := by linarith
    rw [hm]
    ring
end Plan

theorem Splits.valid {d w a b r} (h : Splits d w a b r) : 0 ≤ w ∧ IsProb a ∧ IsProb b := by
  induction h with
  | mark z hw => exact ⟨hw,(model.hp z).toIsProb,(model.hq z).toIsProb⟩
  | discard hw ha hb => exact ⟨hw,ha,hb⟩
  | alice ha hw _ _ _ hl hr => exact ⟨hw ▸ add_nonneg hl.1 hr.1,ha,hl.2.2⟩
  | bob hb hw _ _ _ hl hr => exact ⟨hw ▸ add_nonneg hl.1 hr.1,hl.2.1,hb⟩

open Plan
theorem compile {d w a b r} (h : Splits d w a b r) (f : X → X → Z → ℝ)
    (hf : ∀ x y, IsProb (f x y)) :
    ∃ D : Plan, D.Realizes d (fun x y => 9*w*a x*b y) r f := by
  induction h with
  | @mark d z w hw =>
    refine ⟨tip z w hw,by simp [depth],rfl,fun _ _ => le_rfl,fun x y j => ?_⟩
    have hm (i : Z) : load (unitMass z w) x y i =
        if i = z then 9*w*(t z).1 x*(t z).2 y else 0 := by
      by_cases e : i = z <;> simp [e,load,unitMass]
    simp only [hm,sum_ite_eq',mem_univ,ite_true,sub_self,zero_mul,add_zero,out]
    split <;> simp
  | @discard d a b w hw ha hb =>
    obtain ⟨D,hD,hd,he⟩ := fallback f hf
    refine ⟨D,hd.trans (Nat.le_add_left ..),hD.1,
      fun x y => hD.2 _ _ _ (mul_nonneg (mul_nonneg (by positivity) (ha.nn x)) (hb.nn y)),?_⟩
    simp [load,he]
  | @alice d a b c e w l k r s _ _ he L R hl hr =>
    obtain ⟨D,hD⟩ := hl
    obtain ⟨E,hE⟩ := hr
    have hc (x : X) := coin (mul_nonneg L.valid.1 (L.valid.2.1.nn x))
      (mul_nonneg R.valid.1 (R.valid.2.1.nn x))
    refine ⟨_,join hD hE true (fun x => l*c x/(l*c x+k*e x)) (fun x => ⟨(hc x).1,(hc x).2.1⟩) ?_⟩
    intro x y
    simp only [ite_true]
    rw [show 9*w*a x*b y = (9*b y)*(l*c x+k*e x) by rw [he]; ring, mul_assoc (9*b y),mul_assoc (9*b y),
      (hc x).2.2.1,(hc x).2.2.2]
    constructor <;> ring
  | @bob d a b c e w l k r s _ _ he L R hl hr =>
    obtain ⟨D,hD⟩ := hl
    obtain ⟨E,hE⟩ := hr
    have hc (y : X) := coin (mul_nonneg L.valid.1 (L.valid.2.2.nn y))
      (mul_nonneg R.valid.1 (R.valid.2.2.nn y))
    refine ⟨_,join hD hE false (fun y => l*c y/(l*c y+k*e y)) (fun y => ⟨(hc y).1,(hc y).2.1⟩) ?_⟩
    intro x y
    simp only [Bool.false_eq_true,ite_false]
    rw [show 9*w*a x*b y = (9*a x)*(l*c y+k*e y) by rw [he]; ring, mul_assoc (9*a x),mul_assoc (9*a x),
      (hc y).2.2.1,(hc y).2.2.2]
    constructor <;> ring

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.compile

noncomputable section
namespace SamplingGap.Nine.Plan
open PrivateSampling Finset

def done : Plan → Bool
  | tip .. => true
  | fork .. => false
def label : Plan → Z
  | tip j .. => j
  | fork .. => 0
def child (k : Bool) : Plan → Plan
  | tip j w h => tip j w h
  | fork _ _ _ l r => if k then l else r

variable (D : Plan)
def state : List Bool → Plan
  | [] => D
  | k::s => (state s).child k

def part (i k : Bool) (x : X) : Plan → ℝ
  | tip .. => 1
  | fork b p _ _ _ => if i = b then (if k then p x else 1 - p x) else 1

def like (i : Bool) : List Bool → X → ℝ
  | [], _ => 1
  | k::s, x => like i s x * (D.state s).part i k x

lemma nn (i : Bool) (s : List Bool) (x : X) : 0 ≤ D.like i s x := by
  induction s with
  | nil => simp [like]
  | cons k s ih =>
    rw [like]
    apply mul_nonneg ih
    cases D.state s with
    | tip => simp [part]
    | fork b p hp =>
      exact ite_nonneg (ite_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)) zero_le_one

def protocol : Protocol X X Z Bool where
  stop s := (D.state s).done
  a := D.like true
  b := D.like false
  rootA _ := rfl
  rootB _ := rfl
  nnA := D.nn true
  nnB := D.nn false
  step := by
    intro s h
    cases he : D.state s with
    | tip => simp [he,done] at h
    | fork i p hp l r =>
      have move (x : X) : HasSum (fun k => D.like i (k::s) x) (D.like i s x) := by
        convert hasSum_fintype (fun k => D.like i (k::s) x) using 1
        simp [like,he,part]
        ring
      have stay (k : Bool) : D.like (!i) (k::s) = D.like (!i) s := by
        funext x
        cases i <;> simp [like,he,part]
      cases i
      · exact Or.inr ⟨move,stay⟩
      · exact Or.inl ⟨move,stay⟩
  oa s _ := Walk.deterministic (D.state s).label
  ob s _ := Walk.deterministic (D.state s).label
  outA s _ := Walk.deterministic_prob _
  outB s _ := Walk.deterministic_prob _

lemma remaining (s : List Bool) : (D.state s).depth ≤ D.depth - s.length := by
  induction s with
  | nil => simp [state]
  | cons k s ih =>
    rw [List.length_cons,state]
    cases he : D.state s with
    | tip => simp [child,depth]
    | fork i p hp l r =>
      rw [he,depth] at ih
      cases k <;> simp only [child,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem stops {d : ℕ} (h : D.depth ≤ d) (s : List Bool) (hs : d ≤ s.length) :
    D.protocol.stop s = true := by
  have hr := D.remaining s
  change (D.state s).done = true
  cases he : D.state s with
  | tip => rfl
  | fork => rw [he,depth] at hr; omega

theorem edge (s : List Bool) (x y : X) {i p hp l r}
    (e : D.state s = fork i p hp l r) (k : Bool) :
    D.protocol.reach (k::s) x y = D.protocol.reach s x y *
      (if k then p (if i then x else y) else 1 - p (if i then x else y)) := by
  change D.like true (k::s) x * D.like false (k::s) y = D.like true s x * D.like false s y * _
  cases i <;> cases k <;> simp [like,e,part] <;> ring

theorem joint (s : List Bool) (x y : X) (z j : Z) :
    D.protocol.joint x y s z j = if z = j then D.protocol.report x y s z else 0 := by
  simp only [Protocol.joint,Protocol.report,protocol,Walk.deterministic]
  split_ifs <;> first | ring1 | solve_by_elim | grind
end SamplingGap.Nine.Plan
end

noncomputable section
namespace SamplingGap.Nine.Plan
open PrivateSampling Finset

variable (D : Plan)
def credit (z : Z) (s : List Bool) := (D.state s).mass z

lemma nonnegative (z : Z) : 0 ≤ D.mass z := by
  induction D with
  | tip j w h => exact ite_nonneg h le_rfl
  | fork i p hp l r hl hr => exact add_nonneg hl hr

lemma path (x y : X) (h : D.covers x y 1) (s : List Bool) :
    (D.state s).covers x y (D.protocol.reach s x y) := by
  induction s with
  | nil =>
    rw [Protocol.reach,D.protocol.rootA,D.protocol.rootB,mul_one]
    exact h
  | cons k s ih =>
    rw [state]
    cases e : D.state s with
    | tip j w hw =>
      have hr : D.protocol.reach (k::s) x y = D.protocol.reach s x y := by
        change D.like true (k::s) x * D.like false (k::s) y = D.like true s x * D.like false s y
        simp [like,e,part]
      rw [hr,child]
      rwa [e] at ih
    | fork i p hp l r =>
      rw [e,covers] at ih
      rw [D.edge s x y e k]
      cases k
      · exact ih.2
      · exact ih.1

theorem overlap (x y : X) (h : D.covers x y 1) (z : Z)
    (s : List Bool) (hs : D.protocol.stop s = true) :
    G x y z * (D.credit z s/m z) ≤ D.protocol.report x y s z := by
  have hc := D.path x y h s
  change (D.state s).done = true at hs
  change G x y z * ((D.state s).mass z/m z) ≤
    D.protocol.reach s x y * Walk.deterministic (D.state s).label z
  cases e : D.state s with
  | fork => simp [e,done] at hs
  | tip j w hw =>
    rw [e,covers] at hc
    by_cases hj : z = j
    · subst j
      have hm := (model.hmass.pos z).ne'
      simp only [mass,unitMass,ite_true,label,Walk.deterministic,mul_one]
      rw [show G x y z * (w / m z) = 9*w*(t z).1 x*(t z).2 y by unfold G; field_simp]
      exact hc
    · simp [mass,unitMass,hj,label,Walk.deterministic,Ne.symm hj]

theorem sum_credit (z : Z) (s : List Bool) (d : ℕ) (hd : (D.state s).depth ≤ d) :
    ∑ v ∈ D.protocol.cut univ d s, D.credit z v = (D.state s).mass z := by
  induction d generalizing s with
  | zero =>
    cases e : D.state s with
    | fork => simp [e,depth] at hd
    | tip =>
      rw [D.protocol.cut_stop _ _ (show D.protocol.stop s = true by change (D.state s).done = true; rw [e];rfl),
        sum_singleton,credit,e]
  | succ d ih =>
    cases e : D.state s with
    | tip =>
      rw [D.protocol.cut_stop _ _ (show D.protocol.stop s = true by change (D.state s).done = true; rw [e];rfl),
        sum_singleton,credit,e]
    | fork i p hp l r =>
      rw [e,depth] at hd
      have h (k : Bool) : (D.state (k::s)).depth ≤ d := by
        rw [state,e,child]
        split <;> omega
      rw [D.protocol.cut_succ _ _ (show D.protocol.stop s = false by change (D.state s).done = false; rw [e];rfl),
        Fintype.sum_bool,ih _ (h true),ih _ (h false)]
      simp [state,e,child,mass]

theorem sum_real (x y : X) (z : Z) (s : List Bool) (d : ℕ) (hd : (D.state s).depth ≤ d) :
    ∑ v ∈ D.protocol.cut univ d s, D.protocol.report x y v z =
      D.protocol.reach s x y * (D.state s).out x y z := by
  induction d generalizing s with
  | zero =>
    cases e : D.state s with
    | fork => simp [e,depth] at hd
    | tip j w hw =>
      rw [D.protocol.cut_stop _ _ (show D.protocol.stop s = true by change (D.state s).done = true; rw [e];rfl),
        sum_singleton]
      change D.protocol.reach s x y * Walk.deterministic (D.state s).label z = _
      simp [e,Walk.deterministic,label,out,eq_comm]
  | succ d ih =>
    cases e : D.state s with
    | tip j w hw =>
      rw [D.protocol.cut_stop _ _ (show D.protocol.stop s = true by change (D.state s).done = true; rw [e];rfl),
        sum_singleton]
      change D.protocol.reach s x y * Walk.deterministic (D.state s).label z = _
      simp [e,Walk.deterministic,label,out,eq_comm]
    | fork i p hp l r =>
      rw [e,depth] at hd
      have h (k : Bool) : (D.state (k::s)).depth ≤ d := by
        rw [state,e,child]
        split <;> omega
      rw [D.protocol.cut_succ _ _ (show D.protocol.stop s = false by change (D.state s).done = false; rw [e];rfl),
        Fintype.sum_bool,ih _ (h true),ih _ (h false),D.edge s x y e true,D.edge s x y e false]
      simp [state,e,child,out,mul_add,mul_assoc]
end SamplingGap.Nine.Plan
end

noncomputable section
namespace SamplingGap.Nine.Plan
open PrivateSampling Finset

structure Ready (D : Plan) (n : ℕ) : Prop where
  depth : D.depth ≤ 2*n+9
  prior : D.mass = success n
  overlap : ∀ x y, D.covers x y 1
  correct : ∀ x y z, D.out x y z = G x y z

theorem ready (n : ℕ) : ∃ D : Plan, D.Ready n := by
  choose f hf he _ using repair n
  obtain ⟨D,h⟩ := compile (construction n) f hf
  have ht (x y : X) : 9*1*u x*u y = 1 := by norm_num [u]
  refine ⟨D,h.height,h.weights,fun x y => ht x y ▸ h.matchLaw x y,fun x y z => ?_⟩
  have hd := h.output x y z
  have hs : ∑ j, residue n x y j = 1 - ∑ j, load (success n) x y j := by
    simp only [residue,sum_sub_distrib,(model.hg x y).total]
    rfl
  rw [ht,one_mul,←hs] at hd
  exact hd.trans (he x y z)

variable {D : Plan} {n : ℕ} (h : D.Ready n)
include h

theorem Ready.exact_law (x y : X) (z j : Z) :
    ∑ s ∈ D.protocol.cut univ (2*n+9) [], D.protocol.joint x y s z j =
      if z = j then G x y z else 0 := by
  simp only [D.joint]
  split
  · rw [D.sum_real x y z [] (2*n+9) h.depth]
    simp [Protocol.reach,D.protocol.rootA,D.protocol.rootB,state,h.correct]
  · simp

theorem Ready.total (x y : X) :
    ∑ s ∈ D.protocol.cut univ (2*n+9) [], D.protocol.reach s x y = 1 := by
  have ht := Gap.full_mass D.protocol x y (2*n+9) [] (D.stops h.depth)
  simpa [Protocol.reach,D.protocol.rootA,D.protocol.rootB] using ht

theorem Ready.bounded : D.protocol.Bounded (2*n+9) :=
  fun _ hδ => ⟨univ,fun x y => by rw [h.total]; linarith⟩

omit h in
def sim (D : Plan) (n : ℕ) (z : Z) (s : List Bool) :=
  D.credit z s / m z + (1 - success n z / m z)*D.protocol.reach s 0 0

omit h in
lemma slack (n : ℕ) (z : Z) : 0 ≤ 1 - success n z / m z :=
  sub_nonneg.mpr ((div_le_one (model.hmass.pos z)).mpr (dominated n z).2)

theorem Ready.law (z : Z) : D.protocol.Law (sim D n z) := by
  rw [D.protocol.law_full (D.stops h.depth)]
  refine ⟨fun s => add_nonneg (div_nonneg ((D.state s).nonnegative z) (model.hmass.nn z))
    (mul_nonneg (slack n z) (D.protocol.reach_nn _ _ _)),?_⟩
  simp only [sim,sum_add_distrib,←sum_div,←mul_sum,h.total,mul_one]
  rw [D.sum_credit z [] _ h.depth,state,h.prior]
  ring

theorem Ready.loss (x y : X) (z : Z) :
    ∑ s ∈ D.protocol.cut univ (2*n+9) [],
      |D.protocol.report x y s z - G x y z * sim D n z s| ≤ 2*residue n x y z := by
  have hg := (model.hg x y).nn z
  calc
    _ ≤ ∑ s ∈ D.protocol.cut univ (2*n+9) [],
        ((D.protocol.report x y s z - G x y z * (D.credit z s/m z)) +
         (G x y z * (1 - success n z / m z))*D.protocol.reach s 0 0) := by
      refine sum_le_sum fun s hs => ?_
      have hc := D.overlap x y (h.overlap x y) z s (D.protocol.cut_mem hs).1
      have hp := mul_nonneg (mul_nonneg hg (slack n z)) (D.protocol.reach_nn s 0 0)
      unfold sim
      apply abs_le.mpr
      constructor <;> linarith only [hc,hp]
    _ = 2*residue n x y z := by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←sum_div,h.total,
        D.sum_real x y z [] _ h.depth,D.sum_credit z [] _ h.depth,state,h.prior,h.correct,
        Protocol.reach,D.protocol.rootA,D.protocol.rootB,residue,←ratio]
      ring

theorem Ready.secure : D.protocol.Simulates G (9*(1/2:ℝ)^n) := by
  suffices H : ∀ x y, D.protocol.Error G (9*(1/2:ℝ)^n) x y (sim D n) from
    ⟨fun _ => sim D n,fun _ => sim D n,fun _ => h.law,fun _ => h.law,H,H⟩
  intro x y F d
  apply le_trans (sum_le_sum_of_subset_of_nonneg (D.protocol.subset_root (D.stops h.depth) F d)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have he (s : List Bool) (z j : Z) :
      |D.protocol.joint x y s z j - (if z = j then G x y z * sim D n z s else 0)| =
        if z = j then |D.protocol.report x y s z - G x y z * sim D n z s| else 0 := by
    rw [D.joint]; split <;> simp
  simp only [he,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
  apply (sum_le_sum (fun z _ => h.loss x y z)).trans
  rw [←mul_sum]
  obtain ⟨_,_,_,hr⟩ := repair n x y
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

end SamplingGap.Nine.Plan
end
#print axioms SamplingGap.Nine.Plan.Ready.exact_law
#print axioms SamplingGap.Nine.Plan.Ready.secure

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

def bits (ε : ℝ) := 2*⌈Real.logb 2 (9/ε)⌉₊ + 9

theorem binary_tapes {ε : ℝ} (h : 0 < ε) :
    ∃ T : TapeProtocol X X Z Bool ℝ ℝ,
      (∀ s : List Bool, bits ε ≤ s.length → (T.behavior 0).stop s = true) ∧
      (T.behavior 0).Bounded (bits ε) ∧
      (∀ x y z j, ∑ s ∈ (T.behavior 0).cut univ (bits ε) [], (T.behavior 0).joint x y s z j =
        if z = j then G x y z else 0) ∧ T.Secure 0 G ε := by
  let n := ⌈Real.logb 2 (9/ε)⌉₊
  have he : 9*(1/2:ℝ)^n ≤ ε := by
    have hp : 9/ε ≤ (2:ℝ)^(n:ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp (Nat.le_ceil _)
    rw [Real.rpow_natCast] at hp
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm ε]
    exact (div_le_iff₀ h).mp hp
  obtain ⟨D,hD⟩ := Plan.ready n
  have hs : D.protocol.Simulates G ε := by
    obtain ⟨U,V,hu,hv,h1,h2⟩ := hD.secure
    exact ⟨U,V,hu,hv,fun x y F d => (h1 x y F d).trans (by linarith),
      fun x y F d => (h2 x y F d).trans (by linarith)⟩
  obtain ⟨T,ha,hb,hc,_,ht⟩ := D.protocol.to_tape_sharp 0 hD.bounded.terminates hs (fun x y => (model.hg x y).toIsProb)
  refine ⟨T,?_,?_,?_,ht⟩
  · rw [ha]
    exact D.stops hD.depth
  · simpa only [bits,n,Protocol.Bounded,Protocol.cut_eq ha,hb] using hD.bounded
  · intro x y z j
    rw [Protocol.cut_eq ha,hc]
    exact hD.exact_law x y z j

theorem separation : TapeStatistical G ∧ ¬ TapePerfect G := by
  refine ⟨fun ε he => ?_, tape_impossible⟩
  obtain ⟨T,_,hb,_,hs⟩ := binary_tapes he
  exact ⟨Bool,inferInstance,inferInstance,ℝ,ℝ,inferInstance,inferInstance,T,0,hb.terminates,hs⟩

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.binary_tapes
#print axioms SamplingGap.Nine.separation

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling Finset

variable {K : Type} [DecidableEq K] (P : Protocol X X Z K)

lemma enough (S : Finset K) {s v : List K} {d n : ℕ}
    (hv : v ∈ P.cut S d s) (hlen : v.length < s.length + n) : v ∈ P.cut S n s := by
  induction d generalizing s n with
  | zero =>
    cases h : P.stop s
    · simp [Protocol.cut,h] at hv
    · rwa [P.cut_stop _ _ h,←P.cut_stop _ 0 h]
  | succ d ih =>
    cases h : P.stop s
    · cases n with
      | zero => have := (P.cut_mem hv).2.length_le; omega
      | succ n =>
        simp only [Protocol.cut,h,Bool.false_eq_true,ite_false,mem_biUnion] at hv ⊢
        obtain ⟨k,hk,hv⟩ := hv
        exact ⟨k,hk,ih hv (by simp; omega)⟩
    · rwa [P.cut_stop _ _ h,←P.cut_stop _ (d+1) h]

def costSum (S : Finset K) (d : ℕ) :=
  ∑ i : X × X, pairMass u u i * ∑ s ∈ P.cut S d [], (s.length:ℝ)*P.reach s i.1 i.2

theorem cost_lower (S : Finset K) {n d : ℕ} (h : n ≤ d) :
    (n:ℝ)*(finish P S d - finish P S n) ≤ costSum P S d := by
  simp only [finish,P.cut_mass,costSum]
  rw [←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((uniform.toIsProb.pair uniform.toIsProb).nn i)
  have hs := P.cut_mono (subset_refl S) h []
  rw [←sum_sdiff_eq_sub hs,mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s:=P.cut S d []) (t:=P.cut S n []))
    (fun v _ _ => mul_nonneg (by positivity) (P.reach_nn _ _ _)))
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (P.reach_nn _ _ _)
  have hl : n ≤ v.length := by
    by_contra! hlt
    exact (mem_sdiff.mp hv).2 (enough P S (mem_sdiff.mp hv).1 (by simpa using hlt))
  exact_mod_cast hl

theorem parameter {ε : ℝ} (hε : 0 < ε) (hb : 30 ≤ Real.logb 5 (1/ε)) :
    ∃ n : ℕ, Real.logb 5 (1/ε) / 2 ≤ (n:ℝ) ∧
      (48150002 + 5^(n+1)*48150000)*ε ≤ 1/4 := by
  let n := ⌊Real.logb 5 (1/ε) - 14⌋₊
  have hl := Nat.lt_floor_add_one (Real.logb 5 (1/ε) - 14)
  have hu : (n:ℝ) ≤ Real.logb 5 (1/ε) - 14 := Nat.floor_le (by linarith)
  refine ⟨n,by dsimp [n];linarith,?_⟩
  have h : (5:ℝ)^((n+14:ℕ):ℝ) ≤ 1/ε := by
    rw [←Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<5) (by positivity)]
    push_cast;linarith
  rw [Real.rpow_natCast,pow_add,le_div_iff₀ hε] at h
  have hp := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 5 by norm_num) (n:=n)) hε.le
  rw [pow_succ]
  linarith

theorem logarithmic {ε : ℝ} (hε : 0 < ε) (hb : 30 ≤ Real.logb 5 (1/ε))
    (ht : P.Terminates) (hs : P.Simulates G ε) :
    ∃ S d, Real.logb 5 (1/ε)/16 ≤ costSum P S d := by
  obtain ⟨n,hn,h1⟩ := parameter hε hb
  obtain ⟨S,d,hd⟩ := ht (1/8) (by norm_num)
  have hm : 1-1/8 ≤ finish P S d := P.cut_mass_lower uniform.toIsProb uniform.toIsProb S d _ hd
  have hh := hm.trans (finish_mono P (subset_refl S) (Nat.le_add_left d n))
  have h2 := tail P ht hs S n
  refine ⟨S,n+d,le_trans ?_ (cost_lower P S (Nat.le_add_right n d))⟩
  have he : 1/8 ≤ finish P S (n+d) - finish P S n := by linarith
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

open MeasureTheory
/-- A finite subsum of the actual expected length already reaches the stated
bound. No finiteness assumption on the full expectation is required. -/
theorem expected_messages [Countable K] {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (T : TapeProtocol X X Z K Ω Ξ) (z₀ : Z) {ε : ℝ}
    (hε : 0 < ε) (hb : 30 ≤ Real.logb 5 (1/ε))
    (ht : ∀ x y, T.tapes.real (T.terminated z₀ x y) = 1) (hs : T.Secure z₀ G ε) :
    ∃ L : Finset (List K), Real.logb 5 (1/ε)/16 ≤
      ∑ i : X × X, pairMass u u i * ∑ s ∈ L, (s.length:ℝ)*T.tapes.real (T.terminal z₀ i.1 i.2 s) := by
  obtain ⟨S,d,hd⟩ := logarithmic (T.behavior z₀) hε hb ((T.almost_sure_iff z₀).mpr ht) (T.project z₀ hs)
  refine ⟨(T.behavior z₀).cut S d [],le_trans hd (le_of_eq ?_)⟩
  refine sum_congr rfl fun i _ => congrArg (_ * ·) (sum_congr rfl fun s h => ?_)
  have hv : (T.behavior z₀).valid s := ⟨S,d,h⟩
  rw [T.leaf_mass z₀ i.1 i.2 s,Protocol.onLeaves,ite_eq_left hv]

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.logarithmic
#print axioms SamplingGap.Nine.expected_messages

noncomputable section
namespace SamplingGap.Nine
open PrivateSampling

set_option maxHeartbeats 2000000 in
theorem rational (x y : X) (z : Z) : IsR (G x y z) := by
  refine ⟨(⌊G x y z * 960⌋ : ℤ) / (960:ℚ),?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [G,m,t,u,xy]

theorem nine_outputs :
    (∀ x y z, IsR (G x y z) ∧ 1/160 ≤ G x y z) ∧ TapeStatistical G ∧ ¬ TapePerfect G :=
  ⟨fun x y z => ⟨rational x y z, floor x y z⟩,separation⟩

end SamplingGap.Nine
end
#print axioms SamplingGap.Nine.nine_outputs
