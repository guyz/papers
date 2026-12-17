import Mathlib

/-! ## LocalCount -/
section
/-! Finite covering by repeated independent samples, by counting bad lists. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

private theorem exp_miss {m t : ℕ} {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (_hg : 0 < g)
    (hga : g ≤ a) (hs : a ≤ 2^t) (hm : (t+1:ℝ)*a ≤ m*g) :
    a * ((1-g/a)*b)^m < b^m := by
  have h₀ : 0 ≤ 1-g/a := by
    apply sub_nonneg.mpr
    rwa [div_le_one ha]
  have h₁ : 1-g/a ≤ Real.exp (-(g/a)) := by
    simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-(g/a))
  have h₂ : -(m:ℝ)*(g/a) ≤ -(t+1:ℝ) := by
    rw [neg_mul, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ ha]
    exact hm
  have h₃ : (1-g/a)^m ≤ Real.exp (-(t+1:ℝ)) := by
    apply (pow_le_pow_left₀ h₀ h₁ m).trans
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_le_exp]
    rwa [neg_mul] at h₂
  have h₄ : a < Real.exp ((t:ℝ)+1) := by
    apply hs.trans_lt
    calc
      _ ≤ (Real.exp 1)^t := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ < _ := by rw [← Real.exp_nat_mul,mul_one, Real.exp_lt_exp]; linarith
  have h : a * (1-g/a)^m < 1 := by
    apply (mul_le_mul_of_nonneg_left h₃ ha.le).trans_lt
    rw [Real.exp_neg, ← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    exact h₄
  rw [mul_pow, ← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) h

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {g t : ℕ}

theorem cover_count (p : B → A → Prop) [∀ u x, Decidable (p u x)]
    (hg : 0 < g) (hg' : g ≤ Fintype.card A) (ht : Fintype.card A ≤ 2^t)
    (hr : ∀ x, Fintype.card {b // p b x} * Fintype.card A = g * Fintype.card B) :
    ∃ m : ℕ, 0 < m ∧ m*g ≤ (t+2)*Fintype.card A ∧
      ∃ f : Fin m → B, ∀ x, ∃ i, p (f i) x := by
  classical
  let a := Fintype.card A
  let b := Fintype.card B
  let m := (t+1)*a/g+1
  have ha : 0 < a := hg.trans_le hg'
  have hb : 0 < b := Fintype.card_pos
  have hm : (t+1)*a ≤ m*g := by
    unfold m
    rw [add_mul _ 1 g, one_mul]
    exact (Nat.lt_div_mul_add hg).le
  have hmg : m*g ≤ (t+2)*a := by
    unfold m
    rw [add_mul,one_mul,show t+2 = t+1+1 by rfl,add_mul (t+1),one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hg'
  refine ⟨m,Nat.succ_pos _,hmg,?_⟩
  by_contra! h
  choose x hx using h
  let bad (y : A) := {u : B // ¬p u y}
  let enc : (Fin m → B) → Σ y, Fin m → bad y :=
    fun f => ⟨x f,fun i => ⟨f i,hx f i⟩⟩
  have hinj : Function.Injective enc := by
    have hinv : Function.LeftInverse (fun s : Σ y, Fin m → bad y => fun i => (s.2 i).val) enc :=
      fun _ => rfl
    exact hinv.injective
  have henc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at henc
  have hc (y : A) : (Fintype.card (bad y) : ℝ) = (1-(g:ℝ)/a)*b := by
    have hcard : Fintype.card (bad y) = b - Fintype.card {u : B // p u y} :=
      Fintype.card_subtype_compl (fun u => p u y)
    have hle : Fintype.card {u : B // p u y} ≤ b :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hcard, Nat.cast_sub hle]
    have hpos : (0:ℝ) < a := by positivity
    have h1 : (Fintype.card {u : B // p u y} : ℝ) * a = (g:ℝ)*b := by
      exact_mod_cast hr y
    field_simp
    linarith
  have hcard : (b:ℝ)^m ≤ a * ((1-(g:ℝ)/a)*b)^m := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr henc
    push_cast at hh
    simp_rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hc] at hh
    simpa [a,b] using hh
  exact (exp_miss (m:=m) (t:=t) (g:=g) (a:=a) (b:=b)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hg')
    (by exact_mod_cast ht) (by exact_mod_cast hm)).not_ge hcard

end
end MultilinearSharing.LocalRate
end

/-! ## LocalDefs -/
section
/-! The two separated expansions for one ordinary block. -/
namespace MultilinearSharing

structure Local (K Z : Type) [Field K] [Fintype Z] [PartialOrder Z] where
  P : Z → Z → Z → K
  Q : Z → Z → Z → K
  sumP : ∀ x y, ∑ z, P x y z = 1
  sumQ : ∀ x y, ∑ z, Q x y z = 1
  suppP : ∀ x y z, P x y z ≠ 0 → x ≤ z
  suppQ : ∀ x y z, Q x y z ≠ 0 → z ≤ y
  agree : ∀ x y, x ≤ y → P x y = Q x y
  cost : ℕ
  expandP : ∃ (A : Fin cost → Z → Z → K) (b : Fin cost → Z → K),
    ∀ x y z, P x y z = ∑ i, A i x z * b i y
  expandQ : ∃ (c : Fin cost → Z → K) (D : Fin cost → Z → Z → K),
    ∀ x y z, Q x y z = ∑ i, c i x * D i y z

end MultilinearSharing
end

/-! ## LocalWorks -/
section
/-! Separated vector expansions on rectangles. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section
variable {K Z W : Type} [Field K] [Fintype Z] [PartialOrder Z] [Fintype W] [PartialOrder W]

def form {r : ℕ} (A : Fin r → Z → Z → K) (b : Fin r → Z → K) (x y z : Z) :=
  ∑ i, A i x z * b i y

structure Hit (x y : Z) (P Q : Z → K) : Prop where
  sumP : ∑ z, P z = 1
  sumQ : ∑ z, Q z = 1
  suppP : ∀ z, P z ≠ 0 → x ≤ z
  suppQ : ∀ z, Q z ≠ 0 → z ≤ y
  agree : x ≤ y → P = Q

def Works (K : Type) [Field K] (X Y : Z → Prop) (p q : ℕ) : Prop :=
  ∃ (A : Fin p → Z → Z → K) (u : Fin p → Z → K)
      (B : Fin q → Z → Z → K) (v : Fin q → Z → K),
    ∀ x y, X x → Y y → Hit x y (form A u x y) (form B v y x)

variable {X Y : Z → Prop} {p q : ℕ}

theorem Works.restrict {X' Y' : Z → Prop} (h : Works K X Y p q)
    (hx : ∀ x, X' x → X x) (hy : ∀ y, Y' y → Y y) : Works K X' Y' p q := by
  obtain ⟨A,u,B,v,h⟩ := h
  exact ⟨A,u,B,v,fun x y a b => h x y (hx x a) (hy y b)⟩

theorem Works.pull (h : Works K X Y p q) (e : W ≃o Z) :
    Works K (fun x => X (e x)) (fun y => Y (e y)) p q := by
  obtain ⟨A,u,B,v,h⟩ := h
  refine ⟨fun i x z => A i (e x) (e z), fun i y => u i (e y),
    fun i y z => B i (e y) (e z), fun i x => v i (e x), ?_⟩
  intro x y a b
  have h0 := h (e x) (e y) a b
  refine ⟨(e.toEquiv.sum_comp (form A u (e x) (e y))).trans h0.sumP,
    (e.toEquiv.sum_comp (form B v (e y) (e x))).trans h0.sumQ,
    fun z hz => e.le_iff_le.mp (h0.suppP (e z) hz),
    fun z hz => e.le_iff_le.mp (h0.suppQ (e z) hz), ?_⟩
  intro hxy
  ext z
  exact congrFun (h0.agree (e.monotone hxy)) (e z)

theorem Works.flip (h : Works K X Y p q) (e : W ≃ Z)
    (he : ∀ a b, e a ≤ e b ↔ b ≤ a) :
    Works K (fun x => Y (e x)) (fun y => X (e y)) q p := by
  obtain ⟨A,u,B,v,h⟩ := h
  refine ⟨fun i x z => B i (e x) (e z), fun i y => v i (e y),
    fun i y z => A i (e y) (e z), fun i x => u i (e x), ?_⟩
  intro x y a b
  have h0 := h (e y) (e x) b a
  refine ⟨(e.sum_comp (form B v (e x) (e y))).trans h0.sumQ,
    (e.sum_comp (form A u (e y) (e x))).trans h0.sumP,
    fun z hz => (he z x).mp (h0.suppQ (e z) hz),
    fun z hz => (he y z).mp (h0.suppP (e z) hz), ?_⟩
  intro hxy
  ext z
  exact congrFun (h0.agree ((he y x).mpr hxy)).symm (e z)

def tensor {r s : ℕ} (A : Fin r → Z → Z → K) (B : Fin s → W → W → K)
    (i : Fin (r*s)) (x z : Z × W) :=
  A (finProdFinEquiv.symm i).1 x.1 z.1 * B (finProdFinEquiv.symm i).2 x.2 z.2

def tensor' {r s : ℕ} (u : Fin r → Z → K) (v : Fin s → W → K)
    (i : Fin (r*s)) (y : Z × W) :=
  u (finProdFinEquiv.symm i).1 y.1 * v (finProdFinEquiv.symm i).2 y.2

omit [Fintype Z] [PartialOrder Z] [Fintype W] [PartialOrder W] in
theorem form_tensor {r s : ℕ} (A : Fin r → Z → Z → K) (B : Fin s → W → W → K)
    (u : Fin r → Z → K) (v : Fin s → W → K) (x y z : Z × W) :
    form (tensor A B) (tensor' u v) x y z =
      form A u x.1 y.1 z.1 * form B v x.2 y.2 z.2 := by
  unfold form
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [tensor, tensor', Equiv.symm_apply_apply]
  ring

theorem Works.prod {X' Y' : W → Prop} {p' q' : ℕ}
    (h : Works K X Y p q) (h' : Works K X' Y' p' q') :
    Works K (fun x : Z × W => X x.1 ∧ X' x.2) (fun y => Y y.1 ∧ Y' y.2) (p*p') (q*q') := by
  obtain ⟨A,u,B,v,h⟩ := h
  obtain ⟨A',u',B',v',h'⟩ := h'
  refine ⟨tensor A A', tensor' u u', tensor B B', tensor' v v', ?_⟩
  intro x y a b
  have h0 := h x.1 y.1 a.1 b.1
  have h1 := h' x.2 y.2 a.2 b.2
  constructor
  · simp only [form_tensor, Fintype.sum_prod_type, ← Finset.mul_sum, h1.sumP, mul_one, h0.sumP]
  · simp only [form_tensor, Fintype.sum_prod_type, ← Finset.mul_sum, h1.sumQ, mul_one, h0.sumQ]
  · intro z hz
    rw [form_tensor] at hz
    exact ⟨h0.suppP _ (left_ne_zero_of_mul hz), h1.suppP _ (right_ne_zero_of_mul hz)⟩
  · intro z hz
    rw [form_tensor] at hz
    exact ⟨h0.suppQ _ (left_ne_zero_of_mul hz), h1.suppQ _ (right_ne_zero_of_mul hz)⟩
  · intro hxy
    ext z
    rw [form_tensor, form_tensor, h0.agree hxy.1, h1.agree hxy.2]

theorem Works.toLocal (h : Works K (fun _ : Z => True) (fun _ => True) p q) :
    ∃ L : Local K Z, L.cost = p + q := by
  obtain ⟨A,u,B,v,h⟩ := h
  have h0 := fun x y => h x y trivial trivial
  refine ⟨⟨form A u, fun x y => form B v y x, fun x y => (h0 x y).sumP,
    fun x y => (h0 x y).sumQ, fun x y => (h0 x y).suppP, fun x y => (h0 x y).suppQ,
    fun x y => (h0 x y).agree, p+q, ?_, ?_⟩, rfl⟩
  · refine ⟨Fin.append A (fun _ : Fin q => 0), Fin.append u (fun _ : Fin q => 0), ?_⟩
    intro x y z
    simp [form, Fin.sum_univ_add]
  · refine ⟨Fin.append (fun _ : Fin p => 0) v, Fin.append (fun _ : Fin p => 0) B, ?_⟩
    intro x y z
    simp [form, Fin.sum_univ_add, mul_comm]

end
end MultilinearSharing.LocalRate
end

/-! ## LocalNumeric -/
section
/-! Explicit binary logarithm estimates via Mathlib's Taylor remainder bound.
All bounds are established by rational arithmetic in the kernel. -/
namespace MultilinearSharing.LocalRate
open Real
noncomputable section

abbrev lg (x : ℝ) := Real.logb 2 x

theorem lg2 : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)

theorem lg_one_quarter : -lg (1/4) = 2 := by
  rw [show (1:ℝ)/4 = (2^2 : ℝ)⁻¹ by norm_num]
  change -Real.logb 2 _ = 2
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem lg_three_quarters : -lg (3/4) ≤ 0.415038 := by
  unfold lg Real.logb
  rw [← neg_div, div_le_iff₀ (by positivity : 0 < Real.log 2), Real.log_div (by norm_num)
    (by norm_num), Real.log_four_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

set_option maxHeartbeats 2000000

theorem lg_gold : lg (1.61804) ≤ 0.69425 := by
  unfold lg Real.logb
  rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (1/2) * (1.61804 : ℝ))
    (by norm_num) 11)
  have hh := Real.log_mul (show (1/2 : ℝ) ≠ 0 by norm_num) (show (1.61804 : ℝ) ≠ 0 by norm_num)
  rw [one_div, Real.log_inv] at hh
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_low : lg (0.2) ≤ -2.321927 := by
  unfold lg Real.logb
  rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (4) * (0.2 : ℝ))
    (by norm_num) 11)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.2 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_lowc : lg (0.8) ≤ -0.321927 := by
  unfold lg Real.logb
  rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (1) * (0.8 : ℝ))
    (by norm_num) 11)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_high : lg (0.35) ≤ -1.514572 := by
  unfold lg Real.logb
  rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (2) * (0.35 : ℝ))
    (by norm_num) 15)
  have hh := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (0.35 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_highc : lg (0.65) ≤ -0.621487 := by
  unfold lg Real.logb
  rw [div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (1) * (0.65 : ℝ))
    (by norm_num) 17)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_a : lg (0.27328) ≥ -1.87155 := by
  unfold lg Real.logb
  rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (4) * (0.27328 : ℝ))
    (by norm_num) 8)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.27328 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_ac : lg (0.72672) ≥ -0.46053 := by
  unfold lg Real.logb
  rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (1) * (0.72672 : ℝ))
    (by norm_num) 14)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_b : lg (0.24032) ≥ -2.056973 := by
  unfold lg Real.logb
  rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (4) * (0.24032 : ℝ))
    (by norm_num) 6)
  have hh := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (0.24032 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.log_four_eq] at hh
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem lg_bc : lg (0.75968) ≥ -0.396538 := by
  unfold lg Real.logb
  rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1 - (1) * (0.75968 : ℝ))
    (by norm_num) 12)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end
end MultilinearSharing.LocalRate
end

/-! ## LocalBinomial -/
section
/-! Estimates for weighted binomial coefficients using a single summand
and an exact mode. The endpoint parameters used later are rational. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) hx h

theorem lg_nat {x : ℕ} (h : 0 < x) : 0 ≤ lg x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem lg_one : lg 1 = 0 := by simp [lg]

theorem lg_pow_two (n : ℕ) : lg ((2:ℝ)^n) = n := by
  rw [lg, Real.logb_pow, ← lg, lg2, mul_one]

theorem lg_choose_le {n k : ℕ} (hk : k ≤ n) : lg (n.choose k) ≤ n := by
  exact (lg_mono (by exact_mod_cast Nat.choose_pos hk)
    (by exact_mod_cast Nat.choose_le_two_pow n k : (n.choose k : ℝ) ≤ (2:ℝ)^n)).trans_eq
    (lg_pow_two n)

def bin (p q : ℝ) (n k : ℕ) : ℝ := p^k * q^(n-k) * n.choose k

variable {n k i : ℕ} {p q : ℝ}

theorem bin_pos (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) : 0 < bin p q n k := by
  have := Nat.choose_pos hk
  unfold bin
  positivity

theorem lg_bin (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) :
    lg (bin p q n k) = k * lg p + ((n:ℝ) - k) * lg q + lg (n.choose k) := by
  have := Nat.choose_pos hk
  unfold bin lg
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow, Nat.cast_sub hk]

theorem tangent (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q) (hs : p + q ≤ 1) :
    lg (n.choose k) ≤ k * (-lg p) + ((n:ℝ) - k) * (-lg q) := by
  have h : bin p q n k ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range (n+1), bin p q n i :=
        single_le_sum (f := bin p q n)
          (fun i hi => (bin_pos (Nat.le_of_lt_succ (mem_range.mp hi)) hp hq).le)
          (mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = (p+q)^n := (add_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) hs
  have := lg_mono (bin_pos hk hp hq) h
  rw [lg_bin hk hp hq, lg_one] at this
  linarith

private theorem adj (hi : i < n) (p q : ℝ) :
    bin p q n (i+1) * ((i+1:ℝ)*q) = bin p q n i * (((n:ℝ)-i)*p) := by
  have hc : (n.choose (i+1) : ℝ) * (i+1) = n.choose i * (((n-i:ℕ)):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [Nat.cast_sub hi.le] at hc
  unfold bin
  rw [pow_succ, show n-i = n-(i+1)+1 by omega, pow_succ]
  linear_combination p^i * q^(n-(i+1)) * p * q * hc

private theorem mode (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (he : n*p = (k:ℝ)) (hi : i ≤ n) : bin p q n i ≤ bin p q n k := by
  rcases le_total i k with h|h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have hjn : j < n := hj.trans_le hk
      have hk' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      have hle : (j+1:ℝ)*q ≤ ((n:ℝ)-j)*p := by
        nlinarith [congrArg (fun r : ℝ => (j:ℝ)*r) hs]
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*q by positivity)
      rw [adj hjn]
      exact mul_le_mul_of_nonneg_left hle (bin_pos hjn.le hp hq).le
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hjn : j < n := hi
      have hk' : (k:ℝ) ≤ j := by exact_mod_cast hj
      have hle : ((n:ℝ)-j)*p ≤ (j+1:ℝ)*q := by
        nlinarith [congrArg (fun r : ℝ => (j:ℝ)*r) hs]
      apply le_trans _ (ih hjn.le)
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*q by positivity)
      rw [adj hjn]
      exact mul_le_mul_of_nonneg_left hle (bin_pos hjn.le hp hq).le

theorem lower_choose (hk : k ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (he : n*p = (k:ℝ)) :
    k * (-lg p) + ((n:ℝ)-k) * (-lg q) ≤ lg (n.choose k) + lg (n+1) := by
  have h : (1:ℝ) ≤ (n+1) * bin p q n k := by
    calc
      _ = (p+q)^n := by rw [hs, one_pow]
      _ = ∑ i ∈ range (n+1), bin p q n i := add_pow _ _ _
      _ ≤ _ := by
        simpa only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          sum_le_card_nsmul (range (n+1)) (bin p q n) (bin p q n k)
            (fun i hi => mode hk hp hq hs he (Nat.le_of_lt_succ (mem_range.mp hi)))
  have := lg_mono zero_lt_one h
  rw [lg_one, lg, Real.logb_mul (by positivity) (bin_pos hk hp hq).ne',
    ← lg, ← lg, lg_bin hk hp hq] at this
  linarith

end
end MultilinearSharing.LocalRate
end

/-! ## LocalPrice -/
section
/-! Weighted one-sided interpolation prices for integral Hamming weights. -/
namespace MultilinearSharing.LocalRate
noncomputable section
def rate : ℝ := 0.345326
def low (l : ℝ) : ℝ := (1/2 + 0.6*(l-1/2))*0.649023
def high (l : ℝ) : ℝ := (1-l)*0.65

def opt (t a b : ℕ) (l : ℝ) : ℝ :=
  min (l * lg ((t-b).choose a)) ((1-l) * lg ((t-a).choose b))

variable {t a b : ℕ} {l : ℝ}

private theorem gold {n k : ℕ} (hk : k ≤ n) :
    lg (n.choose k) ≤ ((n:ℝ)+k) * 0.69425 := by
  have h := tangent hk (p := ((1.61804)^2)⁻¹) (q := 1.61804⁻¹)
    (by norm_num) (by norm_num) (by norm_num)
  unfold lg at h ⊢
  rw [Real.logb_inv, Real.logb_inv, Real.logb_pow, Nat.cast_ofNat] at h
  have hg := mul_le_mul_of_nonneg_left lg_gold (show 0 ≤ (n:ℝ)+k by positivity)
  unfold lg at hg
  linarith

theorem far (hab : a+b ≤ t) (hl : 0.536 ≤ l) (hl' : l ≤ 1) :
    opt t a b l ≤ rate * t := by
  have hp : 0 ≤ l := by linarith
  have hq : 0 ≤ 1-l := by linarith
  have ha := gold (k := a) (n := t-b) (by omega)
  have hb := gold (k := b) (n := t-a) (by omega)
  rw [Nat.cast_sub (show b ≤ t by omega)] at ha
  rw [Nat.cast_sub (show a ≤ t by omega)] at hb
  have htotal : lg ((t-b).choose a) + lg ((t-a).choose b) ≤ 2 * t * 0.69425 := by
    linarith
  have hh : l*(1-l) ≤ 1/4-(0.036:ℝ)^2 := by nlinarith [sq_nonneg (l-0.536)]
  have h1 : opt t a b l ≤ l*lg ((t-b).choose a) := min_le_left _ _
  have h2 : opt t a b l ≤ (1-l)*lg ((t-a).choose b) := min_le_right _ _
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_left htotal (mul_nonneg hp hq),
    mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2*t*0.69425 by positivity),
    Nat.cast_nonneg (α := ℝ) t]

private theorem quarter {n k : ℕ} (hk : k ≤ n) :
    lg (n.choose k) ≤ k * 2 + ((n:ℝ)-k) * 0.415038 := by
  have h := tangent hk (p := 1/4) (q := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [lg_one_quarter] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lg_three_quarters
    (sub_nonneg.mpr (by exact_mod_cast hk))))

private theorem harmonic (hl : 1/2 ≤ l) (hl' : l ≤ 1) (x y w : ℝ) (hw : 0 ≤ w)
    (h : 0.792481*x + (1-0.792481)*y ≤ w) :
    min (l*x) ((1-l)*y) ≤ (1/2+0.6*(l-1/2))*w := by
  let D := 0.792481*(1-l)+(1-0.792481)*l
  have hd : 0 < D := by unfold D; linarith
  have h1 : l*(1-l) ≤ D*(1-D) := by
    unfold D
    nlinarith [sq_nonneg (1-2*l)]
  have h2 : 1-D ≤ 1/2+0.6*(l-1/2) := by unfold D; linarith
  have hp : 0 ≤ l := by linarith
  have hq : 0 ≤ 1-l := by linarith
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ l*(1-l)*w := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left (min_le_left (l*x) ((1-l)*y)) hq,
        mul_le_mul_of_nonneg_left (min_le_right (l*x) ((1-l)*y)) hp,
        mul_le_mul_of_nonneg_left h (mul_nonneg hp hq)]
    _ ≤ D*(1-D)*w := mul_le_mul_of_nonneg_right h1 hw
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2 hw) hd.le

theorem cheap_low (hab : a+b ≤ t) (hl : 1/2 ≤ l) (hl' : l ≤ 1)
    (hat : (a:ℝ) ≤ 0.2*t + 2) : opt t a b l ≤ low l * t + 3 := by
  have ha := quarter (k := a) (n := t-b) (by omega)
  have hb := quarter (k := b) (n := t-a) (by omega)
  rw [Nat.cast_sub (show b ≤ t by omega)] at ha
  rw [Nat.cast_sub (show a ≤ t by omega)] at hb
  unfold opt low
  have h0 := Nat.cast_nonneg (α := ℝ) t
  apply (harmonic hl hl' _ _ (0.649023*t + 3) (by positivity)
    (by linarith only [ha,hb,hat,h0])).trans
  linarith

theorem cheap_high (hab : a+b ≤ t) (hl' : l ≤ 1)
    (hat : 0.35*(t:ℝ) ≤ a) : opt t a b l ≤ high l * t := by
  have hb := lg_choose_le (k := b) (n := t-a) (by omega)
  rw [Nat.cast_sub (show a ≤ t by omega)] at hb
  have h : lg ((t-a).choose b) ≤ 0.65*t := by linarith
  apply (min_le_right _ _).trans
  unfold high
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem low_ok (hl : 1/2 ≤ l) (hl' : l ≤ 0.536) : 0 ≤ low l ∧ low l ≤ rate := by
  unfold low rate
  constructor <;> linarith

theorem high_ok (hl : 1/2 ≤ l) (hl' : l ≤ 0.536) : 0 ≤ high l ∧ high l ≤ rate := by
  unfold high rate
  constructor <;> linarith

end
end MultilinearSharing.LocalRate
end

/-! ## LocalInterpolation -/
section
/-! Interpolation in both orientations, including empty and overfull profiles. -/
namespace MultilinearSharing.LocalRate
open Finset Polynomial
noncomputable section

variable {Z K : Type} [Field K] [Fintype Z] [PartialOrder Z] [DecidableEq Z]

def point (K : Type) [Field K] (_ : Fin 1) (x z : Z) := if x = z then (1:K) else 0

omit [Fintype Z] [PartialOrder Z] in
theorem single (x z : Z) :
    form (point K) (fun _ _ => 1) x z = fun y => if x = y then (1:K) else 0 := by
  ext
  simp [form,point]

theorem trivial_works (K : Type) [Field K] (X Y : Z → Prop)
    (h : ∀ x y, X x → Y y → x ≤ y → x = y) : Works K X Y 1 1 := by
  refine ⟨point K, fun _ _ => 1, point K, fun _ _ => 1, ?_⟩
  intro x y hx hy
  rw [single,single]
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · intro z hz
    by_cases he : x=z
    · exact he.le
    · simp [he] at hz
  · intro z hz
    by_cases he : y=z
    · exact he.ge
    · simp [he] at hz
  · intro hxy
    rw [h x y hx hy hxy]

variable {t a b : ℕ}
abbrev Cube (t : ℕ) := Finset (Fin t)

def neg (t : ℕ) : Cube t ≃ Cube t :=
  ⟨fun x => xᶜ, fun x => xᶜ, compl_compl, compl_compl⟩

theorem neg_order (x y : Cube t) : neg t x ≤ neg t y ↔ y ≤ x := compl_le_compl_iff_le

def row (t a : ℕ) (x : Cube t) := x.card = a
def col (t b : ℕ) (y : Cube t) := yᶜ.card = b

theorem col_card {y : Cube t} (hy : col t b y) : y.card = t-b := by
  have h := card_compl (yᶜ)
  rw [compl_compl, Fintype.card_fin] at h
  exact h.trans (congrArg (fun c => t-c) hy)

theorem lagrange (ξ : Cube t ↪ K) (h : a+b ≤ t) :
    Works K (row t a) (col t b) 1 ((t-b).choose a) := by
  let n := (t-b).choose a
  have npos : 0 < n := Nat.choose_pos (by omega)
  let s := fun y : Cube t => powersetCard a y
  let B := fun (i : Fin n) (y z : Cube t) =>
    if z ∈ s y then (Lagrange.basis (s y) ξ z).coeff i.val else 0
  let v := fun (i : Fin n) (x : Cube t) => ξ x ^ i.val
  refine ⟨point K, fun _ _ => 1, B, v, ?_⟩
  intro x y hx hy
  have hcard : (s y).card = n := by rw [show s y = powersetCard a y from rfl,
    card_powersetCard, col_card hy]
  have hn := card_pos.mp (hcard.symm ▸ npos : 0 < (s y).card)
  have hi : Set.InjOn ξ ↑(s y) := ξ.injective.injOn
  have he : form B v y x =
      fun z => if z ∈ s y then eval (ξ x) (Lagrange.basis (s y) ξ z) else 0 := by
    ext z
    by_cases hz : z ∈ s y
    · have hd : (Lagrange.basis (s y) ξ z).natDegree < n := by
        rw [Lagrange.natDegree_basis hi hz, hcard]
        omega
      simp only [hz,ite_true, eval_eq_sum_range' hd]
      simp only [form,B,v,hz,ite_true]
      exact Fin.sum_univ_eq_sum_range (fun i => (Lagrange.basis (s y) ξ z).coeff i * ξ x ^ i) n
    · simp [form,B,hz]
  rw [single,he]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_ite_mem, univ_inter, ← eval_finsetSum, Lagrange.sum_basis hi hn, eval_one]
  · intro z hz
    by_cases hxz : x=z
    · exact hxz.le
    · simp [hxz] at hz
  · intro z hz
    by_cases hz' : z ∈ s y
    · exact (mem_powersetCard.mp hz').1
    · simp [hz'] at hz
  · intro hxy
    have hx' : x ∈ s y := mem_powersetCard.mpr ⟨hxy,hx⟩
    ext z
    by_cases hxz : x=z
    · subst z
      simp [hx',Lagrange.eval_basis_self hi hx']
    · simp [hxz,Lagrange.eval_basis_of_ne (Ne.symm hxz) hx']

theorem turn (ξ : Cube t ↪ K) (h : a+b ≤ t) :
    Works K (row t a) (col t b) ((t-a).choose b) 1 := by
  have g := (lagrange ξ (a := b) (b := a) (by omega)).flip (neg t) neg_order
  apply g.restrict
  · intro x hx
    change xᶜᶜ.card = a
    rwa [compl_compl]
  · exact fun _ hy => hy

def price (l : ℝ) (p q : ℕ) := (1-l)*lg p + l*lg q

theorem select (ξ : Cube t ↪ K) (a b : ℕ) (l d : ℝ)
    (hd : 0 ≤ d) (ho : a+b ≤ t → opt t a b l ≤ d) :
    ∃ p q, Works K (row t a) (col t b) p q ∧ 0 < p ∧ 0 < q ∧
      p ≤ 2^t ∧ q ≤ 2^t ∧ price l p q ≤ d := by
  have h1 : 1 ≤ 2^t := Nat.one_le_two_pow
  by_cases h : a+b ≤ t
  · rcases le_total (l * lg ((t-b).choose a)) ((1-l) * lg ((t-a).choose b)) with hs|hs
    · refine ⟨1, _, lagrange ξ h, by decide, Nat.choose_pos (by omega), h1,
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
      simpa [price,lg_one,opt,min_eq_left hs] using ho h
    · refine ⟨_, 1, turn ξ h, Nat.choose_pos (by omega), by decide,
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)), h1, ?_⟩
      simpa [price,lg_one,opt,min_eq_right hs] using ho h
  · refine ⟨1,1,trivial_works K _ _ ?_,by decide,by decide,h1,h1,by simpa [price,lg_one]⟩
    intro x y hx hy hxy
    have h1' := card_le_card hxy
    have h2' := col_card hy
    have h3' : b ≤ t := by
      rw [← show yᶜ.card = b from hy]
      simpa only [Fintype.card_fin] using card_le_univ (yᶜ)
    unfold row at hx
    omega

end
end MultilinearSharing.LocalRate
end

/-! ## LocalCover -/
section
/-! The arbitrary-profile partition cover, including empty parts. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

private theorem regular {A B : Type} [Fintype A] [Fintype B]
    (p : B → A → Prop) [∀ u x, Decidable (p u x)] {g : ℕ}
    (hcol : ∀ u, Fintype.card {x // p u x} = g)
    (hrow : ∀ x y, ∃ e : B ≃ B, ∀ u, p u x ↔ p (e u) y) (x : A) :
    Fintype.card {u // p u x} * Fintype.card A = g * Fintype.card B := by
  have h (y : A) : Fintype.card {u // p u x} = Fintype.card {u // p u y} := by
    obtain ⟨e,he⟩ := hrow x y
    exact Fintype.card_congr (e.subtypeEquiv he)
  calc
    _ = ∑ _y : A, Fintype.card {u // p u x} := by simp [mul_comm]
    _ = ∑ y : A, Fintype.card {u // p u y} := sum_congr rfl (fun y _ => h y)
    _ = ∑ u : B, Fintype.card {y // p u y} := by
      simp_rw [Fintype.card_subtype,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hcol,mul_comm]

variable {s t a c d : ℕ}

abbrev Slice (t a : ℕ) := {x : Cube t // x.card = a}

theorem slice_card (t a : ℕ) : Fintype.card (Slice t a) = t.choose a := by
  have he : (univ : Finset (Cube t)).filter (fun x => x.card = a) =
      powersetCard a univ := by ext; simp
  change Fintype.card {x : Cube t // x.card = a} = _
  rw [Fintype.card_subtype,he,card_powersetCard,card_univ,Fintype.card_fin]

def rename {X Y : Type} (e : X ≃ Y) : Finset X ≃o Finset Y :=
  ⟨e.finsetCongr, fun {_ _} => map_subset_map⟩

theorem rename_card {X Y : Type} (e : X ≃ Y) (x : Finset X) : (rename e x).card = x.card :=
  Finset.card_map _

private theorem same_orbit (x y : Slice t a) :
    ∃ w : Equiv.Perm (Fin t), rename w y.val = x.val := by
  have h : Fintype.card ↥y.val = Fintype.card ↥x.val := by simp [y.property,x.property]
  let e : ↥y.val ≃ ↥x.val := Fintype.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact e.extendSubtype_mem j hj
  · rw [rename_card,y.property,x.property]

def parts (ht : t = s+a) : Cube t ≃o Cube s × Cube a :=
  (rename ((finCongr ht).trans finSumFinEquiv.symm)).trans Finset.sumEquiv

theorem parts_card (ht : t = s+a) (x : Cube t) :
    (parts ht x).1.card + (parts ht x).2.card = x.card := by
  let f := (finCongr ht).trans finSumFinEquiv.symm
  have h := Finset.sumEquiv.symm_apply_apply (rename f x)
  rw [Finset.sumEquiv_symm_apply] at h
  change (Finset.sumEquiv (rename f x)).1.card + (Finset.sumEquiv (rename f x)).2.card = _
  rw [← Finset.card_disjSum,h,rename_card]

variable {u : ℕ}

private def hits (ht : t = s+u) (c d : ℕ) (w : Equiv.Perm (Fin t)) (x : Slice t (c+d)) :=
  let z := parts ht (rename w x.val)
  z.1.card = c ∧ z.2.card = d

private theorem hits_card (ht : t = s+u) (c d : ℕ) (w : Equiv.Perm (Fin t))
    [∀ x, Decidable (hits ht c d w x)] :
    Fintype.card {x // hits ht c d w x} = s.choose c * u.choose d := by
  let e := (rename w).trans (parts ht)
  have hh (y : Slice s c × Slice u d) : (e.symm (y.1.val,y.2.val)).card = c+d := by
    have h := parts_card ht (rename w (e.symm (y.1.val,y.2.val)))
    rw [rename_card] at h
    change (e (e.symm _)).1.card + (e (e.symm _)).2.card = _ at h
    rw [e.apply_symm_apply, y.1.property,y.2.property] at h
    exact h.symm
  have hback (y : Slice s c × Slice u d) :
      hits ht c d w ⟨e.symm (y.1.val,y.2.val),hh y⟩ := by
    change (e (e.symm _)).1.card = c ∧ (e (e.symm _)).2.card = d
    rw [e.apply_symm_apply]
    exact ⟨y.1.property,y.2.property⟩
  let f : {x // hits ht c d w x} ≃ Slice s c × Slice u d :=
    { toFun := fun x => (⟨(e x.val.val).1,x.property.1⟩,⟨(e x.val.val).2,x.property.2⟩)
      invFun := fun y => ⟨⟨_,hh y⟩,hback y⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (e.symm_apply_apply x.val.val))
      right_inv := fun y => Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }
  rw [Fintype.card_congr f, Fintype.card_prod,slice_card,slice_card]

theorem partition_cover (ht : t = s+u) (hc : c ≤ s) (hd : d ≤ u) :
    ∃ m : ℕ, 0 < m ∧ m * (s.choose c * u.choose d) ≤ (t+2) * t.choose (c+d) ∧
      ∃ f : Fin m → Cube t ≃o Cube s × Cube u,
        ∀ x, row t (c+d) x → ∃ i, row s c (f i x).1 ∧ row u d (f i x).2 := by
  classical
  let p := hits ht c d
  have hcol : ∀ w, Fintype.card {x // p w x} = s.choose c * u.choose d :=
    fun w => hits_card ht c d w
  have hrow (x y : Slice t (c+d)) :
      ∃ e : Equiv.Perm (Equiv.Perm (Fin t)), ∀ w, p w x ↔ p (e w) y := by
    obtain ⟨v,hv⟩ := same_orbit x y
    refine ⟨Equiv.mulRight v,?_⟩
    intro w
    have hw : rename (w * v) y.val = rename w x.val := by
      rw [← hv]
      change _ = Finset.map w.toEmbedding (Finset.map v.toEmbedding _)
      rw [Finset.map_map]
      rfl
    change hits ht c d w x ↔ hits ht c d (w * v) y
    unfold hits
    rw [hw]
  have hg : s.choose c * u.choose d ≤ Fintype.card (Slice t (c+d)) := by
    rw [← hcol 1]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hs : Fintype.card (Slice t (c+d)) ≤ 2^t := by
    rw [slice_card]
    exact Nat.choose_le_two_pow _ _
  obtain ⟨m,hm,hm',g,hg'⟩ := cover_count p
    (Nat.mul_pos (Nat.choose_pos hc) (Nat.choose_pos hd)) hg hs (regular p hcol hrow)
  rw [slice_card] at hm'
  refine ⟨m,hm,hm',fun i => (rename (g i)).trans (parts ht),?_⟩
  intro x hx
  exact hg' ⟨x,hx⟩

end
end MultilinearSharing.LocalRate
end

/-! ## LocalMiddle -/
section
/-! Two tangents control the splitting loss. Rounding into multiples of
twenty allows us to use the exact binomial mode in each part. -/
namespace MultilinearSharing.LocalRate
noncomputable section

variable {j i a b m : ℕ} {l : ℝ}

theorem split_weights {n a : ℕ} (hl : 4*n < a) (hh : a < 7*n) :
    ∃ j i b : ℕ, n = j+i ∧ a = b+7*i ∧ 4*j ≤ b ∧ b ≤ 4*j+2 ∧ b ≤ 20*j := by
  let j := (7*n-a+2)/3
  exact ⟨j, n-j, a-7*(n-j), by unfold j; omega, by unfold j; omega,
    by unfold j; omega, by unfold j; omega, by unfold j; omega⟩

private theorem low_mass (ha : 4*j ≤ b) (hb : b ≤ 4*j+2) (hc : b ≤ 20*j) :
    0.721927*(20*j) ≤ lg ((20*j).choose b) + lg (20*j+1) := by
  have hk : 4*j ≤ 20*j := by omega
  have h := lower_choose hk (p := 0.2) (q := 0.8) (by norm_num)
    (by norm_num) (by norm_num) (by push_cast; ring)
  push_cast at h
  have hmono : (20*j).choose (4*j) ≤ (20*j).choose b := by
    by_cases hr : 4*j = b
    · rw [hr]
    have h1 := Nat.choose_le_succ_of_lt_half_left (n := 20*j) (r := 4*j) (by omega)
    rcases (show b = 4*j+1 ∨ b = 4*j+2 by omega) with h'|h' <;> rw [h']
    · exact h1
    · exact h1.trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have h2 := lg_mono (show (0:ℝ) < (20*j).choose (4*j) by exact_mod_cast Nat.choose_pos hk)
    (show ((20*j).choose (4*j) : ℝ) ≤ (20*j).choose b by exact_mod_cast hmono)
  have h3 := Nat.cast_nonneg (α := ℝ) j
  linarith only [h,h2,mul_le_mul_of_nonneg_right lg_low h3,mul_le_mul_of_nonneg_right lg_lowc h3]

private theorem high_mass (i : ℕ) :
    0.93406675*(20*i) ≤ lg ((20*i).choose (7*i)) + lg (20*i+1) := by
  have h := lower_choose (show 7*i ≤ 20*i by omega) (p := 0.35) (q := 0.65)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
  push_cast at h
  have h3 := Nat.cast_nonneg (α := ℝ) i
  linarith only [h,mul_le_mul_of_nonneg_right lg_high h3,mul_le_mul_of_nonneg_right lg_highc h3,h3]

private theorem endpoint {n k : ℕ} (h : k ≤ n)
    {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ 1)
    (hx : -x ≤ lg p) (hy : -y ≤ lg q) :
    lg (n.choose k) ≤ k*x + ((n:ℝ)-k)*y := by
  apply (tangent h hp hq hs).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (by exact_mod_cast h)))

private theorem two_prices (hl : 1/2 ≤ l) (hh : l ≤ 0.536)
    (hb : b ≤ 4*j+2) (hc : b ≤ 20*j) :
    lg ((20*(j+i)).choose (b+7*i)) + low l * (20*j) + high l * (20*i)
    ≤ rate * (20*(j+i)) + 4 + 0.721927*(20*j) + 0.93406675*(20*i) := by
  have hk : b+7*i ≤ 20*(j+i) := by omega
  have h0 := endpoint hk (by norm_num) (by norm_num) (by norm_num) lg_a lg_ac
  have h1 := endpoint hk (by norm_num) (by norm_num) (by norm_num) lg_b lg_bc
  have hb' : (b:ℝ) ≤ 4*j+2 := by exact_mod_cast hb
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hi := Nat.cast_nonneg (α := ℝ) i
  let f := fun s => lg ((20*(j+i)).choose (b+7*i)) + low s * (20*j) + high s * (20*i) -
    (rate * (20*(j+i)) + 4 + 0.721927*(20*j) + 0.93406675*(20*i))
  push_cast at h0 h1
  have h2 : f (1/2) ≤ 0 := by unfold f rate low high; linarith only [h0,hb',hj,hi]
  have h3 : f 0.536 ≤ 0 := by unfold f rate low high; linarith only [h1,hb',hj,hi]
  apply sub_nonpos.mp
  change f l ≤ 0
  have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h2
  have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h3
  unfold f low high at *
  linarith only [h4,h5]

theorem middle (hl : 1/2 ≤ l) (hh : l ≤ 0.536) (ha : 4*j ≤ b)
    (hb : b ≤ 4*j+2) (hc : b ≤ 20*j) (hm : 0 < m)
    (hcard : m * (((20*j).choose b) * ((20*i).choose (7*i)))
      ≤ (20*(j+i)+2) * ((20*(j+i)).choose (b+7*i))) :
    lg m + low l * (20*j) + high l * (20*i)
    ≤ rate * (20*(j+i)) + 4 + 3*lg (20*(j+i)+2) := by
  have hb1 := Nat.choose_pos hc
  have hb2 := Nat.choose_pos (show 7*i ≤ 20*i by omega)
  have hb3 := Nat.choose_pos (show b+7*i ≤ 20*(j+i) by omega)
  have h := lg_mono (show (0:ℝ) < ((m * ((20*j).choose b * (20*i).choose (7*i)) : ℕ):ℝ)
    by positivity) (by exact_mod_cast hcard :
      ((m * ((20*j).choose b * (20*i).choose (7*i)) : ℕ):ℝ)
      ≤ (((20*(j+i)+2) * ((20*(j+i)).choose (b+7*i)) : ℕ):ℝ))
  push_cast at h
  unfold lg at h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)] at h
  have hj := lg_mono (by positivity) (show (20:ℝ)*j+1 ≤ 20*(j+i)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hi := lg_mono (by positivity) (show (20:ℝ)*i+1 ≤ 20*(j+i)+2 by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h1 := low_mass ha hb hc
  have h2 := high_mass i
  have h3 := two_prices (i:=i) hl hh hb hc
  unfold lg at *
  linarith only [h,hj,hi,h1,h2,h3]

end
end MultilinearSharing.LocalRate
end

/-! ## LocalJoin -/
section
/-! The costs of separate expansions add across a disjoint rectangular cover. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

variable {K Z : Type} [Field K] [Fintype Z] [PartialOrder Z]
variable {X Y : Z → Prop}

def Combined {n : ℕ} (X Y : Z → Prop) (xs ys : Fin n → Z → Prop) : Prop :=
  ∀ x y, X x → Y y → ∃! i, xs i x ∧ ys i y

omit [Fintype Z] [PartialOrder Z] in
private theorem concatenate {n : ℕ} (f : Fin n → ℕ) (xs ys : Fin n → Z → Prop)
    (A : ∀ i, Fin (f i) → Z → Z → K) (b : ∀ i, Fin (f i) → Z → K) :
    ∃ (A' : Fin (∑ i, f i) → Z → Z → K) (b' : Fin (∑ i, f i) → Z → K),
      ∀ i x y, xs i x → ys i y → (∀ j, xs j x → ys j y → j = i) →
        form A' b' x y = form (A i) (b i) x y := by
  classical
  let e : (Σ i, Fin (f i)) ≃ Fin (∑ i, f i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let U := fun (ij : Σ i, Fin (f i)) (x z : Z) =>
    if xs ij.1 x then A ij.1 ij.2 x z else 0
  let V := fun (ij : Σ i, Fin (f i)) (y : Z) =>
    if ys ij.1 y then b ij.1 ij.2 y else 0
  refine ⟨U ∘ e.symm, V ∘ e.symm, ?_⟩
  intro i x y hx hy hu
  ext z
  unfold form
  rw [← e.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  unfold U V
  rw [Finset.sum_eq_single i]
  · simp [hx,hy]
  · intro j _ hne
    by_cases h : xs j x
    · have h' : ¬ys j y := fun hy' => hne (hu j h hy')
      simp [h']
    · simp [h]
  · simp

theorem Works.join {n : ℕ} {xs ys : Fin n → Z → Prop} {p q : Fin n → ℕ}
    (h : ∀ i, Works K (xs i) (ys i) (p i) (q i)) (hc : Combined X Y xs ys) :
    Works K X Y (∑ i, p i) (∑ i, q i) := by
  unfold Works at h
  choose A u B v H using h
  obtain ⟨A',u',ha⟩ := concatenate p xs ys A u
  obtain ⟨B',v',hb⟩ := concatenate q ys xs B v
  refine ⟨A',u',B',v',?_⟩
  intro x y hx hy
  obtain ⟨i,⟨hx',hy'⟩,hu⟩ := hc x y hx hy
  rw [ha i x y hx' hy' (fun j a b => hu j ⟨a,b⟩),hb i y x hy' hx' (fun j b a => hu j ⟨a,b⟩)]
  exact H i x y hx' hy'

end
end MultilinearSharing.LocalRate
end

/-! ## LocalPlan -/
section
/-! A partition tree records a rectangular refinement at each node.
The integer w is the product of branching factors on the path so far. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

variable {K Z : Type} [Field K] [Fintype Z] [PartialOrder Z]

inductive Plan (K Z : Type) [Field K] [Fintype Z] [PartialOrder Z] (l b R : ℝ) :
    ℕ → (Z → Prop) → (Z → Prop) → Prop where
  | leaf {w p q : ℕ} {X Y : Z → Prop} (hp : 0 < p) (hq : 0 < q) (g : Works K X Y p q)
      (hl : price l p q + lg w ≤ b) (hP : lg p + lg w ≤ R) (hQ : lg q + lg w ≤ R) :
      Plan K Z l b R w X Y
  | fork {w m : ℕ} {X Y : Z → Prop} {xs ys : Fin m → Z → Prop} (hm : 0 < m)
      (hc : Combined X Y xs ys)
      (child : ∀ i, Plan K Z l b R (w*m) (xs i) (ys i)) : Plan K Z l b R w X Y

variable {X Y : Z → Prop} {m w : ℕ} {l b R : ℝ}

theorem Plan.flip (h : Plan K Z l b R w X Y) (e : Z ≃ Z) (he : ∀ a c, e a ≤ e c ↔ c ≤ a) :
    Plan K Z (1-l) b R w (fun x => Y (e x)) (fun y => X (e y)) := by
  induction h with
  | leaf hp hq g hl hP hQ =>
    apply Plan.leaf hq hp (g.flip e he) _ hQ hP
    unfold price at *
    linarith
  | @fork w m X Y xs ys hm hc child ih =>
    apply Plan.fork hm _ ih
    intro x y hx hy
    obtain ⟨i,⟨hi,hj⟩,hu⟩ := hc (e y) (e x) hy hx
    exact ⟨i,⟨hj,hi⟩,fun j h => hu j ⟨h.2,h.1⟩⟩

theorem Plan.byRows (hm : 0 < m) (f : Z → Fin m)
    (h : ∀ i, Plan K Z l b R (w*m) (fun x => X x ∧ f x = i) Y) :
    Plan K Z l b R w X Y := by
  apply Plan.fork hm _ h
  exact fun x y hx hy => ⟨f x,⟨⟨hx,rfl⟩,hy⟩,fun _ h' => h'.1.2.symm⟩

theorem Plan.byCols (hm : 0 < m) (f : Z → Fin m)
    (h : ∀ i, Plan K Z l b R (w*m) X (fun y => Y y ∧ f y = i)) :
    Plan K Z l b R w X Y := by
  apply Plan.fork hm _ h
  exact fun x y hx hy => ⟨f y,⟨hx,⟨hy,rfl⟩⟩,fun _ h' => h'.2.2.symm⟩

theorem lg_product {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    lg ((u*v:ℕ) : ℝ) = lg u + lg v := by
  rw [Nat.cast_mul, lg, Real.logb_mul (by positivity) (by positivity)]

theorem price_product {p q r s : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    price l (p*r) (q*s) = price l p q + price l r s := by
  unfold price
  rw [lg_product hp hr, lg_product hq hs]
  ring

def width (t : ℕ) : ℝ := lg (t+2)
def budget (t : ℕ) : ℝ := rate*t + 7 + 7*width t
def cap (t : ℕ) : ℝ := 2*t + 5*width t

variable {t a : ℕ} {U V : Cube t → Prop}

theorem width_nonneg (t : ℕ) : 0 ≤ width t :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])

theorem lg_bump (ha : a ≤ t) : lg ((a+1:ℕ) : ℝ) ≤ width t := by
  apply lg_mono (by positivity)
  exact_mod_cast (show a+1 ≤ t+2 by omega)

theorem Plan.finish {p q : ℕ} (g : Works K U V p q) (hp : 0 < p) (hq : 0 < q)
    (htp : p ≤ 2^t) (htq : q ≤ 2^t) (hw : lg w ≤ t + 5*width t)
    (hpq : price l p q + lg w ≤ budget t) :
    Plan K (Cube t) l (budget t) (cap t) w U V := by
  have hh {r : ℕ} (hr : 0 < r) (hrt : r ≤ 2^t) : lg r + lg w ≤ cap t := by
    have hh := lg_mono (by exact_mod_cast hr) (show (r:ℝ) ≤ 2^t by exact_mod_cast hrt)
    rw [lg_pow_two] at hh
    unfold cap
    linarith
  exact .leaf hp hq g hpq (hh hp htp) (hh hq htq)

theorem coarse (ha : a ≤ t) (hm : 0 < m) (hm' : m ≤ (t+2)*t.choose a) :
    lg m ≤ width t + t := by
  have h := lg_mono (by exact_mod_cast hm)
    (show (m:ℝ) ≤ (t+2)*(t.choose a : ℝ) by exact_mod_cast hm')
  have hp := Nat.choose_pos ha
  unfold lg at h
  rw [Real.logb_mul (by positivity) (by positivity)] at h
  exact h.trans (add_le_add le_rfl (lg_choose_le ha))

def weight (x : Cube t) : Fin (t+1) :=
  ⟨x.card, Nat.lt_succ_of_le (by simpa using card_le_univ x)⟩
def cweight (y : Cube t) : Fin (t+1) := weight yᶜ

theorem row_of_weight {x : Cube t} {i : Fin (t+1)} (h : weight x = i) : row t i.val x :=
  congrArg Fin.val h
theorem col_of_weight {y : Cube t} {i : Fin (t+1)} (h : cweight y = i) : col t i.val y :=
  congrArg Fin.val h

theorem easy_plan (ξ : Cube t ↪ K) (hrow : ∀ x, U x → row t a x)
    (ho : ∀ b, a+b ≤ t → opt t a b l ≤ rate*t + 3) :
    Plan K (Cube t) l (budget t) (cap t) (1*(t+1)) U V := by
  apply Plan.byCols (Nat.succ_pos t) cweight
  intro i
  obtain ⟨p,q,g,hp,hq,hp',hq',hd⟩ := select ξ a i.val l (rate*t+3)
    (by unfold rate; positivity) (ho i.val)
  apply Plan.finish (g.restrict hrow (fun _ h => col_of_weight h.2)) hp hq hp' hq'
  · rw [one_mul,lg_product (Nat.succ_pos _) (Nat.succ_pos _)]
    linarith [lg_bump (le_refl t), width_nonneg t, Nat.cast_nonneg (α := ℝ) t]
  · rw [one_mul,lg_product (Nat.succ_pos _) (Nat.succ_pos _)]
    unfold budget
    linarith [lg_bump (le_refl t),width_nonneg t]

end
end MultilinearSharing.LocalRate
end

/-! ## LocalSegment -/
section
/-! Segment strategy for all prices. The split can be chosen using only
the row, before asking either of the two column weights. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

variable {K : Type} [Field K] [Fintype K] {t n m j i b a : ℕ} {l : ℝ}

omit [Field K] in
theorem names (h : 2^t ≤ Fintype.card K) : Nonempty (Cube t ↪ K) :=
  Function.Embedding.nonempty_of_card_le (by simpa [Cube,Fintype.card_finset] using h)

private theorem split_leaf {U V : Cube t → Prop} (ht : t = 20*(j+i))
    (hK : 2^t ≤ Fintype.card K) (hl : 1/2 ≤ l) (hh : l ≤ 0.536)
    (ha : 4*j ≤ b) (hb : b ≤ 4*j+2) (hc : b ≤ 20*j) (hm : 0 < m)
    (hcard : m*((20*j).choose b * (20*i).choose (7*i)) ≤ (t+2)*t.choose (b+7*i))
    (e : Cube t ≃o Cube (20*j) × Cube (20*i))
    (hx : ∀ x, U x → row (20*j) b (e x).1 ∧ row (20*i) (7*i) (e x).2) :
    Plan K (Cube t) l (budget t) (cap t) (1*(t+1)*m) U V := by
  apply Plan.byCols (Nat.succ_pos (20*j)) (fun y => cweight (e y).1)
  intro c
  apply Plan.byCols (Nat.succ_pos (20*i)) (fun y => cweight (e y).2)
  intro d
  have h1 : 20*j ≤ t := by omega
  have h2 : 20*i ≤ t := by omega
  obtain ⟨ξ⟩ := names ((Nat.pow_le_pow_right (by decide) h1).trans hK)
  obtain ⟨ζ⟩ := names ((Nat.pow_le_pow_right (by decide) h2).trans hK)
  have hb' : (b:ℝ) ≤ 0.2*((20*j:ℕ) : ℝ)+2 := by
    push_cast
    linarith [show (b:ℝ) ≤ 4*j+2 by exact_mod_cast hb]
  obtain ⟨p,q,g,hp,hq,htp,htq,hpq⟩ := select ξ b c.val l (low l * (20*j:ℕ) + 3)
    (by have := (low_ok hl hh).1; positivity)
    (fun h => cheap_low h hl (by linarith) hb')
  obtain ⟨r,s,g',hr,hs,htr,hts,hrs⟩ := select ζ (7*i) d.val l (high l * (20*i:ℕ))
    (by have := (high_ok hl hh).1; positivity)
    (fun h => cheap_high h (by linarith) (by push_cast; linarith))
  have hsum : t = 20*j+20*i := by omega
  have hp' : p*r ≤ 2^t := by rw [hsum,pow_add]; exact Nat.mul_le_mul htp htr
  have hq' : q*s ≤ 2^t := by rw [hsum,pow_add]; exact Nat.mul_le_mul htq hts
  have hlog := lg_bump (le_refl t)
  have hlog1 := lg_bump h1
  have hlog2 := lg_bump h2
  have hw : lg ((1*(t+1)*m*(20*j+1)*(20*i+1) : ℕ) : ℝ) ≤ lg m + 3*width t := by
    rw [one_mul,lg_product (by positivity) (by positivity),
      lg_product (by positivity) (by positivity),lg_product (by positivity) hm]
    linarith
  have hwid := width_nonneg t
  refine Plan.finish (((g.prod g').pull e).restrict hx
    (fun y h => ⟨col_of_weight h.1.2,col_of_weight h.2⟩)) (Nat.mul_pos hp hr)
    (Nat.mul_pos hq hs) hp' hq' ?_ ?_
  · have hk := Nat.mul_pos (Nat.choose_pos hc) (Nat.choose_pos (show 7*i ≤ 20*i by omega))
    have hbc := coarse (show b+7*i ≤ t by omega) hm ((Nat.le_mul_of_pos_right m hk).trans hcard)
    linarith
  · have hm' : lg m + low l * ((20*j:ℕ) : ℝ) + high l * ((20*i:ℕ) : ℝ)
        ≤ rate*t + 4 + 3*width t := by
      rw [ht] at hcard ⊢
      unfold width
      push_cast
      exact middle hl hh ha hb hc hm hcard
    rw [price_product hp hq hr hs]
    unfold budget
    linarith only [hm',hpq,hrs,hw,hwid]

private theorem split_plan {U V : Cube t → Prop} (ht : t = 20*(j+i))
    (hK : 2^t ≤ Fintype.card K) (hl : 1/2 ≤ l) (hh : l ≤ 0.536)
    (ha : 4*j ≤ b) (hb : b ≤ 4*j+2) (hc : b ≤ 20*j)
    (hU : ∀ x, U x → row t (b+7*i) x) :
    Plan K (Cube t) l (budget t) (cap t) (1*(t+1)) U V := by
  classical
  obtain ⟨m,hm,hcard,f,hf⟩ :=
    partition_cover (show t = 20*j+20*i by omega) hc (show 7*i ≤ 20*i by omega)
  let pick := fun x : Cube t => if h : U x then Classical.choose (hf x (hU x h)) else ⟨0,hm⟩
  apply Plan.byRows hm pick
  intro r
  refine split_leaf ht hK hl hh ha hb hc hm hcard (f r) ?_
  intro x hx
  rw [← hx.2]
  dsimp only [pick]
  simp only [hx.1, dite_true]
  exact Classical.choose_spec (hf x (hU x hx.1))

theorem half (hK : 2^(20*n) ≤ Fintype.card K) (hl : 1/2 ≤ l) (hl' : l ≤ 1) :
    Plan K (Cube (20*n)) l (budget (20*n)) (cap (20*n)) 1 (fun _ => True) (fun _ => True) := by
  obtain ⟨ξ⟩ := names hK
  apply Plan.byRows (Nat.succ_pos (20*n)) weight
  intro a
  have hrow : ∀ x : Cube (20*n), True ∧ weight x = a → row (20*n) a.val x :=
    fun _ h => row_of_weight h.2
  by_cases hh : 0.536 ≤ l
  · apply easy_plan ξ hrow
    intro b hb
    linarith [far hb hh hl']
  have hh' := (not_le.mp hh).le
  by_cases ha : a.val ≤ 4*n
  · apply easy_plan ξ hrow
    intro b hb
    have h : (a.val:ℝ) ≤ 0.2*((20*n:ℕ) : ℝ) + 2 := by
      push_cast
      linarith [show (a.val:ℝ) ≤ 4*n by exact_mod_cast ha]
    exact (cheap_low hb hl hl' h).trans
      (add_le_add (mul_le_mul_of_nonneg_right (low_ok hl hh').2 (by positivity)) le_rfl)
  by_cases ha' : 7*n ≤ a.val
  · apply easy_plan ξ hrow
    intro b hb
    have h : 0.35*((20*n:ℕ) : ℝ) ≤ a.val := by
      push_cast
      linarith [show (7:ℝ)*n ≤ a.val by exact_mod_cast ha']
    apply (cheap_high hb hl' h).trans
    exact le_trans (mul_le_mul_of_nonneg_right (high_ok hl hh').2 (by positivity)) (by linarith)
  obtain ⟨j,i,b,hji,he,hb,hb',hc⟩ := split_weights (not_le.mp ha) (not_le.mp ha')
  rw [he] at hrow
  exact split_plan (congrArg (20*·) hji) hK hl hh' hb hb' hc hrow

theorem segment (hK : 2^(20*n) ≤ Fintype.card K) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    Plan K (Cube (20*n)) l (budget (20*n)) (cap (20*n)) 1 (fun _ => True) (fun _ => True) := by
  by_cases hh : 1/2 ≤ l
  · exact half hK hh hl'
  have h := (half (l:=1-l) hK (by linarith) (by linarith)).flip (neg (20*n)) neg_order
  rwa [sub_sub_cancel] at h

end
end MultilinearSharing.LocalRate
end

/-! ## LocalExtend -/
section
/-! Aggregation over a decision tree with different continuations at each leaf. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

private theorem branch_sum {m : ℕ} (hm : 0 < m) (w : ℕ) (p : Fin m → ℕ) (r : ℝ)
    (h : ∀ i, (p i:ℝ)*((w*m:ℕ):ℝ) ≤ r) : ((∑ i, p i : ℕ):ℝ)*w ≤ r := by
  have h' := Finset.sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← Finset.sum_mul, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  push_cast at h' ⊢
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  rwa [mul_assoc,mul_comm r]

private theorem leaf_cost {p r w : ℕ} {b x : ℝ} (hp : 0 < p) (hw : 0 < w)
    (h : (r:ℝ) ≤ 2^(x-b-(lg p + lg w - b))) :
    ((p*r:ℕ):ℝ)*w ≤ (2:ℝ)^x := by
  have h1 : (2:ℝ)^(lg p) = p := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h2 : (2:ℝ)^(lg w) = w := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  rw [Nat.cast_mul]
  calc
    _ ≤ p * (2:ℝ)^(x-b-(lg p + lg w - b))*w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = (2:ℝ)^(lg p) * 2^(x-b-(lg p + lg w - b)) * 2^(lg w) := by rw [h1,h2]
    _ = _ := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      ring

private theorem leaf_sq {b R z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ R) :
    (z-b)^2 ≤ (R+b)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ R+z by linarith) (show 0 ≤ R-z+2*b by linarith)]

variable {K Z W : Type} [Field K] [Fintype Z] [PartialOrder Z] [Fintype W] [PartialOrder W]
variable {l b R x y : ℝ} {w : ℕ} {X Y : Z → Prop}

def All (K W : Type) [Field K] [Fintype W] [PartialOrder W] (x y : ℝ) : Prop :=
  ∃ p q : ℕ, Works K (fun _ : W => True) (fun _ => True) p q ∧
    (p:ℝ) ≤ 2^x ∧ (q:ℝ) ≤ 2^y

theorem Plan.extend (h : Plan K Z l b R w X Y) (hw : 0 < w) (hb : 0 ≤ b)
    (tail : ∀ u v : ℝ, (1-l)*u+l*v ≤ 0 → u^2+v^2 ≤ 2*(R+b)^2 →
      All K W (x-b-u) (y-b-v)) :
    ∃ p q : ℕ, Works K (fun z : Z × W => X z.1) (fun z => Y z.1) p q ∧
      (p:ℝ)*w ≤ 2^x ∧ (q:ℝ)*w ≤ 2^y := by
  induction h with
  | @leaf w p q X Y hp hq g hl hP hQ =>
    have hprice : (1-l)*(lg p+lg w-b)+l*(lg q+lg w-b) ≤ 0 := by
      unfold price at hl
      linarith
    have hsq : (lg p+lg w-b)^2+(lg q+lg w-b)^2 ≤ 2*(R+b)^2 := by
      linarith only [leaf_sq hb (add_nonneg (lg_nat hp) (lg_nat hw)) hP,
        leaf_sq hb (add_nonneg (lg_nat hq) (lg_nat hw)) hQ]
    obtain ⟨r,s,gt,hr,hs⟩ := tail _ _ hprice hsq
    refine ⟨p*r,q*s,(g.prod gt).restrict (fun _ h' => ⟨h',trivial⟩)
      (fun _ h' => ⟨h',trivial⟩),leaf_cost hp hw hr, leaf_cost hq hw hs⟩
  | @fork w m X Y xs ys hm hc child ih =>
    choose p q g hp hq using fun i => ih i (Nat.mul_pos hw hm)
    exact ⟨_,_,Works.join g (fun a c ha hd => hc a.1 c.1 ha hd),
      branch_sum hm w p _ hp, branch_sum hm w q _ hq⟩

end
end MultilinearSharing.LocalRate
end

/-! ## Operators -/
section
/-! Algebra used for multilinear sharing. The selection theorem assumes the
single-factor commutator equations. The rank theorem uses stacked factors. -/
noncomputable section
namespace MultilinearSharing

section Commutators
variable {I Z R : Type} [Ring R]

def act (D : I → R) : List I → R → R
  | [], x => x
  | i::is, x => D i * act D is x - act D is x * D i

lemma act_zero (D : I → R) (s : List I) : act D s 0 = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [act, ih]

lemma act_sum {J : Type} (D : I → R) (s : List I) (T : Finset J) (f : J → R) :
    act D s (∑ j ∈ T, f j) = ∑ j ∈ T, act D s (f j) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [act, ih, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma act_left (D : I → R) (s : List I) (M x : R) (h : ∀ i ∈ s, D i * M = M * D i) :
    act D s (M * x) = M * act D s x := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    rw [act, act, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),
       ← mul_assoc, h i (by simp), mul_assoc, mul_assoc, mul_sub]

variable [DecidableEq Z]
/-- In a duplicate-free word, exactly the matching monomial survives. -/
theorem select_word (D M : I → Z → R)
    (off : ∀ i j, i ≠ j → ∀ a b, D i a * M j b = M j b * D i a)
    (diag : ∀ i a b, D i a * M i b - M i b * D i a = if a=b then 1 else 0)
    (a b : I → Z) (s : List I) (nd : s.Nodup) :
    act (fun j => D j (a j)) s (s.map (fun j => M j (b j))).prod =
    if ∀ i ∈ s, a i = b i then 1 else 0 := by
  induction s with
  | nil => simp [act]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.prod_cons,act,
      act_left _ _ _ _ (fun j hj => off j i (by rintro rfl; exact hi hj) _ _),ih hs]
    by_cases he : ∀ j ∈ s, a j = b j
    · rw [ite_eq_left he, mul_one, diag]
      simp only [List.forall_mem_cons, and_iff_left he]
    · simp [he]

/-- T is the set of accepting tuples for one fixed letter of the last block. -/
theorem select_table [DecidableEq I] [Fintype I] (D M : I → Z → R)
    (off : ∀ i j, i ≠ j → ∀ a b, D i a * M j b = M j b * D i a)
    (diag : ∀ i a b, D i a * M i b - M i b * D i a = if a=b then 1 else 0)
    (s : List I) (nd : s.Nodup) (full : ∀ i, i ∈ s) (T : Finset (I → Z)) (a : I → Z) :
    act (fun j => D j (a j)) s (∑ b ∈ T, (s.map (fun j => M j (b j))).prod) =
      if a ∈ T then 1 else 0 := by
  rw [act_sum]
  have he (b : I → Z) : (∀ i ∈ s, a i = b i) ↔ a = b :=
    ⟨fun h => funext (fun i => h i (full i)), by rintro rfl i _; rfl⟩
  simp only [select_word D M off diag a _ s nd, he]
  simp

/-- One term per position. P is on the left and Q is on the right. -/
def cuts (P Q : I → R) : List I → List R
  | [] => []
  | i::is => (P i - Q i) * (is.map Q).prod :: (cuts P Q is).map (P i * ·)

theorem telescope (P Q : I → R) (s : List I) :
    (cuts P Q s).sum = (s.map P).prod - (s.map Q).prod := by
  induction s with
  | nil => simp [cuts]
  | cons i is ih =>
    have m : ((cuts P Q is).map (P i * ·)).sum = P i * (cuts P Q is).sum := by
      simpa using List.sum_map_mul_left (cuts P Q is) id (P i)
    simp only [cuts, List.sum_cons, List.map_cons, List.prod_cons, m, ih]
    noncomm_ring

theorem cuts_length (P Q : I → R) (s : List I) : (cuts P Q s).length = s.length := by
  induction s <;> simp_all [cuts]
end Commutators

/-- A sum of r separated products factors through a space of dimension rD.
The indices X and Y may themselves include a block coordinate. -/
theorem separated_rank {K X Y J B : Type} [Field K] [Fintype Y] [Fintype J] [Fintype B]
    (U : J → Matrix X B K) (V : J → Matrix B Y K) :
    (∑ j, U j * V j).rank ≤ Fintype.card J * Fintype.card B := by
  let L : Matrix X (J × B) K := Matrix.of fun x k => U k.1 x k.2
  let A : Matrix (J × B) Y K := Matrix.of fun k y => V k.1 k.2 y
  have h : (∑ j, U j * V j) = L * A := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, L, A, Matrix.of_apply]
  rw [h, ← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left L A).trans L.rank_le_card_width

/-- The two-coordinate estimate that controls the accumulated costs. -/
theorem balance_step (x y u v : ℝ) (price : max x 0 * u + max y 0 * v ≤ 0) :
    (max (x+u) 0)^2 + (max (y+v) 0)^2 ≤ (max x 0)^2 + (max y 0)^2 + (u^2+v^2) := by
  have one (a b : ℝ) : (max (a+b) 0)^2 ≤ (max a 0)^2 + 2*max a 0*b + b^2 := by
    calc
      _ ≤ (max a 0 + b)^2 := by
        rcases le_total (a+b) 0 with h|h
        · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
        rw [max_eq_left h]
        exact pow_le_pow_left₀ h (add_le_add_left (le_max_left _ _) _) _
      _ = _ := by ring
  linarith [one x u, one y v]

end MultilinearSharing
end
end

/-! ## LocalBalance -/
section
/-! Choose prices from the positive excess pair. The continuation argument
bounds the total two global expansion lengths, even when subtrees differ. -/
namespace MultilinearSharing.LocalRate
open Finset
noncomputable section

def energy (x y : ℝ) := (max x 0)^2 + (max y 0)^2

private theorem adaptive (x y : ℝ) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ u v, (1-l)*u+l*v ≤ 0 →
      energy (x+u) (y+v) ≤ energy x y + (u^2+v^2) := by
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have hy : 0 ≤ max y 0 := le_max_right _ _
  by_cases h : 0 < max x 0 + max y 0
  · refine ⟨max y 0/(max x 0+max y 0), div_nonneg hy h.le,
      (div_le_one h).mpr (by linarith),?_⟩
    intro u v hp
    apply balance_step
    have h1 := mul_nonpos_of_nonneg_of_nonpos h.le hp
    have h3 : (max x 0+max y 0)*(max y 0/(max x 0+max y 0)) = max y 0 :=
      mul_div_cancel₀ _ h.ne'
    linarith only [h1,congrArg (fun r => r*u) h3,congrArg (fun r => r*v) h3]
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    intro u v _
    apply balance_step
    rw [show max x 0 = 0 by linarith,show max y 0 = 0 by linarith]
    simp

theorem budget_pos (t : ℕ) : 0 ≤ budget t := by
  have := width_nonneg t
  unfold budget rate
  positivity

theorem cap_pos (t : ℕ) : 0 ≤ cap t := by
  have := width_nonneg t
  unfold cap
  positivity

def radius (t : ℕ) := cap t + budget t

variable {K Z W : Type} [Field K] [Fintype Z] [PartialOrder Z] [Fintype W] [PartialOrder W]
variable {x y L : ℝ} {t n : ℕ}

theorem All.pull (h : All K Z x y) (e : W ≃o Z) : All K W x y := by
  obtain ⟨p,q,g,hp,hq⟩ := h
  exact ⟨p,q,g.pull e,hp,hq⟩

private theorem base (K : Type) [Field K] (hL : 0 ≤ L) (h : energy x y ≤ L^2) :
    All K (Cube 0) (L-x) (L-y) := by
  unfold energy at h
  have hx : max x 0 ≤ L := by nlinarith [sq_nonneg (max y 0)]
  have hy : max y 0 ≤ L := by nlinarith [sq_nonneg (max x 0)]
  refine ⟨1,1,trivial_works K _ _ (fun a c _ _ _ => ?_),?_,?_⟩
  · exact Fintype.card_le_one_iff.mp (by simp [Cube]) a c
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by linarith [le_max_left x 0])
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by linarith [le_max_left y 0])

theorem repeated [Fintype K] (hK : 2^(20*n) ≤ Fintype.card K) (k : ℕ) (hL : 0 ≤ L)
    (h : energy x y + (k:ℝ)*(2*radius (20*n)^2) ≤ L^2) :
    All K (Cube ((20*n)*k)) (k*budget (20*n)+L-x) (k*budget (20*n)+L-y) := by
  induction k generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add] at *
    exact base K hL h
  | succ k ih =>
    obtain ⟨l,hl,hl',had⟩ := adaptive x y
    have step (u v : ℝ) (hp : (1-l)*u+l*v ≤ 0)
        (hs : u^2+v^2 ≤ 2*(cap (20*n)+budget (20*n))^2) :
        All K (Cube ((20*n)*k))
          ((↑(k+1:ℕ):ℝ)*budget (20*n)+L-x-budget (20*n)-u)
          ((↑(k+1:ℕ):ℝ)*budget (20*n)+L-y-budget (20*n)-v) := by
      have hbound : energy (x+u) (y+v) + (k:ℝ)*(2*radius (20*n)^2) ≤ L^2 := by
        push_cast at h
        change u^2+v^2 ≤ 2*radius (20*n)^2 at hs
        linarith only [h,hs,had u v hp]
      convert ih hbound using 1 <;> push_cast <;> ring
    obtain ⟨p,q,g,hp,hq⟩ := (segment hK hl hl').extend (by decide) (budget_pos _) step
    rw [Nat.cast_one,mul_one] at hp hq
    have hg : All K (Cube (20*n) × Cube ((20*n)*k))
        ((↑(k+1:ℕ):ℝ)*budget (20*n)+L-x) ((↑(k+1:ℕ):ℝ)*budget (20*n)+L-y) :=
      ⟨p,q,g,hp,hq⟩
    exact hg.pull (parts (by ring))

theorem whole [Fintype K] (hK : 2^(20*n) ≤ Fintype.card K) (N : ℕ) :
    All K (Cube ((20*n)*(N*N)))
      (((N:ℝ)*N)*budget (20*n)+2*N*radius (20*n))
      (((N:ℝ)*N)*budget (20*n)+2*N*radius (20*n)) := by
  have hp : 0 ≤ radius (20*n) := add_nonneg (cap_pos _) (budget_pos _)
  have h : energy 0 0 + (((N*N:ℕ) : ℝ))*(2*radius (20*n)^2) ≤
      (2*N*radius (20*n))^2 := by
    simp only [energy,max_self,Nat.cast_mul]
    nlinarith [sq_nonneg ((N:ℝ)*radius (20*n))]
  simpa only [Nat.cast_mul,sub_zero] using repeated hK (N*N) (by positivity) h

end
end MultilinearSharing.LocalRate
end

/-! ## LocalBound -/
section
/-! Fix the segment length, then the number of repetitions. All choices
precede the quantifier over the interpolation field. -/
namespace MultilinearSharing
namespace LocalRate
open Finset
noncomputable section

def bits (H : ℕ) : (Fin H → Bool) ≃o Cube H where
  toFun x := univ.filter (fun i => x i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv := by intro x; ext i; simp
  right_inv := by intro s; ext i; simp
  map_rel_iff' := by
    intro x y
    change (univ.filter (fun i => x i = true)) ⊆ (univ.filter (fun i => y i = true)) ↔
      ∀ i, x i ≤ y i
    simp [Finset.subset_iff,Bool.le_iff_imp]

private theorem power_lower (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

private theorem choose_t (β : ℝ) (hβ : rate < β) :
    ∃ n : ℕ, 0 < n ∧ budget (20*n) < β * ((20*n:ℕ) : ℝ) := by
  have hp : 0 < (β-rate)*20 := by have := sub_pos.mpr hβ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (4:ℝ) (49/((β-rate)*20)))
  have h4 : (4:ℝ) < k := (le_max_left _ _).trans_lt hk
  have h4' : 4 ≤ k := by exact_mod_cast h4.le
  have h49 : 49 < (k:ℝ)*((β-rate)*20) := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hk)
  have hh : (k:ℝ)^2 ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast power_lower k h4'
  have hh' := mul_le_mul_of_nonneg_right hh hp.le
  have hl : width (20*(2^k)) ≤ (k:ℝ)+5 := by
    have ht : 20*(2^k)+2 ≤ 2^(k+5) := by
      rw [pow_add]
      have := (Nat.one_le_two_pow : 1 ≤ 2^k)
      omega
    apply (lg_mono (by positivity) (show (((20*2^k:ℕ):ℝ)+2) ≤ (2:ℝ)^(k+5)
      by exact_mod_cast ht)).trans
    rw [lg_pow_two]
    push_cast
    rfl
  refine ⟨2^k,by positivity,?_⟩
  unfold budget
  have hh'' := mul_lt_mul_of_pos_left h49 (show (0:ℝ) < k by linarith)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hh'',hh',h4,hl]

private theorem choose_N (t : ℕ) (β : ℝ) (h : budget t < β*t) :
    ∃ N : ℕ, 0 < N ∧
      (N:ℝ)*N*budget t + 2*N*radius t + 2 < β * ((t*(N*N):ℕ) : ℝ) := by
  have hpos := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) ((2*radius t+2)/(β*t-budget t)))
  have h1 : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
  have h2 : (0:ℝ) < N := zero_lt_one.trans h1
  have h3 : 2*radius t+2 < N*(β*t-budget t) :=
    (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hN)
  refine ⟨N,by exact_mod_cast h2,?_⟩
  push_cast
  linarith only [mul_lt_mul_of_pos_left h3 h2,h1]

private theorem finish {K : Type} [Field K] {H : ℕ} {u β : ℝ}
    (h : All K (Cube H) u u) (hβ : u+2 < β*H) :
    ∃ L : Local K (Fin H → Bool), 2 * (L.cost:ℝ) < Real.exp (β * H * Real.log 2) := by
  obtain ⟨p,q,g,hp,hq⟩ := h.pull (bits H)
  obtain ⟨L,hL⟩ := g.toLocal
  refine ⟨L,?_⟩
  rw [hL, Nat.cast_add]
  calc
    _ ≤ (2:ℝ)^u * 4 := by linarith
    _ = (2:ℝ)^(u+2) := by rw [Real.rpow_add (by norm_num)]; norm_num
    _ < (2:ℝ)^(β*H) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ
    _ = _ := by rw [Real.rpow_def_of_pos (by norm_num),mul_comm]

theorem local_rate (β : ℝ) (hβ : rate < β) :
    ∃ H : ℕ, 0 < H ∧ ∀ (K : Type) [Field K] [Fintype K], 2^H ≤ Fintype.card K →
      ∃ L : Local K (Fin H → Bool), 2 * (L.cost:ℝ) < Real.exp (β * H * Real.log 2) := by
  obtain ⟨n,hn,ht⟩ := choose_t β hβ
  obtain ⟨N,hN,hβ'⟩ := choose_N _ β ht
  refine ⟨20*n*(N*N), by positivity, ?_⟩
  intro K _ _ hK
  have hh := Nat.le_mul_of_pos_right (20*n) (Nat.mul_pos hN hN)
  have hK' := (Nat.pow_le_pow_right (by decide) hh).trans hK
  exact finish (whole hK' N) hβ'

end
end LocalRate

theorem local_endpoint :
    ∃ H : ℕ, 0 < H ∧ ∀ (K : Type) [Field K] [Fintype K], 2^H ≤ Fintype.card K →
      ∃ L : Local K (Fin H → Bool), 2 * (L.cost:ℝ) < Real.exp (0.34533 * H * Real.log 2) :=
  LocalRate.local_rate 0.34533 (by norm_num [LocalRate.rate])

theorem local_bound (β : ℝ) (hb : 0.34533 < β) :
    ∃ H : ℕ, 0 < H ∧ ∀ (K : Type) [Field K] [Fintype K], 2^H ≤ Fintype.card K →
      ∃ L : Local K (Fin H → Bool), 2 * (L.cost:ℝ) < Real.exp (β * H * Real.log 2) :=
  LocalRate.local_rate β (lt_trans (by norm_num [LocalRate.rate]) hb)

end MultilinearSharing
end

/-! ## Cost -/
section
/-! Factor the difference directly, maintaining the order of the products.
The cost counts copies of the secret vector, one per separated product. -/
noncomputable section
namespace MultilinearSharing
variable {K R X Y I : Type} [Field K] [Ring R] [Algebra K R]

def Rows (K : Type) [Field K] [Algebra K R] (f : X → Y → R) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ n ∧
    ∃ (A : J → X → R) (b : J → Y → K), ∀ x y, f x y = ∑ j, b j y • A j x

def Cols (K : Type) [Field K] [Algebra K R] (f : X → Y → R) (n : ℕ) : Prop :=
  Rows K (fun y x => f x y) n

def Tiles (pos : I → X → Prop) (neg : I → Y → Prop) (f : X → Y → R) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ n ∧
    ∃ (p : J → I) (U : J → X → R) (V : J → Y → R),
      (∀ j x, ¬ pos (p j) x → U j x = 0) ∧
      (∀ j y, neg (p j) y → V j y = 0) ∧
      ∀ x y, f x y = ∑ j, U j x * V j y

variable {pos : I → X → Prop} {neg : I → Y → Prop}
variable {f g : X → Y → R} {m n : ℕ}

lemma Rows.sub (a : Rows K f m) (b : Rows K g n) : Rows K (f-g) (m+n) := by
  obtain ⟨A,_,ha,u,v,h⟩ := a
  obtain ⟨B,_,hb,w,z,k⟩ := b
  refine ⟨A ⊕ B,inferInstance, by simpa using Nat.add_le_add ha hb,
    Sum.elim u (-w),Sum.elim v z,?_⟩
  intro x y
  simp only [Pi.sub_apply,h,k,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Pi.neg_apply,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

lemma Rows.mul (a : Rows K f m) (b : Rows K g n) : Rows K (f*g) (m*n) := by
  obtain ⟨A,_,ha,u,v,h⟩ := a
  obtain ⟨B,_,hb,w,z,k⟩ := b
  refine ⟨A × B,inferInstance, by simpa using Nat.mul_le_mul ha hb,
    fun j x => u j.1 x * w j.2 x,fun j y => z j.2 y * v j.1 y,?_⟩
  intro x y
  rw [Pi.mul_apply, Pi.mul_apply, h, k, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]

lemma Cols.sub (a : Cols K f m) (b : Cols K g n) : Cols K (f-g) (m+n) := Rows.sub a b
lemma Cols.mul (a : Cols K f m) (b : Cols K g n) : Cols K (f*g) (m*n) := Rows.mul a b

omit [Algebra K R] in
lemma Tiles.mono (a : Tiles pos neg f m) (h : m ≤ n) : Tiles pos neg f n := by
  obtain ⟨J,t,k,w⟩ := a
  exact ⟨J,t,k.trans h,w⟩

omit [Algebra K R] in
lemma Tiles.add (a : Tiles pos neg f m) (b : Tiles pos neg g n) :
    Tiles pos neg (f+g) (m+n) := by
  obtain ⟨A,_,ha,p,u,v,hu,hv,h⟩ := a
  obtain ⟨B,_,hb,q,w,z,hw,hz,k⟩ := b
  refine ⟨A ⊕ B,inferInstance, by simpa using Nat.add_le_add ha hb,Sum.elim p q,
    Sum.elim u w, Sum.elim v z,?_,?_,?_⟩
  · rintro (j|j)
    · exact hu j
    · exact hw j
  · rintro (j|j)
    · exact hv j
    · exact hz j
  · intro x y
    simp only [Pi.add_apply,h,k,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

omit [Algebra K R] in
lemma Tiles.minus (a : Tiles pos neg f m) : Tiles pos neg (-f) m := by
  obtain ⟨A,_,ha,p,u,v,hu,hv,h⟩ := a
  refine ⟨A,inferInstance,ha,p,-u,v,fun j x hx => by simp [hu j x hx],hv,?_⟩
  intro x y
  simp only [Pi.neg_apply,h,neg_mul,Finset.sum_neg_distrib]

lemma Tiles.left (a : Rows K f m) (b : Tiles pos neg g n) : Tiles pos neg (f*g) (m*n) := by
  obtain ⟨A,_,ha,u,v,h⟩ := a
  obtain ⟨B,_,hb,p,w,z,hw,hz,k⟩ := b
  refine ⟨A × B,inferInstance, by simpa using Nat.mul_le_mul ha hb,fun j => p j.2,
    fun j x => u j.1 x * w j.2 x,fun j y => v j.1 y • z j.2 y,?_,?_,?_⟩
  · exact fun j x h' => by simp [hw _ _ h']
  · exact fun j y h' => by simp [hz _ _ h']
  · intro x y
    rw [Pi.mul_apply, Pi.mul_apply, h, k, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc]

lemma Tiles.right (a : Tiles pos neg f m) (b : Cols K g n) : Tiles pos neg (f*g) (m*n) := by
  obtain ⟨A,_,ha,p,u,v,hu,hv,h⟩ := a
  obtain ⟨B,_,hb,w,z,k⟩ := b
  refine ⟨A × B,inferInstance, by simpa using Nat.mul_le_mul ha hb,fun j => p j.1,
    fun j x => z j.2 x • u j.1 x,fun j y => v j.1 y * w j.2 y,?_,?_,?_⟩
  · exact fun j x h' => by simp [hu _ _ h']
  · exact fun j y h' => by simp [hv _ _ h']
  · intro x y
    have k' (x y) : g x y = ∑ j, z j x • w j y := k y x
    rw [Pi.mul_apply, Pi.mul_apply, h, k', Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc]

structure Budget (K : Type) [Field K] [Algebra K R]
    (pos : I → X → Prop) (neg : I → Y → Prop)
    (P Q : X → Y → R) (n d : ℕ) : Prop where
  row : Rows K P n
  col : Cols K Q n
  diff : Tiles pos neg (P-Q) d

variable {P Q U V : X → Y → R} {r s : ℕ}

lemma Budget.prod (a : Budget K pos neg P Q m r) (b : Budget K pos neg U V n s) :
    Budget K pos neg (P*U) (Q*V) (m*n) (m*s+r*n) where
  row := a.row.mul b.row
  col := a.col.mul b.col
  diff := by
    rw [show P * U - Q * V = P * (U-V) + (P-Q)*V by noncomm_ring]
    exact (Tiles.left a.row b.diff).add (a.diff.right b.col)

lemma Budget.bracket (a : Budget K pos neg P Q m r) (b : Budget K pos neg U V n s) :
    Budget K pos neg (P*U-U*P) (Q*V-V*Q) (2*m*n) (2*(m*s+r*n)) := by
  have h := a.prod b
  have k := b.prod a
  rw [show 2*m*n = m*n+n*m by ring,show 2*(m*s+r*n) = (m*s+r*n)+(n*r+s*m) by ring]
  refine ⟨h.row.sub k.row,h.col.sub k.col,?_⟩
  rw [show P*U-U*P-(Q*V-V*Q)=(P*U-Q*V)+ -(U*P-V*Q) by abel]
  exact h.diff.add k.diff.minus

end MultilinearSharing
end
end

/-! ## Dealer -/
section
/-! A dealer with an ordinary uniform random tape. Each product contributes
one vector to a single player. Privacy is equality of all joint event counts. -/
noncomputable section
namespace MultilinearSharing

variable {F K I J V Y : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
  [Fintype J] [Fintype Y] [DecidableEq Y]

def Scheme (F : Type) [Field F] (f : (I → Bool) → Prop) (d n : ℕ) : Prop :=
  ∃ (V W J : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Finite V)
    (_ : AddCommGroup W) (_ : Module F W) (_ : Fintype W) (_ : Fintype J),
    Module.finrank F V = d ∧ Fintype.card J ≤ n ∧
    ∃ (label : J → I) (deal : V × W →ₗ[F] (J → V)),
      (∀ x, f x → ∃ recov : (J → V) →ₗ[F] V,
         ∀ s w z, (∀ j, x (label j) = true → z j = deal (s,w) j) → recov z = s) ∧
      (∀ y, ¬ f y → ∀ s t (event : ({j // y (label j) = true} → V) → Prop),
        Nat.card {w : W // event (fun j => deal (s,w) j.val)} =
        Nat.card {w : W // event (fun j => deal (t,w) j.val)})

def pads (i : Y) (s : V) (w : Y → V) := w + Pi.single i (s - ∑ y, w y)

lemma pads_sum (i : Y) (s : V) (w : Y → V) : ∑ y, pads i s w y = s := by
  simp [pads,Finset.sum_add_distrib,Pi.single_apply]

lemma pads_translate (i j : Y) (s t : V) (w : Y → V) :
    pads i t (w + Pi.single j (t-s)) = pads i s w + Pi.single j (t-s) := by
  unfold pads
  have hs : ∑ y : Y, (Pi.single j (t-s) : Y → V) y = t-s := by simp [Pi.single_apply]
  simp only [Pi.add_apply,Finset.sum_add_distrib,hs]
  rw [show t - ((∑ y, w y) + (t-s)) = s - ∑ y, w y by abel]
  abel

def dealer (i : Y) (D : J → Y → Module.End K V) : V × (Y → V) →ₗ[K] (J → V) where
  toFun sw j := ∑ y, D j y (pads i sw.1 sw.2 y)
  map_add' a b := by
    have hp : pads i (a.1+b.1) (a.2+b.2) = pads i a.1 a.2 + pads i b.1 b.2 := by
      ext y
      simp [pads,Pi.single_apply,Finset.sum_add_distrib]
      split <;> abel
    ext j
    simp [hp,Finset.sum_add_distrib]
  map_smul' c a := by
    have hp : pads i (c • a.1) (c • a.2) = c • pads i a.1 a.2 := by
      ext y
      simp [pads,Pi.single_apply,← Finset.smul_sum,smul_add,smul_sub]
    ext j
    simp [hp,Finset.smul_sum]

theorem certified (F : Type) [Field F] [Algebra F K] [Module F V] [IsScalarTower F K V]
    [Finite V] [Finite I] (f : (I → Bool) → Prop) (h0 : ¬ f ⊥) (n : ℕ)
    (t : Tiles (fun i (x : {x // f x}) => x.val i = true)
      (fun i (y : {y // ¬f y}) => y.val i = true)
      (fun _ _ => (1 : Module.End K V)) n) :
    Scheme F f (Module.finrank F V) n := by
  classical
  let Y := {y // ¬f y}
  let i : Y := ⟨⊥,h0⟩
  obtain ⟨J,hJ,hc,p,U,D,hU,hD,ht⟩ := t
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype V := Fintype.ofFinite V
  let E := dealer i D
  refine ⟨V,Y → V,J,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hJ,rfl,hc,p,E.restrictScalars F,?_,?_⟩
  · intro x hx
    let a : {x // f x} := ⟨x,hx⟩
    let L := ∑ j, (U j a).comp (LinearMap.proj j : (J → V) →ₗ[K] V)
    refine ⟨L.restrictScalars F,?_⟩
    intro s w z hz
    change L z = s
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    calc
      _ = ∑ j, U j a (E (s,w) j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hh : x (p j) = true
        · rw [hz j hh]; rfl
        · rw [hU j a hh]; simp
      _ = ∑ y : Y, ∑ j, (U j a * D j y) (pads i s w y) := by
        rw [Finset.sum_comm]
        simp [E,dealer]
      _ = ∑ y : Y, pads i s w y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← LinearMap.sum_apply,← ht a y,one_apply_eq_self]
      _ = s := pads_sum _ _ _
  · intro y hy s t event
    let b : Y := ⟨y,hy⟩
    let e := Equiv.addRight (Pi.single b (t-s) : Y → V)
    apply Nat.card_congr
    refine e.subtypeEquiv ?_
    intro w
    suffices he : (fun j : {j // y (p j) = true} => E (s,w) j.val) =
        (fun j : {j // y (p j) = true} => E (t,e w) j.val) by
      exact iff_of_eq (congrArg event he)
    funext j
    change (∑ k, D j.val k (pads i s w k)) =
      ∑ k, D j.val k (pads i t (w + Pi.single b (t-s)) k)
    rw [pads_translate]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = b
    · subst k; rw [hD j.val b j.property]; simp
    · simp [hk]

end MultilinearSharing
end
end

/-! ## Labels -/
section
/-! Assign separated products to actual players. A table depending on a column
only through a short pattern can be charged to one separating bit per row and
pattern. We use the transpose version for the second half of the last block. -/
noncomputable section
namespace MultilinearSharing
variable {X Y I L Z R : Type} [Ring R]
variable {pos : I → X → Prop} {neg : I → Y → Prop}
open scoped Classical

def pick (p : L → Prop) : Option L :=
  if h : ∃ i, p i then some h.choose else none

lemma pick_ok {p : L → Prop} {i : L} (h : pick p = some i) : p i := by
  unfold pick at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

lemma sum_pick [Fintype L] (p : L → Prop) (u : R) (hu : u ≠ 0 → ∃ i, p i) :
    (∑ i, if pick p = some i then u else 0) = u := by
  by_cases h : u = 0
  · simp [h]
  have he := hu h
  simp [pick,he]

lemma chargeRow [Fintype L] [Fintype Z] (tag : L → I) (pat : Y → Z)
    (mem : L → Z → Prop) (hmem : ∀ i y, neg (tag i) y ↔ mem i (pat y))
    (D : X → Z → R) (hs : ∀ x z, D x z ≠ 0 → ∃ i, pos (tag i) x ∧ ¬ mem i z) :
    Tiles pos neg (fun x y => D x (pat y)) (Fintype.card Z * Fintype.card L) := by
  let s := fun x z i => pos (tag i) x ∧ ¬ mem i z
  refine ⟨Z × L,inferInstance,by simp,fun j => tag j.2,
    fun j x => if pick (s x j.1) = some j.2 then D x j.1 else 0,
    fun j y => if pat y = j.1 ∧ ¬ mem j.2 j.1 then 1 else 0,?_,?_,?_⟩
  · intro j x hx
    dsimp only
    split
    · rename_i h
      exact (hx (pick_ok h).1).elim
    · rfl
  · intro j y hy
    dsimp only
    split
    · rename_i he
      exact (he.2 (he.1 ▸ (hmem j.2 y).mp hy)).elim
    · rfl
  · intro x y
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (pat y)]
    · dsimp only
      conv_lhs => rw [← sum_pick (s x (pat y)) (D x (pat y)) (hs _ _)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : pick (s x (pat y)) = some i
      · have hn : ¬mem i (pat y) := (pick_ok h).2
        simp [h,hn]
      · simp [h]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp

lemma chargeCol [Fintype L] [Fintype Z] (tag : L → I) (pat : X → Z)
    (mem : L → Z → Prop) (hmem : ∀ i x, pos (tag i) x ↔ mem i (pat x))
    (D : Z → Y → R) (hs : ∀ z y, D z y ≠ 0 → ∃ i, mem i z ∧ ¬ neg (tag i) y) :
    Tiles pos neg (fun x y => D (pat x) y) (Fintype.card Z * Fintype.card L) := by
  let s := fun z y i => mem i z ∧ ¬ neg (tag i) y
  refine ⟨Z × L,inferInstance,by simp,fun j => tag j.2,
    fun j x => if pat x = j.1 ∧ mem j.2 j.1 then 1 else 0,
    fun j y => if pick (s j.1 y) = some j.2 then D j.1 y else 0,?_,?_,?_⟩
  · intro j x hx
    dsimp only
    split
    · rename_i he
      exact (hx ((hmem j.2 x).mpr (he.1.symm ▸ he.2))).elim
    · rfl
  · intro j y hy
    dsimp only
    split
    · rename_i h
      exact ((pick_ok h).2 hy).elim
    · rfl
  · intro x y
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (pat x)]
    · dsimp only
      conv_lhs => rw [← sum_pick (s (pat x) y) (D (pat x) y) (hs _ _)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : pick (s (pat x) y) = some i
      · have hn : mem i (pat x) := (pick_ok h).1
        simp [h,hn]
      · simp [h]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp

variable {K : Type} [Field K] [Algebra K R]

lemma Rows.pattern [Fintype Z] (K : Type) [Field K] [Algebra K R]
    (pat : Y → Z) (A : X → Z → R) {n : ℕ} (h : Fintype.card Z ≤ n) :
    Rows K (fun x y => A x (pat y)) n := by
  exact ⟨Z,inferInstance,h,fun z x => A x z,fun z y => if pat y = z then 1 else 0,
    fun x y => by simp [ite_smul]⟩

def blend [Fintype Z] (M : Z → R) (w : Z → K) : R := ∑ z, w z • M z

lemma ordinary [Fintype L] [Fintype Z] [PartialOrder Z]
    (C : Local K Z) (M : Z → R) (a : X → Z) (b : Y → Z) (tag : L → I)
    (mem : L → Z → Prop) (hmem : ∀ i y, neg (tag i) y ↔ mem i (b y))
    (sep : ∀ x z, ¬ a x ≤ z → ∃ i, pos (tag i) x ∧ ¬ mem i z) :
    Budget K pos neg (fun x y => blend M (C.P (a x) (b y)))
      (fun x y => blend M (C.Q (a x) (b y))) C.cost (Fintype.card Z * Fintype.card L) := by
  constructor
  · obtain ⟨A,v,h⟩ := C.expandP
    refine ⟨Fin C.cost,inferInstance,by simp,fun i x => blend M (A i (a x)),
      fun i y => v i (b y),?_⟩
    intro x y
    simp only [blend,h,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp [mul_comm]
  · obtain ⟨u,B,h⟩ := C.expandQ
    refine ⟨Fin C.cost,inferInstance,by simp,fun i y => blend M (B i (b y)),
      fun i x => u i (a x),?_⟩
    intro y x
    simp only [blend,h,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  · refine chargeRow tag b mem hmem
      (fun x z => blend M (C.P (a x) z) - blend M (C.Q (a x) z)) ?_
    intro x z h
    apply sep x z
    exact fun hz => h (by rw [C.agree _ _ hz,sub_self])

end MultilinearSharing
end
end

/-! ## Weyl -/
section
/-! Finite cyclic coordinates realize the Weyl relations in characteristic p.
Replacing the truncated shift by its cyclic version changes only the top basis
vector. The lowering operator has coefficient zero there after the wrap. -/
noncomputable section
namespace MultilinearSharing
namespace Cyclic
variable {K J : Type} [Field K] [DecidableEq J] {p : ℕ} [CharP K p]
abbrev Space (K J : Type) (p : ℕ) := (J → ZMod p) → K
def shift (K : Type) [Field K] (p : ℕ) (i : J) : Module.End K (Space K J p) where
  toFun f x := f (x - Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (K : Type) [Field K] (p : ℕ) [CharP K p] (i : J) :
    Module.End K (Space K J p) where
  toFun f x := (ZMod.castHom (dvd_refl p) K (x i) + 1) * f (x + Pi.single i 1)
  map_add' a b := by ext; simp [mul_add]
  map_smul' a b := by ext; simp [mul_left_comm]

theorem commute (i j : J) (h : i ≠ j) :
    lower K p i * shift K p j = shift K p j * lower K p i := by
  ext f x
  change (ZMod.castHom (dvd_refl p) K (x i) + 1) *
      f (x + Pi.single i 1 - Pi.single j 1) =
    (ZMod.castHom (dvd_refl p) K ((x - Pi.single j 1 : J → ZMod p) i) + 1) *
      f (x - Pi.single j 1 + Pi.single i 1)
  rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero, add_sub_right_comm]

theorem diagonal (i : J) :
    lower K p i * shift K p i - shift K p i * lower K p i = 1 := by
  ext f x
  change (ZMod.castHom (dvd_refl p) K (x i) + 1) *
      f (x + Pi.single i 1 - Pi.single i 1) -
    (ZMod.castHom (dvd_refl p) K ((x - Pi.single i 1 : J → ZMod p) i) + 1) *
      f (x - Pi.single i 1 + Pi.single i 1) = f x
  simp only [add_sub_cancel_right, sub_add_cancel, Pi.sub_apply, Pi.single_eq_same,
    map_sub, map_one]
  ring

variable {I Z : Type} [DecidableEq I] [DecidableEq Z]
def deriv (K : Type) [Field K] (p : ℕ) [CharP K p] (i : I) (z : Z) :=
  lower K p (i,z)

def raiseOp (K : Type) [Field K] (p : ℕ) (i : I) (z : Z) :=
  shift K p (i,z)

theorem relation (i : I) (a b : Z) :
    deriv K p i a * raiseOp K p i b - raiseOp K p i b * deriv K p i a =
    if a=b then 1 else 0 := by
  by_cases h : a=b
  · subst b; simpa [deriv,raiseOp] using diagonal (K:=K) (p:=p) (i,a)
  · rw [ite_eq_right h]
    exact sub_eq_zero.mpr (commute _ _ (by simp [h]))

def table (K : Type) [Field K] (p : ℕ) (s : List I) (T : Finset (I → Z)) :
    Module.End K (Space K (I × Z) p) :=
  ∑ b ∈ T, (s.map (fun j => raiseOp K p j (b j))).prod

theorem read [Fintype I] (s : List I) (nd : s.Nodup) (full : ∀ i, i ∈ s)
    (T : Finset (I → Z)) (a : I → Z) :
    act (fun j => deriv K p j (a j)) s (table K p s T) = if a ∈ T then 1 else 0 :=
  select_table (deriv K p) (raiseOp K p)
    (fun i j h a b => commute _ _ (by simp [h])) relation s nd full T a

omit [CharP K p] in
theorem dimension [Fintype I] [Fintype Z] [NeZero p] :
    Module.finrank K (Space K (I × Z) p) = p^(Fintype.card I * Fintype.card Z) := by
  simp [Space, ZMod.card]

end Cyclic
end MultilinearSharing
end
end

/-! ## Combine -/
section
noncomputable section
namespace MultilinearSharing
variable {I Z R K : Type} [Field K] [Ring R] [Algebra K R]

def bracketL (K : Type) [Field K] [Algebra K R] (u : R) : R →ₗ[K] R where
  toFun v := u*v-v*u
  map_add' a b := by simp only [mul_add,add_mul]; abel
  map_smul' a b := by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_sub]

omit [Algebra K R] in
lemma act_congr (s : List I) (D D' : I → R) (v : R) (h : ∀ j ∈ s, D j = D' j) :
    act D s v = act D' s v := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [act,act,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

variable [Fintype Z]

lemma act_blend [Nonempty Z] [DecidableEq I] (D : I → Z → R) (w : I → Z → K)
    (mass : ∀ i, ∑ z, w i z = 1) (v t : R) (s : List I) (nd : s.Nodup)
    (post : R →ₗ[K] R) (h : ∀ a : I → Z, (∀ i ∈ s, w i (a i) ≠ 0) →
      post (act (fun i => D i (a i)) s v) = t) :
    post (act (fun i => blend (D i) (w i)) s v) = t := by
  induction s generalizing post with
  | nil => exact h (fun _ => Classical.arbitrary _) (by simp)
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    let r := act (fun i => blend (D i) (w i)) s v
    have single (z : Z) (hz : w i z ≠ 0) :
        post (D i z * r - r * D i z) = t := by
      refine ih hs (post.comp (bracketL K (D i z))) ?_
      intro a ha
      have he := h (Function.update a i z) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa using hz
        · have hn : j ≠ i := fun he => hi (he ▸ hj)
          simpa [hn] using ha j hj)
      rw [act,Function.update_self,act_congr s _ (fun j => D j (a j)) v
        (by intro j hj; rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])] at he
      exact he
    change post (blend (D i) (w i)*r - r*blend (D i) (w i)) = t
    simp only [blend,Finset.sum_mul,Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      ← Finset.sum_sub_distrib,← smul_sub,map_sum,map_smul]
    calc
      _ = ∑ z, w i z • t := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : w i z = 0
        · simp [hz]
        · rw [single z hz]
      _ = t := by rw [← Finset.sum_smul,mass,one_smul]

section Costs
variable {X Y L : Type} {pos : L → X → Prop} {neg : L → Y → Prop}

def nest (D : I → X → Y → R) (s : List I) (v : X → Y → R) : X → Y → R :=
  fun x y => act (fun i => D i x y) s (v x y)

omit [Algebra K R] in
lemma nest_cons (D : I → X → Y → R) (i : I) (s : List I) (v : X → Y → R) :
    nest D (i::s) v = D i * nest D s v - nest D s v * D i := rfl

theorem nest_budget (A B : I → X → Y → R) (P Q : X → Y → R)
    (c d t r : ℕ) (hc : 1 ≤ c) (h : ∀ i, Budget K pos neg (A i) (B i) c d)
    (h0 : Budget K pos neg P Q t r) (s : List I) :
    Budget K pos neg (nest A s P) (nest B s Q) ((2*c)^s.length*t)
      ((2*c)^s.length*(s.length*d*t+r)) := by
  induction s with
  | nil => simp only [List.length_nil,pow_zero,zero_mul,one_mul,zero_add]; exact h0
  | cons i s ih =>
    have hb := (h i).bracket ih
    simp only [nest_cons,List.length_cons,pow_succ]
    refine ⟨by convert hb.row using 1; ring,by convert hb.col using 1; ring, hb.diff.mono ?_⟩
    have aux : d * ((2*c)^s.length*t) ≤ c * (d * ((2*c)^s.length*t)) :=
      Nat.le_mul_of_pos_left _ hc
    calc
      _ ≤ 2 * (c * ((2*c)^s.length * (s.length*d*t+r)) +
        c * (d * ((2*c)^s.length*t))) := by gcongr
      _ = _ := by ring
end Costs

namespace Cyclic
variable {p : ℕ} [CharP K p] [Fintype I] [DecidableEq I] [DecidableEq Z] [Nonempty Z]

theorem read_blend (s : List I) (nd : s.Nodup) (full : ∀ i, i ∈ s)
    (T : Finset (I → Z)) (w : I → Z → K) (mass : ∀ i, ∑ z, w i z = 1)
    (b : Prop) [Decidable b] (h : ∀ a : I → Z, (∀ i, w i (a i) ≠ 0) → (a ∈ T ↔ b)) :
    act (fun j => blend (deriv K p j) (w j)) s (table K p s T) = if b then 1 else 0 := by
  refine act_blend (deriv K p) w mass _ _ s nd (LinearMap.id (R:=K)) ?_
  intro a ha
  rw [LinearMap.id_apply,read s nd full]
  simp only [h a (fun i => ha i (full i))]
end Cyclic
end MultilinearSharing
end
end

/-! ## Terminal -/
section
noncomputable section
namespace MultilinearSharing
variable {X Y I R L H : Type} [Ring R]
def has (v : L → Bool) (i : L) := v i = true

lemma separate {u v : L → Bool} (h : ¬u ≤ v) : ∃ i, has u i ∧ ¬has v i := by
  by_contra! no
  apply h
  intro i
  have hi := no i
  unfold has at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

def upperLast (l : X → L → Bool) (r : X → H → Bool) (t : Y → H → Bool)
    (x : X) (y : Y) := (l x,r x ⊔ t y)

def lowerLast (l : X → L → Bool) (s : Y → L → Bool) (t : Y → H → Bool)
    (x : X) (y : Y) := (l x ⊓ s y,t y)

theorem last_budget [Fintype L] [Fintype H] (K : Type) [Field K] [Algebra K R]
    (pos : I → X → Prop) (neg : I → Y → Prop) (tagL : L → I) (tagR : H → I)
    (l : X → L → Bool) (r : X → H → Bool)
    (s : Y → L → Bool) (t : Y → H → Bool)
    (pl : ∀ i x, pos (tagL i) x ↔ has (l x) i)
    (pr : ∀ i x, pos (tagR i) x ↔ has (r x) i)
    (nl : ∀ i y, neg (tagL i) y ↔ has (s y) i)
    (nr : ∀ i y, neg (tagR i) y ↔ has (t y) i)
    (M : ((L → Bool) × (H → Bool)) → R)
    (bd : ℕ) (bl : 2^(Fintype.card L) ≤ bd) (br : 2^(Fintype.card H) ≤ bd) :
    Budget K pos neg (fun x y => M (upperLast l r t x y))
      (fun x y => M (lowerLast l s t x y)) bd ((Fintype.card H + Fintype.card L)*bd) := by
  classical
  have lt' : Fintype.card (L → Bool) ≤ bd := by simpa using bl
  have rt' : Fintype.card (H → Bool) ≤ bd := by simpa using br
  refine ⟨Rows.pattern K t (fun x h => M (l x,r x ⊔ h)) rt',
    Rows.pattern K l (fun y u => M (u ⊓ s y,t y)) lt',?_⟩
  let W : X → Y → R := fun x y => M (l x,t y)
  let A : X → Y → R := fun x y => M (upperLast l r t x y)
  let B : X → Y → R := fun x y => M (lowerLast l s t x y)
  have h₁ : Tiles pos neg (A-W) (Fintype.card (H → Bool) * Fintype.card H) := by
    refine chargeRow tagR t (fun i z => has z i) nr
      (fun x z => M (l x,r x ⊔ z) - M (l x,z)) ?_
    intro x z hh
    have hn : ¬ r x ≤ z := fun h => hh (by rw [sup_eq_right.mpr h,sub_self])
    obtain ⟨i,hi,hj⟩ := separate hn
    exact ⟨i,(pr i x).mpr hi,hj⟩
  have h₂ : Tiles pos neg (W-B) (Fintype.card (L → Bool) * Fintype.card L) := by
    refine chargeCol tagL l (fun i z => has z i) pl
      (fun z y => M (z,t y) - M (z ⊓ s y,t y)) ?_
    intro z y hh
    have hn : ¬ z ≤ s y := fun h => hh (by rw [inf_eq_left.mpr h,sub_self])
    obtain ⟨i,hi,hj⟩ := separate hn
    exact ⟨i,hi,fun he => hj ((nl i y).mp he)⟩
  change Tiles pos neg (A-B) _
  rw [← sub_add_sub_cancel A W B]
  apply (h₁.add h₂).mono
  rw [mul_comm _ bd,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ rt') (Nat.mul_le_mul_right _ lt')

end MultilinearSharing
end
end

/-! ## Outer -/
section
noncomputable section
namespace MultilinearSharing
open Cyclic

variable {K I L A B X Y P : Type} [Field K] [Fintype I] [Fintype L] [Fintype A]
  [Fintype B] [DecidableEq L] [DecidableEq I]
abbrev Players (I L A B : Type) := (I × L) ⊕ (A ⊕ B)
abbrev Board (I L : Type) := I × (L → Bool)

lemma Local.pos {Z : Type} [PartialOrder Z] [Fintype Z] [Nonempty Z] (C : Local K Z) :
    1 ≤ C.cost := by
  obtain ⟨A,b,h⟩ := C.expandP
  by_contra! hn
  have he : C.cost = 0 := by omega
  let z := Classical.arbitrary Z
  have hz : ∀ t, C.P z z t = 0 := by
    intro t
    rw [h]
    have : IsEmpty (Fin C.cost) := by rw [he]; infer_instance
    simp
  have := C.sumP z z
  simp [hz] at this

set_option maxHeartbeats 1200000 in
theorem outer (p : ℕ) [CharP K p] (C : Local K (L → Bool))
    (g : Players I L A B ≃ P) (x : X → P → Bool) (y : Y → P → Bool)
    (sep : ∀ u v, ¬x u ≤ y v)
    (bd : ℕ) (ble : 2^Fintype.card A ≤ bd) (bre : 2^Fintype.card B ≤ bd) :
    Tiles (fun i u => has (x u) i) (fun i v => has (y v) i)
      (fun _ _ => (1 : Module.End K (Space K (Board I L) p)))
      ((2*C.cost)^Fintype.card I *
        (Fintype.card I * (Fintype.card (L → Bool)*Fintype.card L)*bd +
          (Fintype.card B+Fintype.card A)*bd)) := by
  classical
  let tag := fun i l => g (.inl (i,l))
  let tl := fun a => g (.inr (.inl a))
  let tr := fun b => g (.inr (.inr b))
  let l := fun u => x u ∘ tl
  let r := fun u => x u ∘ tr
  let t := fun v => y v ∘ tr
  let q := fun v => y v ∘ tl
  let a := fun i u => x u ∘ tag i
  let b := fun i v => y v ∘ tag i
  let s : List I := Finset.univ.toList
  have nd : s.Nodup := Finset.nodup_toList _
  have full : ∀ i, i ∈ s := by simp [s]
  let T := fun w : (A → Bool) × (B → Bool) =>
    Finset.univ.filter fun f : I → L → Bool =>
      ∃ u, l u ≤ w.1 ∧ r u ≤ w.2 ∧ ∀ i, a i u ≤ f i
  let sel := fun w => table K p s (T w)
  let pos := fun i u => has (x u) i
  let neg := fun i v => has (y v) i
  have hb := last_budget K pos neg tl tr l r q t
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) sel bd ble bre
  have ho := fun i => ordinary (pos:=pos) (neg:=neg) C (deriv K p i)
    (a i) (b i) (tag i) (fun j z => has z j) (fun _ _ => Iff.rfl)
    (fun _ _ h => separate h)
  have ht := (nest_budget _ _ _ _ _ _ _ _ C.pos ho hb s).diff
  rw [show s.length = Fintype.card I by simp [s]] at ht
  convert ht using 1
  funext u v
  have up := read_blend (K:=K) (p:=p) s nd full (T (upperLast l r t u v))
    (fun i => C.P (a i u) (b i v)) (fun i => C.sumP _ _) True (by
      intro f hf
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact ⟨u,le_rfl,le_sup_left,fun i => C.suppP _ _ _ (hf i)⟩)
  have lo := read_blend (K:=K) (p:=p) s nd full (T (lowerLast l q t u v))
    (fun i => C.Q (a i u) (b i v)) (fun i => C.sumQ _ _) False (by
      intro f hf
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,iff_false]
      rintro ⟨w,hl,hr,ha⟩
      apply sep w v
      intro j
      obtain ⟨ij,rfl⟩ := g.surjective j
      rcases ij with ⟨i,k⟩ | k | k
      · exact (ha i k).trans (C.suppQ _ _ _ (hf i) k)
      · exact (hl.trans (show l u ⊓ q v ≤ q v from inf_le_right)) k
      · exact hr k)
  simp only [ite_true,ite_false] at up lo
  simp only [Pi.sub_apply,nest,sel,up,lo,sub_zero]

end MultilinearSharing
end
end

/-! ## Universal -/
section
noncomputable section
namespace MultilinearSharing
open Cyclic

def Universal (F : Type) [Field F] (n d : ℕ) (r : ℝ) :=
  ∃ N : ℕ, (N:ℝ) ≤ r ∧ ∀ f : (Fin n → Bool) → Prop,
    Monotone f → ¬ f ⊥ → Scheme F f d N

lemma Universal.mono {F : Type} [Field F] {n d : ℕ} {r s : ℝ}
    (h : Universal F n d r) (hrs : r ≤ s) : Universal F n d s := by
  obtain ⟨N,hn,h⟩ := h
  exact ⟨N,hn.trans hrs,h⟩

set_option maxHeartbeats 900000 in
theorem fixed (F K : Type) [Field F] [Field K] [Algebra F K] [Finite K]
    (p : ℕ) [CharP K p] [NeZero p] {H : ℕ} (C : Local K (Fin H → Bool))
    (m a b n : ℕ) (hn : m * H + (a+b) = n) (hab : a ≤ b) :
    Universal F n (Module.finrank F K * p^(m*2^H))
      (((2:ℝ)*C.cost)^m * (m * ((2:ℝ)^H*H)+(b+a)) * 2^b) := by
  classical
  refine ⟨(2*C.cost)^m * (m * (2^H*H)*2^b+(b+a)*2^b), ?_, ?_⟩
  · push_cast
    exact le_of_eq (by ring)
  intro f hf hf0
  let g : Players (Fin m) (Fin H) (Fin a) (Fin b) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Players,hn])
  have h := outer p C g (fun u : {u // f u} => u.val) (fun v : {v // ¬ f v} => v.val)
    (fun u v h => v.property (hf h u.property)) (2^b)
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hab) (by simp)
  have w := certified F f hf0 _ h
  rw [← Module.finrank_mul_finrank F K _,dimension] at w
  simpa using w

abbrev LocalResult (γ : ℝ) := ∃ H : ℕ, 0 < H ∧ ∀ (K : Type) [Field K] [Fintype K],
  2^H ≤ Fintype.card K → ∃ L : Local K (Fin H → Bool), 2 * (L.cost:ℝ) <
    Real.exp (γ * H * Real.log 2)

theorem fixed_extension (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {γ : ℝ} (h : LocalResult γ) :
    ∃ H : ℕ, 0 < H ∧ ∀ m a b n : ℕ, m * H + (a+b) = n → a ≤ b →
      Universal F n (H * p^(m*2^H))
        (Real.exp (γ * H * Real.log 2)^m * (m * ((2:ℝ)^H*H)+(b+a)) * 2^b) := by
  obtain ⟨H,hH,hh⟩ := h
  let _ : NeZero H := ⟨hH.ne'⟩
  let K := FiniteField.Extension F p H
  let _ : Fintype K := Fintype.ofFinite K
  have : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap F K) p (NeZero.ne p)
  have hc : 2^H ≤ Fintype.card K := by
    rw [Fintype.card_eq_nat_card,FiniteField.natCard_extension]
    exact Nat.pow_le_pow_left Finite.one_lt_card H
  obtain ⟨C,hC⟩ := hh K hc
  refine ⟨H,hH,?_⟩
  intro m a b n hs hab
  have ht := fixed F K p C m a b n hs hab
  rw [show Module.finrank F K = H from FiniteField.finrank_extension F p H] at ht
  apply ht.mono
  gcongr

end MultilinearSharing
end
end

/-! ## LocalRound -/
section
/-! Integer block lengths and a uniform estimate before removing polynomial loss. -/
namespace MultilinearSharing.LocalRate
noncomputable section
open Real

def slope (γ θ : ℝ) := 1/2-(1/2-γ)*θ
def growth (H p : ℕ) := ((2:ℝ)^H*log p)/(H*log 2)
def overhead (H : ℕ) := ((2:ℝ)^H+1) * exp (((H:ℝ)+1)*log 2)

variable {m H p n a b : ℕ} {θ γ : ℝ}

theorem lengths (hH : 0 < H) (n : ℕ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∃ m a b : ℕ, m*H+(a+b) = n ∧ a ≤ b ∧ b ≤ a+1 ∧
      (m:ℝ)*H ≤ θ*n ∧ θ*n < (m:ℝ)*H+H := by
  have hp : (0:ℝ) < H := by positivity
  let m := ⌊θ*n/H⌋₊
  have h1 : (m:ℝ)*H ≤ θ*n := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have h2 : θ*n < (m:ℝ)*H+H := by
    rw [← add_one_mul]
    exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h3 : m*H ≤ n := by
    have h4 := h1.trans (mul_le_of_le_one_left (by positivity) hθ')
    exact_mod_cast h4
  let s := n-m*H
  exact ⟨m,s/2,s-s/2,by unfold s;omega,by omega,by omega,h1,h2⟩

theorem growth_pos (hH : 0 < H) (hp : 1 < p) : 0 < growth H p := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp' := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  unfold growth
  positivity

theorem secret (hH : 0 < H) (hp : 1 < p) (hm : (m:ℝ)*H ≤ θ*n) :
    ((H * p^(m*2^H) : ℕ) : ℝ) ≤ H * exp (growth H p * θ*n*log 2) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp' := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  have hr : (0:ℝ) < H := by positivity
  rw [Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [← Real.exp_log (show (0:ℝ) < (p:ℝ)^(m*2^H) by positivity),log_pow,exp_le_exp]
  push_cast
  calc
    _ = growth H p * ((m:ℝ)*H) * log 2 := by unfold growth;field_simp
    _ ≤ growth H p * (θ*n) * log 2 := by gcongr;exact (growth_pos hH hp).le
    _ = _ := by ring

private theorem count (hn : m*H+(a+b) = n) :
    (m:ℝ) * (2^H*H) + (b+a) ≤ (2^H+1) * (n+1:ℝ) := by
  have h : (m:ℝ)*H + (a+b) = n := by exact_mod_cast hn
  have hp : (0:ℝ) ≤ 2^H := by positivity
  have hh : (m:ℝ)*H ≤ n := by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]
  have h' : (b:ℝ)+a ≤ n := by linarith [show (0:ℝ) ≤ m*H by positivity]
  linarith only [h',hp,mul_le_mul_of_nonneg_left hh hp]

theorem length_cost (hn : m*H+(a+b) = n) (hab : b ≤ a+1)
    (h1 : (m:ℝ)*H ≤ θ*n) (h2 : θ*n < (m:ℝ)*H+H) (hγ : 0 ≤ γ) :
    exp (γ * H * log 2)^m * (m * ((2:ℝ)^H*H)+(b+a)) * 2^b ≤
      overhead H * (n+1) * exp (slope γ θ * n * log 2) := by
  have h : (m:ℝ)*H + (a+b) = n := by exact_mod_cast hn
  have hab' : (b:ℝ) ≤ a+1 := by exact_mod_cast hab
  have hh : (m:ℝ)*(γ*H) + b ≤ ((H:ℝ)+1) + slope γ θ*n := by
    unfold slope
    linarith only [h,hab',h2,mul_le_mul_of_nonneg_left h1 hγ,Nat.cast_nonneg (α:=ℝ) H]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hx : exp (γ * H * log 2)^m * 2^b ≤
      exp (((H:ℝ)+1)*log 2) * exp (slope γ θ * n * log 2) := by
    have he : (2:ℝ)^b = exp (b*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hh hlog.le]
  calc
    _ = (exp (γ * H * log 2)^m * 2^b) * (m * ((2:ℝ)^H*H)+(b+a)) := by ring
    _ ≤ (exp (((H:ℝ)+1)*log 2) * exp (slope γ θ * n * log 2)) * ((2^H+1) * (n+1:ℝ)) :=
      mul_le_mul hx (count hn) (by positivity) (by positivity)
    _ = _ := by unfold overhead;ring

theorem unabsorbed (F : Type) [Field F] [Finite F] (γ : ℝ) (hγ : rate < γ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ C * exp (B*θ*n*log 2) ∧
        Universal F n d (C * (n+1) * exp (slope γ θ * n * log 2)) := by
  have hp := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  obtain ⟨H,hH,g⟩ := fixed_extension F (ringChar F) (local_rate γ hγ)
  have hG : 0 ≤ γ := le_trans (by norm_num [rate]) hγ.le
  refine ⟨growth H (ringChar F), H + overhead H, growth_pos hH hp.one_lt,
    by unfold overhead;positivity,?_⟩
  intro n θ hθ hθ'
  obtain ⟨m,a,b,hn,hab,hba,h1,h2⟩ := lengths hH n hθ hθ'
  refine ⟨H * (ringChar F)^(m*2^H),Nat.mul_pos hH (pow_pos hp.pos _),?_,?_⟩
  · apply (secret hH hp.one_lt h1).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold overhead;positivity))
      (exp_pos _).le
  · apply (g m a b n hn hab).mono
    apply (length_cost hn hba h1 h2 hG).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end
end MultilinearSharing.LocalRate
end

/-! ## LocalTradeoff -/
section
/-! Uniform length/total-share tradeoff and the full-budget endpoint. -/
namespace MultilinearSharing
open Real
namespace LocalRate
noncomputable section

def loss (γ δ : ℝ) := 1 + ((δ-γ)*log 2)⁻¹

theorem loss_ge {γ δ : ℝ} (h : γ < δ) : 1 ≤ loss γ δ := by
  have h1 := sub_pos.mpr h
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold loss
  exact le_add_of_nonneg_right (by positivity)

theorem absorb (n : ℕ) {γ δ : ℝ} (h : γ < δ) :
    (n+1:ℝ) * exp (γ*n*log 2) ≤ loss γ δ * exp (δ*n*log 2) := by
  let u := (δ-γ)*log 2
  have hu : 0 < u := mul_pos (sub_pos.mpr h) (log_pos (by norm_num))
  have he : (n:ℝ) ≤ u⁻¹ * exp (u*n) := by
    rw [le_inv_mul_iff₀ hu]
    linarith [add_one_le_exp (u*n)]
  have he' : (1:ℝ) ≤ exp (u*n) := Real.one_le_exp_iff.mpr (by positivity)
  have h1 : (n+1:ℝ) ≤ loss γ δ * exp (u*n) := by
    change (n:ℝ)+1 ≤ (1+u⁻¹)*exp (u*n)
    linarith
  apply (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,show u*n+γ*n*log 2 = δ*n*log 2 by unfold u; ring]

theorem tradeoff_of_rate (F : Type) [Field F] [Finite F] (δ : ℝ) (hδ : rate < δ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ C * exp (B*θ*n*log 2) ∧
        Universal F n d (C * (n+1) * exp ((1/2-(1/2-δ)*θ)*n*log 2)) ∧
        (θ=1 → Universal F n d (C*exp (δ*n*log 2))) := by
  obtain ⟨γ,hγ,h⟩ := exists_between hδ
  obtain ⟨B,C,hB,hC,hg⟩ := unabsorbed F γ hγ
  have hC' := le_mul_of_one_le_right hC.le (loss_ge h)
  refine ⟨B,C*loss γ δ,hB,hC.trans_le hC',?_⟩
  intro n θ hθ hθ'
  obtain ⟨d,hd,h1,h2⟩ := hg n θ hθ hθ'
  refine ⟨d,hd,h1.trans (mul_le_mul_of_nonneg_right hC' (exp_pos _).le),?_,?_⟩
  · apply h2.mono
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hsl : slope γ θ ≤ 1/2-(1/2-δ)*θ := by
      unfold slope
      linarith only [mul_le_mul_of_nonneg_right h.le hθ]
    have hnew := hC.trans_le hC'
    gcongr
  · intro hh
    subst θ
    apply h2.mono
    rw [show slope γ 1 = γ by unfold slope;ring, mul_assoc C _ _, mul_assoc C (loss γ δ) _]
    exact mul_le_mul_of_nonneg_left (absorb n h) hC.le

end
end LocalRate

theorem tradeoff (F : Type) [Field F] [Finite F] :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ C * exp (B*θ*n*log 2) ∧
        Universal F n d (C * (n+1) * exp ((1/2-(1/2-0.34533)*θ)*n*log 2)) ∧
        (θ=1 → Universal F n d (C * exp (0.34533*n*log 2))) :=
  LocalRate.tradeoff_of_rate F _ (by norm_num [LocalRate.rate])

end MultilinearSharing
end

/-! ## LocalBudget -/
section
/-! A strict dimension cap for each n, including the finite initial range. -/
namespace MultilinearSharing
open Real
namespace LocalRate
noncomputable section

private theorem scalar_fallback (F : Type) [Field F] [Finite F] (n : ℕ) :
    Universal F n 1 ((n:ℝ)*2^n) := by
  have h := trivial_works F (fun _ : Fin 0 → Bool => True) (fun _ => True)
    (fun a b _ _ _ => Subsingleton.elim a b)
  obtain ⟨L,_⟩ := h.toLocal
  have hp := CharP.char_is_prime F (ringChar F)
  have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  have g := fixed F F (ringChar F) L 0 0 n n (by simp) (Nat.zero_le _)
  simpa using g

theorem capped (F : Type) [Field F] [Finite F] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ n : ℕ,
      ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ exp (ρ*n*log 2) ∧
        Universal F n d (C * exp ((1/2-γ)*n*log 2)) := by
  obtain ⟨B,C,hB,hC,g⟩ := tradeoff F
  let θ := min 1 (ρ/(2*B))
  have hθ : 0 < θ := lt_min zero_lt_one (by positivity)
  have hθ' : θ ≤ 1 := min_le_left _ _
  have hBθ : B*θ ≤ ρ/2 := by
    have h : θ ≤ ρ/(2*B) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  let γ := (1/2-0.34533)*θ/2
  have hγ : 0 < γ := div_pos (mul_pos (by norm_num) hθ) (by norm_num)
  have hγ' : γ < 1/2 := by unfold γ;linarith
  let α := 1/2-(1/2-0.34533)*θ
  have hα : α < 1/2-γ := by
    unfold α γ at *
    linarith
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := exists_nat_gt (log C / (ρ/2*log 2))
  have hN' := (div_lt_iff₀ (by positivity)).mp hN
  let C' := C * loss α (1/2-γ)
  have hC' : 0 < C' := mul_pos hC (zero_lt_one.trans_le (loss_ge hα))
  refine ⟨γ,C' + N*2^N,hγ,by positivity,?_⟩
  intro n
  by_cases hn : N ≤ n
  · obtain ⟨d,hd,hsize,hcost,_⟩ := g n θ hθ.le hθ'
    refine ⟨d,hd,?_,hcost.mono ?_⟩
    · have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn
      have hcl : log C ≤ ρ/2*n*log 2 := by
        linarith only [hN',mul_le_mul_of_nonneg_right hnn
          (show 0 ≤ ρ/2*log 2 by positivity)]
      apply hsize.trans
      conv => lhs;lhs;rw [← exp_log hC]
      rw [← exp_add,exp_le_exp]
      linarith only [hcl,mul_le_mul_of_nonneg_right hBθ (show 0 ≤ (n:ℝ)*log 2 by positivity)]
    · calc
        _ ≤ C'*exp ((1/2-γ)*n*log 2) := by
          unfold C'
          rw [mul_assoc C _ _,mul_assoc C (loss α (1/2-γ)) _]
          exact mul_le_mul_of_nonneg_left (absorb n hα) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (exp_pos _).le
  · refine ⟨1,Nat.one_pos,?_,(scalar_fallback F n).mono ?_⟩
    · rw [Nat.cast_one]
      exact one_le_exp_iff.mpr (by positivity)
    · have hnn := (not_le.mp hn).le
      have hsmall : (n:ℝ)*2^n ≤ N*2^N := by gcongr;norm_num
      have hex : 1 ≤ exp ((1/2-γ)*n*log 2) := by
        apply one_le_exp_iff.mpr
        have := sub_pos.mpr hγ'
        positivity
      exact hsmall.trans ((le_add_of_nonneg_left hC'.le).trans
        (le_mul_of_one_le_right (by positivity) hex))

end
end LocalRate
end MultilinearSharing
end

/-! ## LocalPadding -/
section
/-! Changing the secret length by independent copies, with exact joint
privacy derived from the count definition of Scheme. -/
namespace MultilinearSharing
namespace LocalRate
noncomputable section

variable {F V W U I J : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] {k r : ℕ}

theorem retract [Finite U] [Finite V] (h : Module.finrank F U ≤ Module.finrank F V) :
    ∃ (e : U →ₗ[F] V) (d : V →ₗ[F] U), ∀ x, d (e x) = x := by
  let a := (Module.finBasis F U).equivFun
  let b := (Module.finBasis F V).equivFun
  let f := Fin.castLEEmb h
  let p := LinearMap.funLeft F F f
  have hp : Function.Surjective p := f.injective.surjective_comp_right
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨b.symm.toLinearMap.comp (s.comp a.toLinearMap),
    a.symm.toLinearMap.comp (p.comp b.toLinearMap),?_⟩
  intro x
  have h1 : p (s (a x)) = a x := LinearMap.congr_fun hs (a x)
  change a.symm (p (b (b.symm (s (a x))))) = x
  rw [b.apply_symm_apply,h1,a.symm_apply_apply]

def parallel (inS : U →ₗ[F] (Fin k → V)) (inM : (Fin k → V) →ₗ[F] (Fin r → U))
    (g : V × W →ₗ[F] (J → V)) : U × (Fin k → W) →ₗ[F] (J × Fin r → U) where
  toFun sw ij := inM (fun l => g (inS sw.1 l,sw.2 l) ij.1) ij.2
  map_add' a b := by
    ext ⟨j,i⟩
    change inM (fun l => g (inS (a.1+b.1) l, a.2 l + b.2 l) j) i = _
    have h : (fun l => g (inS (a.1+b.1) l,a.2 l+b.2 l) j) =
        (fun l => g (inS a.1 l,a.2 l) j) + (fun l => g (inS b.1 l,b.2 l) j) := by
      funext l
      rw [map_add,Pi.add_apply,← Prod.mk_add_mk,map_add]
      rfl
    rw [h,map_add]
    rfl
  map_smul' c a := by
    ext ⟨j,i⟩
    change inM (fun l => g (inS (c • a.1) l, c • a.2 l) j) i = _
    have h : (fun l => g (inS (c • a.1) l,c • a.2 l) j) =
        c • (fun l => g (inS a.1 l,a.2 l) j) := by
      funext l
      rw [map_smul,Pi.smul_apply]
      change g (c • (inS a.1 l,a.2 l)) j = _
      rw [map_smul]
      rfl
    rw [h,map_smul]
    rfl

def readback (outS : (Fin k → V) →ₗ[F] U) (outM : (Fin r → U) →ₗ[F] (Fin k → V))
    (g : (J → V) →ₗ[F] V) : (J × Fin r → U) →ₗ[F] U where
  toFun z := outS fun l => g (fun j => outM (fun i => z (j,i)) l)
  map_add' a b := by
    have h (j : J) : (fun i => (a+b) (j,i)) = (fun i => a (j,i)) + (fun i => b (j,i)) := rfl
    rw [← map_add]
    apply congrArg outS
    funext l
    rw [Pi.add_apply, ← map_add]
    apply congrArg g
    funext j
    rw [h,map_add]
    rfl
  map_smul' c a := by
    have h (j : J) : (fun i => (c • a) (j,i)) = c • (fun i => a (j,i)) := rfl
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg outS
    funext l
    rw [Pi.smul_apply, ← map_smul]
    apply congrArg g
    funext j
    rw [h,map_smul]
    rfl

theorem invisible [Finite W] (g : V × W →ₗ[F] (J → V)) (p : J → I) (y : I → Bool)
    (h : ∀ s t (event : ({j // y (p j) = true} → V) → Prop),
        Nat.card {w : W // event (fun j => g (s,w) j.val)} =
        Nat.card {w : W // event (fun j => g (t,w) j.val)}) (s : V) :
    ∃ w : W, ∀ j, y (p j) = true → g (s,w) j = 0 := by
  let event := fun z : {j // y (p j) = true} → V => ∀ j, z j = 0
  have hz : Nonempty {w : W // event (fun j => g (0,w) j.val)} := by
    refine ⟨⟨0,?_⟩⟩
    intro j
    change g 0 j.val = 0
    rw [map_zero]
    rfl
  have hs : 0 < Nat.card {w : W // event (fun j => g (s,w) j.val)} := by
    rw [h s 0 event]
    exact Nat.card_pos
  obtain ⟨w,hw⟩ := (Nat.card_pos_iff.mp hs).1.some
  exact ⟨w,fun j hj => hw ⟨j,hj⟩⟩

end
end LocalRate

open LocalRate
variable {F I : Type} [Field F] [Finite F] {f : (I → Bool) → Prop}
variable {n d d' k r : ℕ}

theorem Scheme.resize (h : Scheme F f d n) (hlo : d' ≤ k*d) (hhi : k*d ≤ r*d') :
    Scheme F f d' (n*r) := by
  classical
  obtain ⟨V,W,J,gV,mV,fV,gW,mW,fW,fJ,hV,hJ,p,g,recov,priv⟩ := h
  let U := Fin d' → F
  have hr : Module.finrank F U = d' := by simp [U]
  have hs : Module.finrank F (Fin k → V) = k*d := by
    rw [Module.finrank_pi_fintype]
    simp [hV]
  have ht : Module.finrank F (Fin r → U) = r*d' := by
    rw [Module.finrank_pi_fintype]
    simp [hr]
  obtain ⟨iS,oS,hS⟩ := retract (show Module.finrank F U ≤ Module.finrank F (Fin k → V)
    by rw [hr,hs]; exact hlo)
  obtain ⟨iM,oM,hM⟩ := retract (show Module.finrank F (Fin k → V) ≤ Module.finrank F (Fin r → U)
    by rw [hs,ht];exact hhi)
  let q := fun j : J × Fin r => p j.1
  let G := parallel iS iM g
  refine ⟨U,Fin k → W,J × Fin r,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,hr,?_,q,G,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hJ
  · intro x hx
    obtain ⟨R,hR⟩ := recov x hx
    refine ⟨readback oS oM R,?_⟩
    intro s w z hz
    have hL : (fun l => R (fun j => oM (fun i => z (j,i)) l)) = iS s := by
      funext l
      apply hR (iS s l) (w l)
      intro j hj
      have hg : (fun i => z (j,i)) = iM (fun k' => g (iS s k',w k') j) :=
        funext (fun i => hz (j,i) hj)
      rw [hg,hM]
    exact (congrArg oS hL).trans (hS s)
  · intro y hy s t event
    choose u hu using fun l => invisible g p y (priv y hy) (iS (t-s) l)
    let e := Equiv.addRight u
    apply Nat.card_congr
    refine e.subtypeEquiv ?_
    intro w
    apply iff_of_eq
    apply congrArg event
    funext j
    have hz : (fun l => g (iS (t-s) l,u l) j.val.1) = 0 :=
      funext (fun l => hu l _ j.property)
    have hz' : G (t-s,u) j.val = 0 := by
      change iM _ j.val.2 = 0
      rw [hz,map_zero]
      rfl
    change G (s,w) j.val = G (t,w+u) j.val
    rw [show (t,w+u) = (s,w)+(t-s,u) by ext <;> simp,
      map_add, Pi.add_apply,hz',add_zero]

theorem Scheme.scalar (h : Scheme F f d n) (hd : 0 < d) :
    Scheme F f 1 (n*d) :=
  h.resize (k:=1) (by simpa) (by simp)

theorem Scheme.pad (h : Scheme F f d n) (hd : 0 < d) (hdd : d ≤ d') :
    Scheme F f d' (n*2) := by
  apply h.resize (k:=d'/d+1)
  · rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  · rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hdd

end MultilinearSharing
end

/-! ## LocalGeneral -/
section
/-! Arbitrary finite-dimensional share slots. Total is counted in field
elements. Distinct slots may have the same player label. -/
namespace MultilinearSharing
noncomputable section

variable {F I : Type} [Field F] {f : (I → Bool) → Prop} {n d d' k : ℕ}

def Sharing (F : Type) [Field F] (f : (I → Bool) → Prop) (d total : ℕ) : Prop :=
  ∃ (V W J : Type) (E : J → Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Finite V)
    (_ : AddCommGroup W) (_ : Module F W) (_ : Fintype W) (_ : Fintype J)
    (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module F (E j)) (_ : ∀ j, Finite (E j)),
    Module.finrank F V = d ∧ (∑ j, Module.finrank F (E j)) ≤ total ∧
    ∃ (p : J → I) (g : V × W →ₗ[F] ((j : J) → E j)),
      (∀ x, f x → ∃ R : ((j : J) → E j) →ₗ[F] V,
        ∀ s w z, (∀ j, x (p j) = true → z j = g (s,w) j) → R z = s) ∧
      (∀ y, ¬f y → ∀ s t (event : ((j : {j // y (p j) = true}) → E j.val) → Prop),
        Nat.card {w : W // event (fun j => g (s,w) j.val)} =
        Nat.card {w : W // event (fun j => g (t,w) j.val)})

theorem Scheme.sharing (h : Scheme F f d n) : Sharing F f d (n*d) := by
  obtain ⟨V,W,J,gV,mV,fV,gW,mW,fW,fJ,hV,hJ,p,g,recov,priv⟩ := h
  refine ⟨V,W,J,fun _ => V,gV,mV,fV,gW,mW,fW,fJ,fun _ => gV,fun _ => mV,
    fun _ => fV,hV,?_,p,g,recov,priv⟩
  simpa [hV] using Nat.mul_le_mul_right d hJ

namespace LocalRate
variable {V W U J : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] {E : J → Type} [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)]

theorem hide [Finite W] (g : V × W →ₗ[F] ((j : J) → E j)) (p : J → I) (y : I → Bool)
    (h : ∀ s t (event : ((j : {j // y (p j) = true}) → E j.val) → Prop),
        Nat.card {w : W // event (fun j => g (s,w) j.val)} =
        Nat.card {w : W // event (fun j => g (t,w) j.val)}) (s : V) :
    ∃ w : W, ∀ j, y (p j) = true → g (s,w) j = 0 := by
  let event := fun z : ((j : {j // y (p j) = true}) → E j.val) => ∀ j, z j = 0
  have hz : Nonempty {w : W // event (fun j => g (0,w) j.val)} := by
    refine ⟨⟨0,?_⟩⟩
    intro j
    change g 0 j.val = 0
    rw [map_zero]
    rfl
  have hs : 0 < Nat.card {w : W // event (fun j => g (s,w) j.val)} := by
    rw [h s 0 event]
    exact Nat.card_pos
  obtain ⟨w,hw⟩ := (Nat.card_pos_iff.mp hs).1.some
  exact ⟨w,fun j hj => hw ⟨j,hj⟩⟩

def copies (e : U →ₗ[F] (Fin k → V)) (g : V × W →ₗ[F] ((j : J) → E j)) :
    U × (Fin k → W) →ₗ[F] ((j : J) → Fin k → E j) where
  toFun sw j l := g (e sw.1 l,sw.2 l) j
  map_add' a b := by
    funext j l
    change g (e (a.1+b.1) l,a.2 l+b.2 l) j = _
    rw [map_add,Pi.add_apply,← Prod.mk_add_mk,map_add]
    rfl
  map_smul' c a := by
    funext j l
    change g (e (c • a.1) l,c • a.2 l) j = _
    rw [map_smul,Pi.smul_apply]
    change g (c • (e a.1 l,a.2 l)) j = _
    rw [map_smul]
    rfl

def readCopies (e : (Fin k → V) →ₗ[F] U) (g : ((j : J) → E j) →ₗ[F] V) :
    ((j : J) → Fin k → E j) →ₗ[F] U where
  toFun z := e (fun l => g (fun j => z j l))
  map_add' a b := by
    rw [← map_add]
    apply congrArg e
    funext l
    rw [Pi.add_apply, ← map_add]
    rfl
  map_smul' c a := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg e
    funext l
    rw [Pi.smul_apply,← map_smul]
    rfl

end LocalRate
open LocalRate

theorem Sharing.resize [Finite F] (h : Sharing F f d n) (hlo : d' ≤ k*d) :
    Sharing F f d' (k*n) := by
  classical
  obtain ⟨V,W,J,E,gV,mV,fV,gW,mW,fW,fJ,gE,mE,fE,hV,hJ,p,g,recov,priv⟩ := h
  let U := Fin d' → F
  have hr : Module.finrank F U = d' := by simp [U]
  have hs : Module.finrank F (Fin k → V) = k*d := by
    rw [Module.finrank_pi_fintype]
    simp [hV]
  obtain ⟨iS,oS,hS⟩ := retract (show Module.finrank F U ≤ Module.finrank F (Fin k → V)
    by rw [hr,hs]; exact hlo)
  let G := copies iS g
  refine ⟨U,Fin k → W,J,fun j => Fin k → E j,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hr,?_,p,G,?_,?_⟩
  · have hE (j : J) : Module.finrank F (Fin k → E j) = k * Module.finrank F (E j) := by
      rw [Module.finrank_pi_fintype]
      simp
    simp_rw [hE]
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hJ
  · intro x hx
    obtain ⟨R,hR⟩ := recov x hx
    refine ⟨readCopies oS R,?_⟩
    intro s w z hz
    have hL : (fun l => R (fun j => z j l)) = iS s := by
      funext l
      apply hR (iS s l) (w l)
      intro j hj
      exact congrFun (hz j hj) l
    exact (congrArg oS hL).trans (hS s)
  · intro y hy s t event
    choose u hu using fun l => hide g p y (priv y hy) (iS (t-s) l)
    let e := Equiv.addRight u
    apply Nat.card_congr
    refine e.subtypeEquiv ?_
    intro w
    apply iff_of_eq
    apply congrArg event
    funext j
    have hz : G (t-s,u) j.val = 0 := funext (fun l => hu l _ j.property)
    change G (s,w) j.val = G (t,w+u) j.val
    rw [show (t,w+u) = (s,w)+(t-s,u) by ext <;> simp,
      map_add, Pi.add_apply,hz,add_zero]

theorem Sharing.scalar [Finite F] (h : Sharing F f d n) (hd : 0 < d) :
    Sharing F f 1 n := by
  simpa using h.resize (d':=1) (k:=1) (by simpa)

theorem Sharing.pad [Finite F] (h : Sharing F f d n) (hd : 0 < d) (hdd : d ≤ d') :
    ∃ n', Sharing F f d' n' ∧ n'*d ≤ 2*n*d' := by
  have h1 : d' ≤ (d'/d+1)*d := by
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  have h2 : (d'/d+1)*d ≤ 2*d' := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hdd
  refine ⟨_,h.resize h1,?_⟩
  linarith only [Nat.mul_le_mul_right n h2]

end
end MultilinearSharing
end

/-! ## LocalCertificate -/
section
/-! From a supported identity decomposition to a linear sharing scheme
charging the dimension of each participant matrix image. -/
namespace MultilinearSharing
open Finset Matrix
noncomputable section

namespace LocalRate
variable {K I X Y D : Type} [Field K] [Fintype I] [Fintype Y] [DecidableEq Y] [Fintype D]

def mask (b : Y) : ((D → K) × (Y → D → K)) →ₗ[K] (Y × D → K) where
  toFun sw yv := pads b sw.1 sw.2 yv.1 yv.2
  map_add' a c := by
    have hp : pads b (a.1+c.1) (a.2+c.2) = pads b a.1 a.2 + pads b c.1 c.2 := by
      funext y
      simp [pads,Pi.single_apply,Finset.sum_add_distrib]
      split <;> abel
    funext y
    exact congrFun (congrFun hp y.1) y.2
  map_smul' c a := by
    have hp : pads b (c • a.1) (c • a.2) = c • pads b a.1 a.2 := by
      funext y
      simp [pads,Pi.single_apply,← Finset.smul_sum,smul_add,smul_sub]
    funext y
    exact congrFun (congrFun hp y.1) y.2

abbrev Img (T : I → Matrix (X × D) (Y × D) K) (i : I) :=
  LinearMap.range (T i).mulVecLin

def disclose (b : Y) (T : I → Matrix (X × D) (Y × D) K) :
    ((D → K) × (Y → D → K)) →ₗ[K] ((i : I) → Img T i) :=
  LinearMap.pi fun i => (T i).mulVecLin.rangeRestrict.comp (mask b)

def sumAt (a : X) (T : I → Matrix (X × D) (Y × D) K) :
    ((i : I) → Img T i) →ₗ[K] (D → K) where
  toFun z u := ∑ i, (z i).val (a,u)
  map_add' z z' := by ext; simp [Finset.sum_add_distrib]
  map_smul' c z := by ext; simp [Finset.mul_sum]

variable {T : I → Matrix (X × D) (Y × D) K}

omit [Fintype I] [DecidableEq Y] in
theorem zero_row {i : I} {a : X} (h : ∀ y u v, T i (a,u) (y,v) = 0)
    (z : Img T i) (u : D) : z.val (a,u) = 0 := by
  obtain ⟨w,hw⟩ := z.property
  rw [← hw]
  simp [Matrix.mulVecLin,Matrix.mulVec,dotProduct,h]

theorem sumAt_disclose [DecidableEq D] (a : X) (b : Y)
    (h : ∀ x y u v, ∑ i, T i (x,u) (y,v) = (1 : Matrix D D K) u v)
    (s : D → K) (w : Y → D → K) :
    sumAt a T (disclose b T (s,w)) = s := by
  funext u
  change (∑ i, ∑ yv : Y × D, T i (a,u) yv * pads b s w yv.1 yv.2) = s u
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,h,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  simpa only [Finset.sum_apply] using congrFun (pads_sum b s w) u

omit [Fintype I] in
theorem stay_hidden (a b : Y) (i : I) (h : ∀ x u v, T i (x,u) (b,v) = 0)
    (s t : D → K) (w : Y → D → K) :
    disclose a T (s,w) i = disclose a T (t,w+Pi.single b (t-s)) i := by
  apply Subtype.ext
  funext ⟨x,u⟩
  change (∑ yv : Y × D, T i (x,u) yv * pads a s w yv.1 yv.2) =
    ∑ yv : Y × D, T i (x,u) yv * pads a t (w+Pi.single b (t-s)) yv.1 yv.2
  rw [pads_translate]
  apply Finset.sum_congr rfl
  rintro ⟨y,v⟩ _
  by_cases hy : y = b
  · subst y
    simp [h]
  · simp [hy]

end LocalRate
open LocalRate

set_option maxHeartbeats 900000 in
theorem matrix_certificate (F : Type) [Field F] {K I X Y D : Type} [Field K] [Algebra F K]
    [Finite K] [Fintype I] [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]
    (f : (I → Bool) → Prop) (h0 : ¬f ⊥) (x : X → I → Bool) (y : Y → I → Bool)
    (hx : ∀ a, f a → ∃ u, x u = a) (hy : ∀ b, ¬f b → ∃ v, y v = b)
    (T : I → Matrix (X × D) (Y × D) K)
    (hs : ∀ i a b u v, T i (a,u) (b,v) ≠ 0 → x a i = true ∧ y b i ≠ true)
    (hu : ∀ a b u v, ∑ i, T i (a,u) (b,v) = (1 : Matrix D D K) u v) :
    Sharing F f (Module.finrank F K * Fintype.card D)
      (Module.finrank F K * ∑ i, (T i).rank) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨b,_⟩ := hy ⊥ h0
  let V := D → K
  let E : I → Type := fun i => ↥(Img T i)
  let g := disclose b T
  refine ⟨V,Y → V,I,E,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ?_,?_,id,g.restrictScalars F,?_,?_⟩
  · rw [← Module.finrank_mul_finrank F K V,show Module.finrank K V = Fintype.card D
      from Module.finrank_pi _]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Module.finrank_mul_finrank F K (E i)]
    exact le_rfl
  · intro a ha
    obtain ⟨u,rfl⟩ := hx a ha
    refine ⟨(sumAt u T).restrictScalars F,?_⟩
    intro s w z hz
    change sumAt u T z = s
    apply Eq.trans _ (sumAt_disclose u b hu s w)
    funext v
    change (∑ i, (z i).val (u,v)) = ∑ i, (g (s,w) i).val (u,v)
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x u i = true
    · exact congrArg (fun m : E i => m.val (u,v)) (hz i h)
    have hzero : ∀ c j k, T i (u,j) (c,k) = 0 :=
      fun c j k => Classical.byContradiction fun hn => h (hs _ _ _ _ _ hn).1
    exact (zero_row hzero (z i) v).trans (zero_row hzero (g (s,w) i) v).symm
  · intro a ha s t event
    obtain ⟨v,rfl⟩ := hy a ha
    let e := Equiv.addRight (Pi.single v (t-s) : Y → V)
    apply Nat.card_congr
    refine e.subtypeEquiv ?_
    intro w
    apply iff_of_eq
    apply congrArg event
    funext i
    apply stay_hidden b v i.val
    exact fun a j k => Classical.byContradiction fun hn => (hs _ _ _ _ _ hn).2 i.property

end
end MultilinearSharing
end

/-! ## LocalRank -/
section
/-! Elementary rank identities used in the participant-matrix comparison. -/
namespace MultilinearSharing.LocalRate
open Matrix
open scoped Kronecker
noncomputable section

variable {F K X Y Z W I : Type} [Field F] [Field K]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype I]

theorem rank_data (A : Matrix X Y F) :
    (∃ (P : Matrix X (Fin A.rank) F) (Q : Matrix (Fin A.rank) Y F), A = P*Q) ∧
    (∃ (L : Matrix (Fin A.rank) X F) (R : Matrix Y (Fin A.rank) F), L*A*R = 1) := by
  classical
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[F] (Fin A.rank → F) :=
    (Module.finBasis F (LinearMap.range f)).equivFun
  let s := (LinearMap.range f).subtype
  let t := f.rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨h,hh⟩ := t.exists_rightInverse_of_surjective f.range_rangeRestrict
  have he : LinearMap.toMatrix' f = A := by
    rw [show f = Matrix.toLin' A from (Matrix.toLin'_apply' A).symm]
    exact LinearMap.toMatrix'_toLin' A
  constructor
  · let P := s.comp e.symm.toLinearMap
    let Q := e.toLinearMap.comp t
    have h₁ : P.comp Q = f := by
      ext x i
      simp only [P,Q,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]
      rfl
    exact ⟨LinearMap.toMatrix' P,LinearMap.toMatrix' Q,
      by rw [← LinearMap.toMatrix'_comp,h₁,he]⟩
  · let L := e.toLinearMap.comp g
    let R := h.comp e.symm.toLinearMap
    have h₁ : (L.comp f).comp R = LinearMap.id := by
      apply LinearMap.ext
      intro x
      have hh' : t (h (e.symm x)) = e.symm x := LinearMap.congr_fun hh (e.symm x)
      have hg' : g (s (e.symm x)) = e.symm x := LinearMap.congr_fun hg (e.symm x)
      change e (g (s (t (h (e.symm x))))) = x
      rw [hh',hg',e.apply_symm_apply]
    refine ⟨LinearMap.toMatrix' L,LinearMap.toMatrix' R,?_⟩
    have h₂ := congrArg LinearMap.toMatrix' h₁
    rwa [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id] at h₂

omit [Fintype X] in
theorem rank_factor {A : Matrix X Y F} (P : Matrix X Z F) (Q : Matrix Z Y F)
    (h : A = P*Q) : A.rank ≤ Fintype.card Z := by
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem rank_contract [DecidableEq Z] {A : Matrix X Y F}
    (L : Matrix Z X F) (R : Matrix Y Z F) (h : L*A*R = 1) :
    Fintype.card Z ≤ A.rank := by
  have hh := (rank_mul_le_left (L*A) R).trans (rank_mul_le_right L A)
  rwa [h,rank_one] at hh

theorem rank_change (e : F →+* K) (A : Matrix X Y F) : (A.map e).rank = A.rank := by
  obtain ⟨⟨P,Q,h⟩,⟨L,R,h'⟩⟩ := rank_data A
  apply le_antisymm
  · have h₁ := rank_factor (A:=A.map e) (P.map e) (Q.map e)
      (by rw [← Matrix.map_mul]; exact congrArg (fun M : Matrix X Y F => M.map e) h)
    rwa [Fintype.card_fin] at h₁
  · have h₂ := rank_contract (A:=A.map e) (L.map e) (R.map e)
      (by rw [← Matrix.map_mul,← Matrix.map_mul,h',Matrix.map_one _ (map_zero _) (map_one _)])
    rwa [Fintype.card_fin] at h₂

theorem rank_kron (A : Matrix X Y F) (B : Matrix Z W F) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨⟨P,Q,h⟩,⟨L,R,h'⟩⟩ := rank_data A
  obtain ⟨⟨P',Q',k⟩,⟨L',R',k'⟩⟩ := rank_data B
  apply le_antisymm
  · have h₁ := rank_factor (A:=A ⊗ₖ B) (P ⊗ₖ P') (Q ⊗ₖ Q')
      (by rw [← mul_kronecker_mul]; exact congrArg₂ (fun M N => M ⊗ₖ N) h k)
    simpa only [Fintype.card_prod,Fintype.card_fin] using h₁
  · have h₂ := rank_contract (A:=A ⊗ₖ B) (L ⊗ₖ L') (R ⊗ₖ R')
      (by rw [← mul_kronecker_mul,← mul_kronecker_mul,h',k',one_kronecker_one])
    simpa only [Fintype.card_prod,Fintype.card_fin] using h₂

theorem rank_sum (A : I → Matrix X Y F) :
    (∑ i, A i).rank ≤ ∑ i, (A i).rank := by
  choose P Q h using fun i => (rank_data (A i)).1
  let P' : Matrix X (Σ i, Fin (A i).rank) F := Matrix.of fun x t => P t.1 x t.2
  let Q' : Matrix (Σ i, Fin (A i).rank) Y F := Matrix.of fun t y => Q t.1 t.2 y
  have h1 : (∑ i, A i) = P'*Q' := by
    ext x y
    rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun M : Matrix X Y F => M x y) (h i)
  simpa [Fintype.card_sigma] using rank_factor P' Q' h1

end
end MultilinearSharing.LocalRate
end

/-! ## LocalRankCompare -/
section
/-! Rank comparison for supported participant matrices. -/
namespace MultilinearSharing
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {F K X Y I D : Type} [Field F] [Field K]
    [Fintype X] [Fintype Y] [Fintype I] [Fintype D] [DecidableEq D]

def rect (A : Matrix X Y F) (P : X → Prop) (Q : Y → Prop) : Matrix X Y F := by
  classical
  exact Matrix.of (fun x y => if P x ∧ Q y then A x y else 0)

omit [Fintype X] in
theorem rect_rank (A : Matrix X Y F) (P : X → Prop) (Q : Y → Prop)
    [Fintype {x // P x}] [Fintype {y // Q y}] :
    (rect A P Q).rank = (A.submatrix (Subtype.val (p:=P)) (Subtype.val (p:=Q))).rank := by
  classical
  let B := A.submatrix (Subtype.val (p:=P)) (Subtype.val (p:=Q))
  obtain ⟨U,V,h⟩ := (LocalRate.rank_data B).1
  let U' : Matrix X (Fin B.rank) F := Matrix.of fun x j => if hx : P x then U ⟨x,hx⟩ j else 0
  let V' : Matrix (Fin B.rank) Y F := Matrix.of fun j y => if hy : Q y then V j ⟨y,hy⟩ else 0
  apply le_antisymm
  · have hg : rect A P Q = U'*V' := by
      ext x y
      by_cases hx : P x
      · by_cases hy : Q y
        · have he := congrArg (fun M : Matrix {x // P x} {y // Q y} F => M ⟨x,hx⟩ ⟨y,hy⟩) h
          simpa [rect,hx,hy,U',V',B,Matrix.mul_apply] using he
        · simp [rect,U',V',hy,Matrix.mul_apply]
      · simp [rect,U',V',hx,Matrix.mul_apply]
    simpa using LocalRate.rank_factor U' V' hg
  · have he : B = (rect A P Q).submatrix (Subtype.val (p:=P)) (Subtype.val (p:=Q)) := by
      ext x y
      simp [B,rect,x.property,y.property]
    change B.rank ≤ _
    rw [he]
    exact Matrix.rank_submatrix_le _ _ _

theorem rank_weighted (e : F →+* K) (A : Matrix X Y F) (P : I → X → Prop) (Q : I → Y → Prop)
    (T : I → Matrix (X × D) (Y × D) K)
    (hs : ∀ i x y u v, T i (x,u) (y,v) ≠ 0 → P i x ∧ Q i y)
    (hu : ∀ x y u v, ∑ i, T i (x,u) (y,v) = (1 : Matrix D D K) u v) :
    A.rank * Fintype.card D ≤ ∑ i, (rect A (P i) (Q i)).rank * (T i).rank := by
  classical
  let S := fun i => ((rect A (P i) (Q i)).map e ⊗ₖ T i).submatrix
    (fun a : X × D => (a.1,a)) (fun b : Y × D => (b.1,b))
  have hh : (∑ i, S i) = A.map e ⊗ₖ (1 : Matrix D D K) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [Matrix.sum_apply,kronecker_apply,← hu,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change e (rect A (P i) (Q i) x y) * T i (x,u) (y,v) = e (A x y) * T i (x,u) (y,v)
    by_cases h : T i (x,u) (y,v) = 0
    · rw [h,mul_zero,mul_zero]
    · simp [rect,hs i x y u v h]
  have hi (i : I) : (S i).rank ≤ (rect A (P i) (Q i)).rank * (T i).rank := by
    have h := Matrix.rank_submatrix_le ((rect A (P i) (Q i)).map e ⊗ₖ T i)
      (fun a : X × D => (a.1,a)) (fun b : Y × D => (b.1,b))
    rw [LocalRate.rank_kron,LocalRate.rank_change] at h
    exact h
  have h := (LocalRate.rank_sum S).trans (Finset.sum_le_sum (fun i _ => hi i))
  rwa [hh,LocalRate.rank_kron,LocalRate.rank_change,Matrix.rank_one] at h

theorem rank_comparison (e : F →+* K) (A : Matrix X Y F)
    (P : I → X → Prop) (Q : I → Y → Prop) (T : I → Matrix (X × D) (Y × D) K)
    (hs : ∀ i x y u v, T i (x,u) (y,v) ≠ 0 → P i x ∧ Q i y)
    (hu : ∀ x y u v, ∑ i, T i (x,u) (y,v) = (1 : Matrix D D K) u v) :
    A.rank * Fintype.card D ≤
      (univ.sup fun i => (rect A (P i) (Q i)).rank) * ∑ i, (T i).rank := by
  apply (rank_weighted e A P Q T hs hu).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  exact fun i hi => Nat.mul_le_mul_right _ (Finset.le_sup (f:=fun i =>
    (rect A (P i) (Q i)).rank) hi)

end
end MultilinearSharing
end

/-! ## LocalSharingRank -/
section
/-! Derive the normalized rank bound from any finite linear sharing scheme
with possibly unequal share spaces, and apply it to universal upper bounds. -/
namespace MultilinearSharing
open Matrix Finset
noncomputable section
variable {F I X Y : Type} [Field F] [Fintype I] [Fintype X] [Fintype Y]
  {d n : ℕ} {f : (I → Bool) → Prop}

omit [Fintype X] in
private theorem single_slot {U : Type} [AddCommGroup U] [Module F U] [Finite U]
    (R : X → U →ₗ[F] (Fin d → F)) (D : Y × Fin d → U) :
    (Matrix.of (fun a : X × Fin d => fun b => R a.1 (D b) a.2)).rank ≤ Module.finrank F U := by
  let e := (Module.finBasis F U).equivFun
  let M := fun x => (R x).comp e.symm.toLinearMap
  let A : Matrix (X × Fin d) (Fin (Module.finrank F U)) F :=
    Matrix.of fun a k => LinearMap.toMatrix' (M a.1) a.2 k
  let B : Matrix (Fin (Module.finrank F U)) (Y × Fin d) F :=
    Matrix.of fun k b => e (D b) k
  rw [← Fintype.card_fin (Module.finrank F U)]
  apply LocalRate.rank_factor A B
  ext ⟨x,i⟩ b
  change R x (D b) i = Matrix.toLin' (LinearMap.toMatrix' (M x)) (e (D b)) i
  rw [Matrix.toLin'_toMatrix']
  simp only [M,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]

def max_local (A : Matrix X Y F) (x : X → I → Bool) (y : Y → I → Bool) : ℕ :=
  univ.sup (fun i => (rect A (fun u => x u i = true) (fun v => y v i ≠ true)).rank)

set_option maxHeartbeats 800000 in
theorem Sharing.rank_bound (h : Sharing F f d n)
    (A : Matrix X Y F) (x : X → I → Bool) (y : Y → I → Bool)
    (hx : ∀ a, f (x a)) (hy : ∀ b, ¬f (y b)) :
    A.rank * d ≤ max_local A x y * n := by
  classical
  obtain ⟨V,W,J,E,gV,mV,fV,gW,mW,fW,fJ,gE,mE,fE,hV,hJ,p,g,recov,priv⟩ := h
  subst d
  let D := Fin (Module.finrank F V)
  let e : V ≃ₗ[F] (D → F) := (Module.finBasis F V).equivFun
  let s := fun i : D => e.symm (Pi.single i 1)
  choose R hR using fun a => recov (x a) (hx a)
  choose w hw using fun b i => LocalRate.hide g p (y b) (priv _ (hy b)) (s i)
  let U := fun j a => e.toLinearMap.comp ((R a).comp (LinearMap.single F E j))
  let C := fun (j : J) (b : Y × D) => g (s b.2,w b.1 b.2) j
  let T := fun j => Matrix.of (fun a : X × D => fun b => U j a.1 (C j b) a.2)
  let P := fun j a => x a (p j) = true
  let Q := fun j b => y b (p j) ≠ true
  have hs : ∀ j a b u v, T j (a,u) (b,v) ≠ 0 → P j a ∧ Q j b := by
    intro j a b u v hne
    change e (R a (Pi.single j (C j (b,v)))) u ≠ 0 at hne
    constructor
    · by_contra hn
      have he : R a (Pi.single j (C j (b,v))) = 0 := by
        apply hR a 0 0
        intro k hk
        have hkj : k ≠ j := by rintro rfl;exact hn hk
        rw [Pi.single_eq_of_ne hkj]
        change 0 = g 0 k
        rw [map_zero]
        rfl
      simp [he] at hne
    · intro hn
      have he : C j (b,v) = 0 := hw b v j hn
      simp [he] at hne
  have hu : ∀ a b u v, ∑ j, T j (a,u) (b,v) = (1 : Matrix D D F) u v := by
    intro a b u v
    let L := (LinearMap.proj u : (D → F) →ₗ[F] F).comp (e.toLinearMap.comp (R a))
    change ∑ j, L (Pi.single j (g (s v,w b v) j)) = _
    rw [← map_sum,Finset.univ_sum_single]
    have he := hR a (s v) (w b v) (g (s v,w b v)) (fun _ _ => rfl)
    change e (R a (g (s v,w b v))) u = _
    rw [he]
    simp [s,Pi.single_apply,Matrix.one_apply]
  have hr := rank_comparison (RingHom.id F) A P Q T hs hu
  change A.rank * Fintype.card (Fin (Module.finrank F V)) ≤ _ at hr
  rw [Fintype.card_fin] at hr
  apply hr.trans
  apply Nat.mul_le_mul
  · apply Finset.sup_le_iff.mpr
    intro j _
    exact Finset.le_sup (s:=univ) (f:=fun i => (rect A (fun u => x u i = true)
      (fun v => y v i ≠ true)).rank) (mem_univ (p j))
  · apply le_trans _ hJ
    apply Finset.sum_le_sum
    intro j _
    exact single_slot (U j) (C j)

theorem Scheme.rank_bound (h : Scheme F f d n) (hd : 0 < d)
    (A : Matrix X Y F) (x : X → I → Bool) (y : Y → I → Bool)
    (hx : ∀ a, f (x a)) (hy : ∀ b, ¬f (y b)) :
    A.rank ≤ max_local A x y * n := by
  have hh := h.sharing.rank_bound A x y hx hy
  rw [← mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh hd

theorem Universal.rank_bound {N : ℕ} {r : ℝ} (h : Universal F N d r) (hd : 0 < d)
    {f : (Fin N → Bool) → Prop} (hf : Monotone f) (h0 : ¬f ⊥)
    (A : Matrix X Y F) (x : X → Fin N → Bool) (y : Y → Fin N → Bool)
    (hx : ∀ a, f (x a)) (hy : ∀ b, ¬f (y b)) :
    (A.rank:ℝ) ≤ max_local A x y * r := by
  obtain ⟨n,hn,hg⟩ := h
  have hh := (hg f hf h0).rank_bound hd A x y hx hy
  exact (show (A.rank:ℝ) ≤ max_local A x y * (n:ℝ) by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

end
end MultilinearSharing
end

/-! ## LocalScalar -/
section
/-! Transfer scalar lower bounds to arbitrary finite share spaces. -/
namespace MultilinearSharing
open Finset
noncomputable section

variable {F I : Type} [Field F] {f : (I → Bool) → Prop} {d n : ℕ}

/-- A scalar monotone span program with exactly r labeled rows.
A coefficient must vanish on each row whose label is unavailable. -/
def ScalarSpan (F : Type) [Field F] (f : (I → Bool) → Prop) (r : ℕ) : Prop :=
  ∃ (J C : Type) (_ : Fintype J) (_ : Fintype C), Fintype.card J = r ∧
    ∃ (p : J → I) (A : Matrix J C F) (v : C → F), v ≠ 0 ∧
      ∀ x, f x ↔ ∃ c : J → F, (∀ j, x (p j) ≠ true → c j = 0) ∧
        ∀ z, v z = ∑ j, c j * A j z

namespace LocalRate
variable {J : Type} [Fintype J] [DecidableEq J]
  {E : J → Type} [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)]

private theorem coord_sum {U : Type} [AddCommGroup U] [Module F U]
    (e : U ≃ₗ[F] (Fin d → F)) (u : U) :
    ∑ k, e u k • e.symm (Pi.single k 1) = u := by
  apply e.injective
  rw [map_sum]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem combination (L : ((j : J) → E j) →ₗ[F] F) (z : (j : J) → E j)
    (e : ∀ j, E j ≃ₗ[F] (Fin (Module.finrank F (E j)) → F)) :
    L z = ∑ j, ∑ k, L (Pi.single j ((e j).symm (Pi.single k 1))) * (e j (z j) k) := by
  have h : L z = ∑ j, L (Pi.single j (z j)) := by
    rw [← map_sum,Finset.univ_sum_single]
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  let S := L.comp (LinearMap.single F E j)
  have h1 := congrArg S (coord_sum (e j) (z j)).symm
  rw [map_sum] at h1
  apply h1.trans
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

end LocalRate
open LocalRate

set_option maxHeartbeats 800000 in
theorem Sharing.span (h : Sharing F f d n) (hd : 0 < d) :
    ∃ r ≤ n, ScalarSpan F f r := by
  classical
  obtain ⟨V,W,J,E,gV,mV,fV,gW,mW,fW,fJ,gE,mE,fE,hV,hJ,p,g,recov,priv⟩ := h
  let _ : Fintype V := Fintype.ofFinite V
  let e := fun j => (Module.finBasis F (E j)).equivFun
  let a := (Module.finBasis F V).equivFun
  let t : Fin (Module.finrank F V) := ⟨0,by omega⟩
  let S := (LinearMap.proj t : (Fin (Module.finrank F V) → F) →ₗ[F] F).comp a.toLinearMap
  let s₀ := a.symm (fun _ => 1)
  have hs : S s₀ = 1 := by simp [S,s₀]
  let J' := Σ j, Fin (Module.finrank F (E j))
  let v := fun z : V × W => S z.1
  let A : Matrix J' (V × W) F := Matrix.of fun i z => e i.1 (g z i.1) i.2
  refine ⟨∑ j, Module.finrank F (E j),hJ,J',V × W,inferInstance,inferInstance,
    by simp [J',Fintype.card_sigma],fun i => p i.1,A,v,?_,?_⟩
  · intro hv
    have hx := congrFun hv (s₀,0)
    change S s₀ = 0 at hx
    exact one_ne_zero (hs.symm.trans hx)
  intro x
  constructor
  · intro hx
    obtain ⟨R,hR⟩ := recov x hx
    let L := S.comp R
    refine ⟨fun i => L (Pi.single i.1 ((e i.1).symm (Pi.single i.2 1))),?_,?_⟩
    · rintro ⟨j,k⟩ hj
      have hz : R (Pi.single j ((e j).symm (Pi.single k 1))) = 0 := by
        apply hR 0 0
        intro i hi
        have hn : i ≠ j := by rintro rfl;exact hj hi
        rw [Pi.single_eq_of_ne hn]
        change 0 = g 0 i
        rw [map_zero]
        rfl
      exact (congrArg S hz).trans (map_zero S)
    · rintro ⟨s,w⟩
      rw [Fintype.sum_sigma]
      have hr := hR s w (g (s,w)) (fun _ _ => rfl)
      exact (congrArg S hr.symm).trans (combination L (g (s,w)) e)
  · rintro ⟨c,hc,hv⟩
    by_contra hx
    obtain ⟨w,hw⟩ := hide g p x (priv x hx) s₀
    have hz : v (s₀,w) = 0 := by
      rw [hv]
      apply Finset.sum_eq_zero
      rintro ⟨j,k⟩ _
      by_cases hj : x (p j) = true
      · change c ⟨j,k⟩ * e j (g (s₀,w) j) k = 0
        rw [hw j hj,map_zero]
        exact mul_zero _
      · rw [hc _ hj,zero_mul]
    exact one_ne_zero (hs.symm.trans hz)

/-- Apply any lower bound on the number of rows of a scalar span program. -/
theorem Sharing.scalar_lower (h : Sharing F f d n) (hd : 0 < d)
    (L : ℝ) (hL : ∀ r : ℕ, ScalarSpan F f r → L ≤ r) :
    L / d ≤ (n:ℝ) / d := by
  obtain ⟨r,hr,hg⟩ := h.span hd
  exact div_le_div_of_nonneg_right ((hL r hg).trans (by exact_mod_cast hr)) (by positivity)

end
end MultilinearSharing
end

#print axioms MultilinearSharing.LocalRate.local_rate
#print axioms MultilinearSharing.LocalRate.tradeoff_of_rate
#print axioms MultilinearSharing.Cyclic.dimension
#print axioms MultilinearSharing.select_word
#print axioms MultilinearSharing.select_table
#print axioms MultilinearSharing.telescope
#print axioms MultilinearSharing.cuts_length
#print axioms MultilinearSharing.separated_rank
#print axioms MultilinearSharing.balance_step
#print axioms MultilinearSharing.local_bound
#print axioms MultilinearSharing.local_endpoint
#print axioms MultilinearSharing.certified
#print axioms MultilinearSharing.ordinary
#print axioms MultilinearSharing.Cyclic.commute
#print axioms MultilinearSharing.Cyclic.diagonal
#print axioms MultilinearSharing.Cyclic.read
#print axioms MultilinearSharing.Cyclic.read_blend
#print axioms MultilinearSharing.nest_budget
#print axioms MultilinearSharing.last_budget
#print axioms MultilinearSharing.outer
#print axioms MultilinearSharing.fixed_extension
#print axioms MultilinearSharing.tradeoff
#print axioms MultilinearSharing.LocalRate.capped
#print axioms MultilinearSharing.Scheme.scalar
#print axioms MultilinearSharing.Scheme.pad
#print axioms MultilinearSharing.Sharing.scalar
#print axioms MultilinearSharing.Sharing.pad
#print axioms MultilinearSharing.matrix_certificate
#print axioms MultilinearSharing.rect_rank
#print axioms MultilinearSharing.rank_comparison
#print axioms MultilinearSharing.Sharing.rank_bound
#print axioms MultilinearSharing.Universal.rank_bound
#print axioms MultilinearSharing.Sharing.span
#print axioms MultilinearSharing.Sharing.scalar_lower
