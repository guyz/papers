import Mathlib

/-! Generalized from the algebra in Guy Zyskind, Random OT Extension by Binary
Tensor Packing, §§3–4. Width and tensor exponent are independent parameters.
Also checks the AND shares, row distribution and finite charging argument. -/

/-! ## Forms -/
section
/-! Binary quadratic forms. We normalize off-diagonal coefficients only after
    summing the local terms. This distinction is needed for taking powers. -/
noncomputable section
namespace VariablePacking

abbrev B := ZMod 2

lemma badd (x : B) : x + x = 0 := CharTwo.add_self_eq_zero _
lemma bsq (x : B) : x * x = x := by simpa only [pow_two] using ZMod.pow_card x
lemma bcases (x : B) : x = 0 ∨ x = 1 := by revert x; decide

lemma bcancel (x y : B) : x + (x + y) = y := by rw [← add_assoc, badd, zero_add]
lemma bcancel' (x y : B) : x + y + y = x := by rw [add_assoc, badd, add_zero]

def δ {I : Type} [DecidableEq I] (i j : I) : B := if i = j then 1 else 0

section
variable {I J W A : Type} [Fintype I] [Fintype J] [Fintype W] [Fintype A]

def quad (M : J → J → B) (x : J → B) := ∑ j, ∑ k, M j k * x j * x k

def mat (P : W → J → B) (x : J → B) : W → B := fun l => ∑ j, P l j * x j

def pull (P : W → J → B) (M : W → W → B) (j k : J) :=
  ∑ l, ∑ r, M l r * P l j * P r k

lemma quad_pull (P : W → J → B) (M : W → W → B) (x : J → B) :
    quad (pull P M) x = quad M (mat P x) := by
  simp only [quad, pull, mat, Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ j, ∑ k, ∑ l, ∑ r, M l r * P l j * P r k * x j * x k) =
      ∑ j, ∑ l, ∑ k, ∑ r, M l r * P l j * P r k * x j * x k from
    Fintype.sum_congr _ _ fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun l => ?_
  suffices (∑ j, ∑ k, ∑ r, M l r * P l j * P r k * x j * x k) =
      ∑ j, ∑ r, ∑ k, M l r * (P l j * x j) * (P r k * x k) by
    rw [this, Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun _ => Finset.sum_comm
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring

lemma quad_sum (M : I → J → J → B) (x : J → B) :
    quad (fun j k => ∑ i, M i j k) x = ∑ i, quad (M i) x := by
  simp only [quad, Finset.sum_mul]
  rw [show (∑ j, ∑ k, ∑ i, M i j k * x j * x k) =
      ∑ j, ∑ i, ∑ k, M i j k * x j * x k from
    Fintype.sum_congr _ _ fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]

lemma quad_scale (a : B) (M : J → J → B) (x : J → B) :
    quad (fun j k => a * M j k) x = a * quad M x := by
  simp only [quad, Finset.mul_sum, mul_assoc]

lemma quad_add (M N : J → J → B) (x : J → B) :
    quad (fun j k => M j k + N j k) x = quad M x + quad N x := by
  simp only [quad, add_mul, Finset.sum_add_distrib]

lemma quad_unit [DecidableEq J] (a b : J) (x : J → B) :
    quad (fun j k => δ j a * δ k b) x = x a * x b := by
  simp [quad, δ, ite_mul, mul_ite]

lemma quad_basis [DecidableEq J] (M : J → J → B) (a : J) :
    quad M (δ a) = M a a := by
  simp [quad, δ, mul_ite]

lemma quad_pair [DecidableEq J] (M : J → J → B) (a b : J) :
    quad M (δ a + δ b) = M a a + M b a + (M a b + M b b) := by
  simp [quad, δ, mul_add, mul_ite, Finset.sum_add_distrib]

def Norm [DecidableEq J] (M : J → J → B) (c : B) (t : J) :=
  (∀ j k, M j k = M k j) ∧ ∀ j, M j j = c * δ j t

theorem norm_of_eval [DecidableEq J] {M : J → J → B} {c : B} {t : J}
    (h : ∀ x, quad M x = c * x t) : Norm M c t := by
  have hd (a : J) : M a a = c * δ a t := by rw [← quad_basis M a, h]
  refine ⟨fun j k => ?_, hd⟩
  have hp := h (δ j + δ k)
  rw [quad_pair, hd, hd, Pi.add_apply, mul_add] at hp
  have e : M k j + M j k = 0 := by
    linear_combination hp
  exact (CharTwo.add_eq_zero.mp e).symm

theorem eval_of_norm [DecidableEq J] {M : J → J → B} {c : B} {t : J}
    (h : Norm M c t) (x : J → B) : quad M x = c * x t := by
  have part (S : Finset J) :
      (∑ j ∈ S, ∑ k ∈ S, M j k * x j * x k) = ∑ j ∈ S, M j j * x j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj, Finset.sum_add_distrib, ih]
      have hc : (∑ k ∈ S, M k j * x k * x j) = ∑ k ∈ S, M j k * x j * x k :=
        Finset.sum_congr rfl fun k _ => by rw [h.1 k j]; ring
      rw [hc, mul_assoc, bsq, ← add_assoc, bcancel']
  rw [quad, part]
  simp [h.2, δ, mul_ite, ite_mul]

/-- A local decoder is indexed by a requested row and coordinate. -/
structure Frame (I A J W : Type) where
  g : I → A → B
  p : I → W → J → B
  m : I → A → J → W → W → B

namespace Frame
variable (D : Frame I A J W)

def coeff (a s : A) (t j k : J) :=
  ∑ i, D.g i a * pull (D.p i) (D.m i s t) j k

def Valid [DecidableEq A] [DecidableEq J] :=
  ∀ a s t, Norm (D.coeff a s t) (δ a s) t

omit [Fintype A] in
theorem valid_of_local [DecidableEq A] [DecidableEq J]
    (h : ∀ a s t x, (∑ i, D.g i a * quad (D.m i s t) (mat (D.p i) x)) = δ a s * x t) :
    D.Valid := by
  intro a s t
  refine norm_of_eval fun x => ?_
  unfold coeff
  rw [quad_sum]
  simp_rw [quad_scale, quad_pull]
  exact h a s t x

theorem packing [DecidableEq A] [DecidableEq J] (h : D.Valid)
    (u : A → B) (x : J → B) (s : A) (t : J) :
    (∑ i, mat D.g u i * quad (D.m i s t) (mat (D.p i) x)) = u s * x t := by
  have hc (a : A) : (∑ i, D.g i a * quad (D.m i s t) (mat (D.p i) x)) = δ a s * x t := by
    have e := eval_of_norm (h a s t) x
    unfold coeff at e
    rw [quad_sum] at e
    simp_rw [quad_scale, quad_pull] at e
    exact e
  unfold mat
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, u a * (∑ i, D.g i a * quad (D.m i s t) (mat (D.p i) x)) := by
      refine Fintype.sum_congr _ _ fun _ => ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun _ => by unfold mat; ring
    _ = _ := by simp [hc, δ, ite_mul, mul_ite]

end Frame
end
end VariablePacking
end
end

/-! ## Base -/
section
/-! Direct quadratic construction. A cyclic triple of monomials has
    derivative equal to the indicator that all three indices occur.
    Subtracting all triple contributions isolates the pairs. -/
noncomputable section
namespace VariablePacking.Base
abbrev J (width : ℕ) := Fin (width + 1)
abbrev W (width : ℕ) := Fin width
variable {width : ℕ}
abbrev A (width : ℕ) := {s : Finset (J width) // s.card = 2 ∨ s.card = 3}
abbrev I (width : ℕ) := (J width) ⊕ (A width)
abbrev Triple (width : ℕ) := {s : Finset (J width) // s.card = 3}
abbrev Family (width : ℕ) := (J width) → (J width) → (J width) → B

def choices (w : ℕ) := Nat.choose (w+1) 2 + Nat.choose (w+1) 3

theorem cardA : Fintype.card (A width) = choices width := by
  let S := (Finset.univ : Finset (J width))
  have hd : Disjoint (S.powersetCard 2) (S.powersetCard 3) := by
    exact Finset.disjoint_left.mpr fun a ha hb => by
      simp [S] at ha hb
      omega
  unfold A
  rw [Fintype.card_of_subtype (S.powersetCard 2 ∪ S.powersetCard 3) (by simp [S]),
      Finset.card_union_of_disjoint hd, Finset.card_powersetCard, Finset.card_powersetCard]
  simp [S, J, choices]

theorem cardI : Fintype.card (I width) = (width + 1) + choices width := by simp [I, cardA, J]

def v (a : Finset (J width)) (j : J width) : B := if j ∈ a then 1 else 0

def Independent (M : Family width) :=
  ∀ j x, quad (M j) (x + δ j) = quad (M j) x

def deriv (M : Family width) (a : Finset (J width)) (x : J width → B) : B :=
  ∑ j, v a j * (quad (M j) (x + v a) + quad (M j) x)

lemma deriv_add (M N : Family width) (a : Finset (J width)) (x : J width → B) :
    deriv (M + N) a x = deriv M a x + deriv N a x := by
  unfold deriv
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun j => ?_
  change v a j * (quad (fun k l => M j k l + N j k l) _ +
    quad (fun k l => M j k l + N j k l) _) = _
  rw [quad_add,quad_add]
  ring

lemma family_sum {T : Type} [Fintype T] (M : T → (J width) → (J width) → B) (x : J width → B) :
    quad (∑ t, M t) x = ∑ t, quad (M t) x := by
  rw [← quad_sum]
  congr 1
  ext j k
  simp only [Finset.sum_apply]

lemma deriv_sum {T : Type} [Fintype T] (M : T → (Family width)) (a : Finset (J width)) (x : J width → B) :
    deriv (∑ t, M t) a x = ∑ t, deriv (M t) a x := by
  unfold deriv
  simp only [Finset.sum_apply]
  simp_rw [family_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

def edge (p q r : J width) : Family width := fun j k l => δ j p * (δ k q * δ l r)

lemma edge_eval (p q r j : J width) (x : J width → B) :
    quad (edge p q r j) x = δ j p * (x q * x r) := by
  unfold edge
  rw [quad_scale, quad_unit]

lemma edge_indep {p q r : J width} (hpq : p ≠ q) (hpr : p ≠ r) :
    Independent (edge p q r) := by
  intro j x
  rw [edge_eval,edge_eval]
  by_cases e : j = p
  · subst j; simp [δ,hpq,hpr]
  · simp [δ,e]

lemma indep_add {M N : Family width} (h : Independent M) (k : Independent N) :
    Independent (M + N) := by
  intro j x
  change quad (fun a b => M j a b + N j a b) _ = quad (fun a b => M j a b + N j a b) _
  rw [quad_add, quad_add, h, k]

lemma indep_sum {T : Type} [Fintype T] {M : T → (Family width)} (h : ∀ t, Independent (M t)) :
    Independent (∑ t, M t) := by
  intro j x
  simp only [Finset.sum_apply]
  rw [family_sum, family_sum]
  exact Fintype.sum_congr _ _ fun t => h t j x

lemma edge_deriv (p q r : J width) (a : Finset (J width)) (x : J width → B) :
    deriv (edge p q r) a x = v a p * ((x q + v a q) * (x r + v a r) + x q * x r) := by
  unfold deriv
  rw [Finset.sum_eq_single p]
  · simp [edge_eval,δ]
  · intro j _ hj; simp [edge_eval,δ,hj]
  · simp

lemma pair_deriv (p q : J width) (a : Finset (J width)) (x : J width → B) :
    deriv (edge p q q) a x = if ({p,q} : Finset (J width)) ⊆ a then 1 else 0 := by
  rw [edge_deriv, bsq, bsq, add_right_comm, badd, zero_add]
  simp only [v, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  split_ifs <;> simp_all

lemma cycle_cancel (a b c x y z : B) :
    a * ((y+b)*(z+c) + y*z) + b * ((z+c)*(x+a) + z*x) +
      c * ((x+a)*(y+b) + x*y) = a*b*c := by
  have h : (2:B) = 0 := by decide
  have hh : (3:B) = 1 := by decide
  ring_nf
  simp [h, hh]

lemma triple_exists (T : Triple width) : ∃ M : Family width, Independent M ∧
    ∀ (a : Finset (J width)) (x : J width → B), deriv M a x = if T.val ⊆ a then 1 else 0 := by
  obtain ⟨p,q,r,hpq,hpr,hqr,e⟩ := Finset.card_eq_three.mp T.property
  refine ⟨edge p q r + edge q r p + edge r p q,
    indep_add (indep_add (edge_indep hpq hpr) (edge_indep hqr hpq.symm))
      (edge_indep hpr.symm hqr.symm), fun a x => ?_⟩
  rw [deriv_add, deriv_add, edge_deriv, edge_deriv, edge_deriv, cycle_cancel,e]
  simp only [v, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  split_ifs <;> simp_all

lemma triple_support (a : A width) (T : Triple width) :
    T.val ⊆ a.val ↔ T.val = a.val := by
  refine ⟨fun h => Finset.eq_of_subset_of_card_le h ?_, fun e => e.le⟩
  have ha := a.property
  rw [T.property]
  omega

lemma isolate (s : A width) : ∃ M : Family width, Independent M ∧
    ∀ (a : A width) (x : J width → B), deriv M a.val x = δ a s := by
  choose U hu du using (triple_exists (width := width))
  rcases s.property with hs|hs
  · obtain ⟨p,q,hpq,e⟩ := Finset.card_eq_two.mp hs
    let f : Triple width → (Family width) := fun T => if s.val ⊆ T.val then U T else 0
    have hf : ∀ T, Independent (f T) := by
      intro T
      unfold f
      split
      · exact hu T
      · intro j x; simp [quad]
    refine ⟨edge p q q + ∑ T, f T, indep_add (edge_indep hpq hpq) (indep_sum hf), fun a x => ?_⟩
    have df (T : Triple width) : deriv (f T) a.val x =
        if T.val = a.val then (if s.val ⊆ T.val then 1 else 0) else 0 := by
      unfold f
      by_cases h : s.val ⊆ T.val
      · simp [h,du,triple_support]
      · simp [h,deriv,quad]
    rw [deriv_add, pair_deriv, ← e, deriv_sum]
    simp_rw [df]
    rcases a.property with ha|ha
    · have ht (T : Triple width) : T.val ≠ a.val := fun eq => by
        have h := T.property; rw [eq,ha] at h; contradiction
      have he : s.val ⊆ a.val ↔ a = s :=
        ⟨fun h => (Subtype.ext (Finset.eq_of_subset_of_card_le h (by omega))).symm,
          fun h => by rw [h]⟩
      simp [δ, he,ht]
    · let T₀ : Triple width := ⟨a.val,ha⟩
      have he (T : Triple width) : T.val = a.val ↔ T = T₀ := by change T.val = T₀.val ↔ T = T₀; exact Subtype.ext_iff.symm
      have ne : a ≠ s := fun e' => by rw [e',hs] at ha; contradiction
      simp_rw [he]
      rw [Fintype.sum_ite_eq']
      simp [T₀,badd,δ,ne]
  · let T : Triple width := ⟨s.val,hs⟩
    refine ⟨U T, hu T, fun a x => ?_⟩
    have he : T.val = a.val ↔ a = s := by simp [T,Subtype.ext_iff,eq_comm]
    simp only [du,triple_support,he,δ]

end VariablePacking.Base
end
end

/-! ## Slot -/
section
noncomputable section
namespace VariablePacking.Base
variable {width : ℕ}

/-- A slot's kernel vector. -/
def dir : I width → (J width) → B
  | .inl j => δ j
  | .inr a => v a.val

lemma active (i : I width) : ∃ j, dir i j = 1 := by
  cases i with
  | inl j => exact ⟨j,by simp [dir,δ]⟩
  | inr a =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < a.val.card from by
      have := a.property; omega)
    exact ⟨j, by simp [dir,v,hj]⟩

def pivot (i : I width) : J width := (active i).choose

def other (i : I width) : W width ≃ {j : J width // j ≠ pivot i} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {j : J width // ¬j = pivot i} = width from by
    rw [Fintype.card_subtype_compl]
    simp [J])).symm

def proj (i : I width) (w : W width) (j : J width) : B :=
  δ j (other i w).val + dir i (other i w).val * δ j (pivot i)

def embed (i : I width) (j : J width) (w : W width) : B :=
  if h : j ≠ pivot i then δ w ((other i).symm ⟨j,h⟩) else 0

lemma normalized (i : I width) (x : J width → B) (j : J width) :
    mat (embed i) (mat (proj i) x) j = x j + dir i j * x (pivot i) := by
  have hp : dir i (pivot i) = 1 := (active i).choose_spec
  have h (w : W width) : mat (proj i) x w =
      x (other i w).val + dir i (other i w).val * x (pivot i) := by
    simp [mat,proj,δ,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite]
  by_cases e : j = pivot i
  · subst j; simp [mat,embed,hp,badd]
  · change (∑ w, embed i j w * mat (proj i) x w) = _
    simp [embed,e,δ,ite_mul,h]

lemma unchanged (i : I width) (M : J width → (J width) → B)
    (hi : ∀ x, quad M (x + dir i) = quad M x) (x : J width → B) :
    quad (pull (embed i) M) (mat (proj i) x) = quad M x := by
  rw [quad_pull]
  rcases bcases (x (pivot i)) with e|e
  · have h : mat (embed i) (mat (proj i) x) = x := by funext j; simp [normalized,e]
    rw [h]
  · have h : mat (embed i) (mat (proj i) x) = x + dir i := by funext j; simp [normalized,e]
    rw [h,hi]

def weight : I width → (A width) → B
  | .inl j, a => v a.val j
  | .inr b, a => δ b a

def corr (M : Family width) (a : A width) (j k : J width) := ∑ l, v a.val l * M l j k

lemma corr_eval (M : Family width) (a : A width) (x : J width → B) :
    quad (corr M a) x = ∑ l, v a.val l * quad (M l) x := by
  unfold corr
  rw [quad_sum]
  simp_rw [quad_scale]

/-- A linear term is represented by a square in the bilinear lift. -/
def localMat (s : A width) (t : J width) : I width → (J width) → (J width) → B
  | .inl l, j, k => v s.val t * (isolate s).choose l j k
  | .inr a, j, k =>
    δ a s * (δ j t * δ k t) + v s.val t * corr (isolate s).choose a j k

lemma local_eval (s a : A width) (t : J width) (x : J width → B) :
    quad (localMat s t (.inr a)) x =
    δ a s * x t + v s.val t * (∑ l, v a.val l * quad ((isolate s).choose l) x) := by
  change quad (fun j k => δ a s * (δ j t * δ k t) +
    v s.val t * corr (isolate s).choose a j k) x = _
  rw [quad_add,quad_scale,quad_scale,quad_unit,bsq,corr_eval]

lemma local_invariance (s : A width) (t : J width) (i : I width) (x : J width → B) :
    quad (localMat s t i) (x + dir i) = quad (localMat s t i) x := by
  cases i with
  | inl j =>
    change quad (fun k l => v s.val t * (isolate s).choose j k l) (x + δ j) =
      quad (fun k l => v s.val t * (isolate s).choose j k l) x
    rw [quad_scale,quad_scale,(isolate s).choose_spec.1]
  | inr a =>
    have h := (isolate s).choose_spec.2 a x
    simp only [deriv,mul_add,Finset.sum_add_distrib] at h
    rw [local_eval,local_eval,← CharTwo.add_eq_zero,add_add_add_comm,
      ← mul_add,← mul_add]
    simp only [dir]
    rw [Pi.add_apply,add_right_comm,badd,zero_add]
    refine (congrArg (fun b => δ a s * v a.val t + v s.val t * b) h).trans ?_
    change δ a s * v a.val t + v s.val t * δ a s = 0
    by_cases e : a = s
    · subst a; simp [δ,badd]
    · simp [δ,e]

def gadget : Frame (I width) (A width) (J width) (W width) where
  g := weight
  p := proj
  m i s t := pull (embed i) (localMat s t i)

theorem gadget_valid : (gadget (width := width)).Valid := by
  refine Frame.valid_of_local _ fun a s t x => ?_
  change (∑ i, weight i a * quad (pull (embed i) (localMat s t i)) (mat (proj i) x)) = _
  simp_rw [fun i => unchanged i (localMat s t i) (local_invariance s t i) x]
  rw [Fintype.sum_sum_type]
  have h (l : J width) : quad (localMat s t (.inl l)) x =
      v s.val t * quad ((isolate s).choose l) x :=
    quad_scale _ _ _
  simp only [weight,h]
  have e : (∑ b : A width, δ b a * quad (localMat s t (.inr b)) x) =
      quad (localMat s t (.inr a)) x := by simp [δ,ite_mul]
  rw [e,local_eval,add_comm (δ a s * _),← add_assoc,Finset.mul_sum]
  simp_rw [mul_left_comm (v a.val _) (v s.val t)]
  rw [badd,zero_add]

end VariablePacking.Base
end
end

/-! ## Tensor -/
section
noncomputable section
namespace VariablePacking
namespace Frame
variable {I A J W T : Type} [Fintype T] [DecidableEq T] (D : Frame I A J W)

def power (T : Type) [Fintype T] : Frame (T → I) (T → A) (T → J) (T → W) where
  g i a := ∏ t, D.g (i t) (a t)
  p i w j := ∏ t, D.p (i t) (w t) (j t)
  m i s j l r := ∏ t, D.m (i t) (s t) (j t) (l t) (r t)

variable [Fintype W]

lemma power_pull (i : T → I) (s : T → A) (a j k : T → J) :
    pull ((D.power T).p i) ((D.power T).m i s a) j k =
    ∏ t, pull (D.p (i t)) (D.m (i t) (s t) (a t)) (j t) (k t) := by
  simp only [pull, power, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun l => ?_
  rw [Fintype.prod_sum]

variable [Fintype I]

theorem power_coeff (a s : T → A) (b j k : T → J) :
    (D.power T).coeff a s b j k =
    ∏ t, D.coeff (a t) (s t) (b t) (j t) (k t) := by
  unfold coeff
  simp_rw [power_pull]
  rw [Fintype.prod_sum]
  simp only [power, Finset.prod_mul_distrib]

omit [DecidableEq T] in
lemma prod_delta {Y : Type} [DecidableEq Y] (a b : T → Y) :
    (∏ t, δ (a t) (b t)) = δ a b := by
  simp only [δ,Fintype.prod_boole,funext_iff]

theorem power_valid [DecidableEq A] [DecidableEq J] (h : D.Valid) :
    (D.power T).Valid := by
  intro a s b
  constructor
  · intro j k
    rw [power_coeff,power_coeff]
    exact Finset.prod_congr rfl fun t _ => (h _ _ _).1 _ _
  · intro j
    rw [power_coeff]
    simp_rw [fun t => (h (a t) (s t) (b t)).2 (j t)]
    rw [Finset.prod_mul_distrib,prod_delta,prod_delta]

end Frame

namespace Base
def tensor (w t : ℕ) := (gadget (width := w)).power (Fin t)

theorem dimensions (w t : ℕ) :
    Fintype.card (Fin t → I w) = (w + 1 + choices w) ^ t ∧
    Fintype.card (Fin t → A w) = (choices w) ^ t ∧
    Fintype.card (Fin t → J w) = (w + 1) ^ t ∧
    Fintype.card (Fin t → W w) = w ^ t := by
  simp [cardA,J,W]

theorem tensor_valid (w t : ℕ) : (tensor w t).Valid := Frame.power_valid _ gadget_valid

theorem tensor_packing (w t : ℕ) (u : (Fin t → A w) → B) (x : (Fin t → J w) → B)
    (s : Fin t → A w) (j : Fin t → J w) :
    (∑ i, mat (tensor w t).g u i *
       quad ((tensor w t).m i s j) (mat ((tensor w t).p i) x)) = u s * x j :=
  Frame.packing _ (tensor_valid w t) _ _ _ _
end Base

/- How a single parity packet is used with all but one of the streams. -/
section Stream
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def complete (a : Y → B) (y : Y) (c : B) (z : Y) :=
  if z = y then c + ∑ t ∈ Finset.univ.erase y, a t else a z

lemma complete_parity (a : Y → B) (y : Y) (u : B) (z : Y) :
    complete a y ((∑ t, a t) + u) z = a z + δ z y * u := by
  by_cases e : z = y
  · subst z
    simp only [complete, δ, ite_true, one_mul]
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ y),add_right_comm, bcancel']
  · simp [complete,δ,e]
end Stream

namespace Frame
variable {I A J W : Type} [Fintype I] [Fintype A] [Fintype J] [Fintype W]
  [DecidableEq W] [DecidableEq A] [DecidableEq J] (D : Frame I A J W)

def table (bits : I → (W → B) → B) (s : A) (j : J) :=
  ∑ i, ∑ y, bits i y * quad (D.m i s j) y

def packet (u : A → B) (bits : I → (W → B) → B) (i : I) :=
  (∑ y, bits i y) + mat D.g u i

def fill (u : A → B) (x : J → B) (bits : I → (W → B) → B) (i : I) :=
  complete (bits i) (mat (D.p i) x) (D.packet u bits i)

theorem correlation (h : D.Valid) (u : A → B) (x : J → B) (bits : I → (W → B) → B)
    (s : A) (j : J) :
    D.table (D.fill u x bits) s j = D.table bits s j + u s * x j := by
  simp only [table,fill,packet,complete_parity,add_mul,Finset.sum_add_distrib]
  rw [← D.packing h u x s j]
  congr 1
  refine Fintype.sum_congr _ _ fun i => ?_
  simp [δ,ite_mul]

end Frame
end VariablePacking
end
end


namespace VariablePacking

theorem response (a b h₀ h₁ : B) :
    ((if a = 0 then h₀ else h₁) + a * (b + h₀ + h₁)) + h₀ = a * b := by
  rcases bcases a with h|h
  · simp [h, badd]
  · simp [h]
    calc
      _ = b + (h₁ + h₁) + (h₀ + h₀) := by ring
      _ = _ := by simp [badd]

theorem unique_offset {J : Type} (v x y : J → B) (h : v + x = v + y) : x = y :=
  add_left_cancel h

/-- The hash at the selected address agrees with the receiver's hash.
    The two product shares therefore reconstruct for any choice of hash. -/
theorem shared_product (w t : ℕ) (u : (Fin t → Base.A w) → B)
    (x : (Fin t → Base.J w) → B)
    (stream : (Fin t → Base.I w) → ((Fin t → Base.W w) → B) → B)
    (s : Fin t → Base.A w) (b : B) (H : B → ((Fin t → Base.J w) → B) → B) :
    let D := Base.tensor w t
    let v := D.table stream s
    let z := D.table (D.fill u x stream) s
    let h₀ := H 0 z
    let h₁ := H 1 (z + x)
    (H (u s) v + u s * (b + h₀ + h₁)) + h₀ = u s * b := by
  intro D v z h₀ h₁
  have eq : ∀ j, z j = v j + u s * x j :=
    D.correlation (Base.tensor_valid w t) u x stream s
  have hash : H (u s) v = if u s = 0 then h₀ else h₁ := by
    rcases bcases (u s) with e|e
    · have hz : z = v := by funext j; rw [eq,e,zero_mul,add_zero]
      unfold h₀
      simp [e,hz]
    · have hz : z + x = v := by funext j; rw [Pi.add_apply,eq,e,one_mul,bcancel']
      unfold h₁
      simp [e,hz]
  rw [hash]
  exact response _ _ _ _

end VariablePacking

#print axioms VariablePacking.Base.dimensions
#print axioms VariablePacking.Base.tensor_packing
#print axioms VariablePacking.Frame.correlation
#print axioms VariablePacking.response
#print axioms VariablePacking.unique_offset

#print axioms VariablePacking.shared_product

namespace VariablePacking.Frame

variable {I A J W : Type} [Fintype I] [Fintype A] [Fintype J] [Fintype W]
    [DecidableEq W] [DecidableEq A] [DecidableEq J] (D : Frame I A J W)

/-- Every row value is attained, by taking the choice vector to be the corresponding unit vector. -/
theorem table_row_surjective (h : D.Valid) (s : A) :
    Function.Surjective (fun bits => D.table bits s) := by
  intro x
  refine ⟨D.fill (δ s) x 0, ?_⟩
  funext j
  change D.table (D.fill (δ s) x 0) s j = x j
  rw [correlation D h]
  simp [table,δ]

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
/-- The parity completion is an involution when repeated at the same choice and offset. -/
theorem fill_involutive (u : A → B) (x : J → B) : Function.Involutive (D.fill u x) := by
  intro bits
  funext i y
  have hf (a : I → (W → B) → B) :
      D.fill u x a i y = a i y + δ y (mat (D.p i) x) * mat D.g u i :=
    complete_parity (a i) (mat (D.p i) x) (mat D.g u i) y
  rw [hf, hf, bcancel']

/-- Uniform leaf bits give every fixed row of the table a uniform value.
    This statement compares fiber sizes without any independence claim between rows. -/
theorem table_row_equipotent (h : D.Valid) (s : A) (x y : J → B) :
    Nat.card {bits // D.table bits s = x} = Nat.card {bits // D.table bits s = y} := by
  let f := D.fill (δ s) (x + y)
  have translate (bits : I → (W → B) → B) :
      D.table (f bits) s = D.table bits s + (x + y) := by
    funext j
    simp only [f,correlation D h, Pi.add_apply]
    simp [δ]
  refine Nat.card_congr {
    toFun := fun b => ⟨f b.val, by
      rw [translate, b.property]
      funext j
      simp only [Pi.add_apply,bcancel]⟩
    invFun := fun b => ⟨f b.val, by
      rw [translate, b.property, add_comm x y]
      funext j
      simp only [Pi.add_apply,bcancel]⟩
    left_inv := fun b => Subtype.ext (D.fill_involutive _ _ b.val)
    right_inv := fun b => Subtype.ext (D.fill_involutive _ _ b.val) }

end VariablePacking.Frame

#print axioms VariablePacking.Frame.table_row_surjective
#print axioms VariablePacking.Frame.fill_involutive
#print axioms VariablePacking.Frame.table_row_equipotent

/-! A finite query argument for an adaptive simulation.
The hypotheses describe changes of random tape in a comparison experiment.
The proof requires only preservation of the chosen guess, translation
of the corresponding true suffix, and reversibility of each change. -/

namespace VariablePacking.Charge

open Finset
variable {Ω J : Type} [Fintype Ω] [Fintype J]
local notation "K" => J → B

/-- A reversible change of tape at each hit reduces its probability
    by the full cardinality of the suffix space. -/
theorem per_query (eligible : Ω → Prop) (guess address : Ω → K)
    (edit : Ω → K → Ω)
    (fix_guess : ∀ ω, eligible ω → guess ω = address ω →
      ∀ d, guess (edit ω d) = guess ω)
    (translate : ∀ ω, eligible ω → guess ω = address ω →
      ∀ d, address (edit ω d) = address ω + d)
    (reversible : ∀ ω, eligible ω → guess ω = address ω →
      ∀ d, edit (edit ω d) d = ω) :
    Nat.card {ω // eligible ω ∧ guess ω = address ω} * 2 ^ Fintype.card J ≤ Fintype.card Ω := by
  classical
  let Hit := {ω // eligible ω ∧ guess ω = address ω}
  let encode : Hit × K → Ω := fun p => edit p.1.val p.2
  have decode (a : Hit × K) : guess (encode a) + address (encode a) = a.2 := by
    obtain ⟨⟨ω,ok,h⟩,d⟩ := a
    change guess (edit ω d) + address (edit ω d) = d
    rw [fix_guess ω ok h d,translate ω ok h d,h]
    funext j
    simp only [Pi.add_apply,bcancel]
  have hinj : Function.Injective encode := by
    rintro ⟨⟨ω,ok,h⟩,d⟩ ⟨⟨ω',ok',h'⟩,d'⟩ he
    have dd : d = d' := (decode (⟨ω,ok,h⟩,d)).symm.trans (by
      rw [he,decode])
    subst d'
    change edit ω d = edit ω' d at he
    have ee := congrArg (fun a => edit a d) he
    change edit (edit ω d) d = edit (edit ω' d) d at ee
    rw [reversible ω ok h d, reversible ω' ok' h' d] at ee
    subst ω'
    rfl
  have e := Fintype.card_le_of_injective encode hinj
  simpa [Hit, Fintype.card_prod, Fintype.card_fun, B, ZMod.card, Nat.card_eq_fintype_card] using e

/-- The comparison run may choose its query and its corruption order from
    the current history. The tape transformations need only describe the
    query actually made. No conditional uniformity given earlier misses
    is assumed. -/
theorem all_queries {Q : ℕ}
    (eligible : Fin Q → Ω → Prop) (guess address : Fin Q → Ω → K)
    (edit : Fin Q → Ω → K → Ω)
    (fix_guess : ∀ i ω, eligible i ω → guess i ω = address i ω →
      ∀ d, guess i (edit i ω d) = guess i ω)
    (translate : ∀ i ω, eligible i ω → guess i ω = address i ω →
      ∀ d, address i (edit i ω d) = address i ω + d)
    (reversible : ∀ i ω, eligible i ω → guess i ω = address i ω →
      ∀ d, edit i (edit i ω d) d = ω)
    (real comparison : Ω → Bool)
    (coupling : ∀ ω, real ω ≠ comparison ω →
      ∃ i, eligible i ω ∧ guess i ω = address i ω) :
    Nat.card {ω // real ω ≠ comparison ω} * 2 ^ Fintype.card J ≤ Q * Fintype.card Ω := by
  classical
  let E (i : Fin Q) : Finset Ω := univ.filter fun ω => eligible i ω ∧ guess i ω = address i ω
  have e (i : Fin Q) : (E i).card * 2 ^ Fintype.card J ≤ Fintype.card Ω := by
    simpa [E, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      per_query (eligible i) (guess i) (address i) (edit i)
        (fix_guess i) (translate i) (reversible i)
  have sub : univ.filter (fun ω => real ω ≠ comparison ω) ⊆ univ.biUnion E := by
    intro ω hω
    obtain ⟨i,hi⟩ := coupling ω (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ ≤ (∑ i : Fin Q, (E i).card) * 2 ^ Fintype.card J :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i : Fin Q, (E i).card * 2 ^ Fintype.card J := Finset.sum_mul _ _ _
    _ ≤ ∑ _ : Fin Q, Fintype.card Ω := sum_le_sum (fun i _ => e i)
    _ = _ := by simp

end VariablePacking.Charge

#print axioms VariablePacking.Charge.per_query
#print axioms VariablePacking.Charge.all_queries
