import Mathlib

/-! ## Forms -/
section
/-! Binary quadratic forms. We normalize off-diagonal coefficients only after
    summing the local terms. This distinction is needed for taking powers. -/
noncomputable section
namespace RandomOT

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
end RandomOT
end
end

/-! ## Base -/
section
/-! Direct quadratic construction. A cyclic triple of monomials has
    derivative equal to the indicator that all three indices occur.
    Subtracting all triple contributions isolates the pairs. -/
noncomputable section
namespace RandomOT.Base
abbrev J := Fin 8
abbrev W := Fin 7
abbrev A := {s : Finset J // s.card = 2 ∨ s.card = 3}
abbrev I := J ⊕ A
abbrev Triple := {s : Finset J // s.card = 3}
abbrev Family := J → J → J → B

theorem cardA : Fintype.card A = 84 := by
  let S := (Finset.univ : Finset J)
  have hd : Disjoint (S.powersetCard 2) (S.powersetCard 3) := by
    exact Finset.disjoint_left.mpr fun a ha hb => by
      simp [S] at ha hb
      omega
  unfold A
  rw [Fintype.card_of_subtype (S.powersetCard 2 ∪ S.powersetCard 3) (by simp [S]),
      Finset.card_union_of_disjoint hd, Finset.card_powersetCard, Finset.card_powersetCard]
  simp [S, J]
  decide

theorem cardI : Fintype.card I = 92 := by simp [I, cardA, J]

def v (a : Finset J) (j : J) : B := if j ∈ a then 1 else 0

def Independent (M : Family) :=
  ∀ j x, quad (M j) (x + δ j) = quad (M j) x

def deriv (M : Family) (a : Finset J) (x : J → B) : B :=
  ∑ j, v a j * (quad (M j) (x + v a) + quad (M j) x)

lemma deriv_add (M N : Family) (a : Finset J) (x : J → B) :
    deriv (M + N) a x = deriv M a x + deriv N a x := by
  unfold deriv
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun j => ?_
  change v a j * (quad (fun k l => M j k l + N j k l) _ +
    quad (fun k l => M j k l + N j k l) _) = _
  rw [quad_add,quad_add]
  ring

lemma family_sum {T : Type} [Fintype T] (M : T → J → J → B) (x : J → B) :
    quad (∑ t, M t) x = ∑ t, quad (M t) x := by
  rw [← quad_sum]
  congr 1
  ext j k
  simp only [Finset.sum_apply]

lemma deriv_sum {T : Type} [Fintype T] (M : T → Family) (a : Finset J) (x : J → B) :
    deriv (∑ t, M t) a x = ∑ t, deriv (M t) a x := by
  unfold deriv
  simp only [Finset.sum_apply]
  simp_rw [family_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

def edge (p q r : J) : Family := fun j k l => δ j p * (δ k q * δ l r)

lemma edge_eval (p q r j : J) (x : J → B) :
    quad (edge p q r j) x = δ j p * (x q * x r) := by
  unfold edge
  rw [quad_scale, quad_unit]

lemma edge_indep {p q r : J} (hpq : p ≠ q) (hpr : p ≠ r) :
    Independent (edge p q r) := by
  intro j x
  rw [edge_eval,edge_eval]
  by_cases e : j = p
  · subst j; simp [δ,hpq,hpr]
  · simp [δ,e]

lemma indep_add {M N : Family} (h : Independent M) (k : Independent N) :
    Independent (M + N) := by
  intro j x
  change quad (fun a b => M j a b + N j a b) _ = quad (fun a b => M j a b + N j a b) _
  rw [quad_add, quad_add, h, k]

lemma indep_sum {T : Type} [Fintype T] {M : T → Family} (h : ∀ t, Independent (M t)) :
    Independent (∑ t, M t) := by
  intro j x
  simp only [Finset.sum_apply]
  rw [family_sum, family_sum]
  exact Fintype.sum_congr _ _ fun t => h t j x

lemma edge_deriv (p q r : J) (a : Finset J) (x : J → B) :
    deriv (edge p q r) a x = v a p * ((x q + v a q) * (x r + v a r) + x q * x r) := by
  unfold deriv
  rw [Finset.sum_eq_single p]
  · simp [edge_eval,δ]
  · intro j _ hj; simp [edge_eval,δ,hj]
  · simp

lemma pair_deriv (p q : J) (a : Finset J) (x : J → B) :
    deriv (edge p q q) a x = if ({p,q} : Finset J) ⊆ a then 1 else 0 := by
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

lemma triple_exists (T : Triple) : ∃ M : Family, Independent M ∧
    ∀ (a : Finset J) (x : J → B), deriv M a x = if T.val ⊆ a then 1 else 0 := by
  obtain ⟨p,q,r,hpq,hpr,hqr,e⟩ := Finset.card_eq_three.mp T.property
  refine ⟨edge p q r + edge q r p + edge r p q,
    indep_add (indep_add (edge_indep hpq hpr) (edge_indep hqr hpq.symm))
      (edge_indep hpr.symm hqr.symm), fun a x => ?_⟩
  rw [deriv_add, deriv_add, edge_deriv, edge_deriv, edge_deriv, cycle_cancel,e]
  simp only [v, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  split_ifs <;> simp_all

lemma triple_support (a : A) (T : Triple) :
    T.val ⊆ a.val ↔ T.val = a.val := by
  refine ⟨fun h => Finset.eq_of_subset_of_card_le h ?_, fun e => e.le⟩
  have ha := a.property
  rw [T.property]
  omega

lemma isolate (s : A) : ∃ M : Family, Independent M ∧
    ∀ (a : A) (x : J → B), deriv M a.val x = δ a s := by
  choose U hu du using triple_exists
  rcases s.property with hs|hs
  · obtain ⟨p,q,hpq,e⟩ := Finset.card_eq_two.mp hs
    let f : Triple → Family := fun T => if s.val ⊆ T.val then U T else 0
    have hf : ∀ T, Independent (f T) := by
      intro T
      unfold f
      split
      · exact hu T
      · intro j x; simp [quad]
    refine ⟨edge p q q + ∑ T, f T, indep_add (edge_indep hpq hpq) (indep_sum hf), fun a x => ?_⟩
    have df (T : Triple) : deriv (f T) a.val x =
        if T.val = a.val then (if s.val ⊆ T.val then 1 else 0) else 0 := by
      unfold f
      by_cases h : s.val ⊆ T.val
      · simp [h,du,triple_support]
      · simp [h,deriv,quad]
    rw [deriv_add, pair_deriv, ← e, deriv_sum]
    simp_rw [df]
    rcases a.property with ha|ha
    · have ht (T : Triple) : T.val ≠ a.val := fun eq => by
        have h := T.property; rw [eq,ha] at h; contradiction
      have he : s.val ⊆ a.val ↔ a = s :=
        ⟨fun h => (Subtype.ext (Finset.eq_of_subset_of_card_le h (by omega))).symm,
          fun h => by rw [h]⟩
      simp [δ, he,ht]
    · let T₀ : Triple := ⟨a.val,ha⟩
      have he (T : Triple) : T.val = a.val ↔ T = T₀ := by change T.val = T₀.val ↔ T = T₀; exact Subtype.ext_iff.symm
      have ne : a ≠ s := fun e' => by rw [e',hs] at ha; contradiction
      simp_rw [he]
      rw [Fintype.sum_ite_eq']
      simp [T₀,badd,δ,ne]
  · let T : Triple := ⟨s.val,hs⟩
    refine ⟨U T, hu T, fun a x => ?_⟩
    have he : T.val = a.val ↔ a = s := by simp [T,Subtype.ext_iff,eq_comm]
    simp only [du,triple_support,he,δ]

end RandomOT.Base
end
end

/-! ## Slot -/
section
noncomputable section
namespace RandomOT.Base

/-- A slot's kernel vector. -/
def dir : I → J → B
  | .inl j => δ j
  | .inr a => v a.val

lemma active (i : I) : ∃ j, dir i j = 1 := by
  cases i with
  | inl j => exact ⟨j,by simp [dir,δ]⟩
  | inr a =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < a.val.card from by
      have := a.property; omega)
    exact ⟨j, by simp [dir,v,hj]⟩

def pivot (i : I) : J := (active i).choose

def other (i : I) : W ≃ {j : J // j ≠ pivot i} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {j : J // ¬j = pivot i} = 7 from by
    rw [Fintype.card_subtype_compl]
    simp [J])).symm

def proj (i : I) (w : W) (j : J) : B :=
  δ j (other i w).val + dir i (other i w).val * δ j (pivot i)

def embed (i : I) (j : J) (w : W) : B :=
  if h : j ≠ pivot i then δ w ((other i).symm ⟨j,h⟩) else 0

lemma normalized (i : I) (x : J → B) (j : J) :
    mat (embed i) (mat (proj i) x) j = x j + dir i j * x (pivot i) := by
  have hp : dir i (pivot i) = 1 := (active i).choose_spec
  have h (w : W) : mat (proj i) x w =
      x (other i w).val + dir i (other i w).val * x (pivot i) := by
    simp [mat,proj,δ,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite]
  by_cases e : j = pivot i
  · subst j; simp [mat,embed,hp,badd]
  · change (∑ w, embed i j w * mat (proj i) x w) = _
    simp [embed,e,δ,ite_mul,h]

lemma unchanged (i : I) (M : J → J → B)
    (hi : ∀ x, quad M (x + dir i) = quad M x) (x : J → B) :
    quad (pull (embed i) M) (mat (proj i) x) = quad M x := by
  rw [quad_pull]
  rcases bcases (x (pivot i)) with e|e
  · have h : mat (embed i) (mat (proj i) x) = x := by funext j; simp [normalized,e]
    rw [h]
  · have h : mat (embed i) (mat (proj i) x) = x + dir i := by funext j; simp [normalized,e]
    rw [h,hi]

def weight : I → A → B
  | .inl j, a => v a.val j
  | .inr b, a => δ b a

def corr (M : Family) (a : A) (j k : J) := ∑ l, v a.val l * M l j k

lemma corr_eval (M : Family) (a : A) (x : J → B) :
    quad (corr M a) x = ∑ l, v a.val l * quad (M l) x := by
  unfold corr
  rw [quad_sum]
  simp_rw [quad_scale]

/-- A linear term is represented by a square in the bilinear lift. -/
def localMat (s : A) (t : J) : I → J → J → B
  | .inl l, j, k => v s.val t * (isolate s).choose l j k
  | .inr a, j, k =>
    δ a s * (δ j t * δ k t) + v s.val t * corr (isolate s).choose a j k

lemma local_eval (s a : A) (t : J) (x : J → B) :
    quad (localMat s t (.inr a)) x =
    δ a s * x t + v s.val t * (∑ l, v a.val l * quad ((isolate s).choose l) x) := by
  change quad (fun j k => δ a s * (δ j t * δ k t) +
    v s.val t * corr (isolate s).choose a j k) x = _
  rw [quad_add,quad_scale,quad_scale,quad_unit,bsq,corr_eval]

lemma local_invariance (s : A) (t : J) (i : I) (x : J → B) :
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

def gadget : Frame I A J W where
  g := weight
  p := proj
  m i s t := pull (embed i) (localMat s t i)

theorem gadget_valid : gadget.Valid := by
  refine Frame.valid_of_local _ fun a s t x => ?_
  change (∑ i, weight i a * quad (pull (embed i) (localMat s t i)) (mat (proj i) x)) = _
  simp_rw [fun i => unchanged i (localMat s t i) (local_invariance s t i) x]
  rw [Fintype.sum_sum_type]
  have h (l : J) : quad (localMat s t (.inl l)) x =
      v s.val t * quad ((isolate s).choose l) x :=
    quad_scale _ _ _
  simp only [weight,h]
  have e : (∑ b : A, δ b a * quad (localMat s t (.inr b)) x) =
      quad (localMat s t (.inr a)) x := by simp [δ,ite_mul]
  rw [e,local_eval,add_comm (δ a s * _),← add_assoc,Finset.mul_sum]
  simp_rw [mul_left_comm (v a.val _) (v s.val t)]
  rw [badd,zero_add]

end RandomOT.Base
end
end

/-! ## Tensor -/
section
noncomputable section
namespace RandomOT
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
def tensor (t : ℕ) := gadget.power (Fin t)

theorem dimensions (t : ℕ) :
    Fintype.card (Fin t → I) = 92 ^ t ∧ Fintype.card (Fin t → A) = 84 ^ t ∧
    Fintype.card (Fin t → J) = 8 ^ t ∧ Fintype.card (Fin t → W) = 7 ^ t := by
  simp [cardA,J,W]

theorem tensor_valid (t : ℕ) : (tensor t).Valid := Frame.power_valid gadget gadget_valid

theorem tensor_packing (t : ℕ) (u : (Fin t → A) → B) (x : (Fin t → J) → B)
    (s : Fin t → A) (j : Fin t → J) :
    (∑ i, mat (tensor t).g u i *
       quad ((tensor t).m i s j) (mat ((tensor t).p i) x)) = u s * x j :=
  Frame.packing _ (tensor_valid t) _ _ _ _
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
end RandomOT
end
end

/-! ## Finite -/
section
/-! Exact probabilities of finite experiments. Statistical distance is
    bounded against every event in the output space, including abort. -/
noncomputable section
open scoped Classical
namespace RandomOT

def win (p : Prop) : ℝ := if p then 1 else 0

def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) :=
  (∑ a, f a) / Fintype.card Ω

def prob {Ω : Type} [Fintype Ω] (p : Ω → Prop) := avg fun x => win (p x)

lemma win_nonneg (p : Prop) : 0 ≤ win p := by unfold win; split <;> simp
lemma win_le (p : Prop) : win p ≤ 1 := by unfold win; split <;> simp
lemma win_mono {p q : Prop} (h : p → q) : win p ≤ win q := by
  by_cases hp : p
  · simp [win,hp,h hp]
  · simpa [win,hp] using win_nonneg q

variable {Ω Y I : Type} [Fintype Ω] [Fintype Y] [Fintype I]
lemma avg_congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

@[simp] lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,nsmul_eq_mul,mul_comm _ c,hn]

lemma avg_add (f g : Ω → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

lemma avg_sub (f g : Ω → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

lemma avg_sum (f : Ω → I → ℝ) : avg (fun x => ∑ i, f x i) =
    ∑ i, avg (fun x => f x i) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_comm (f : Ω → Y → ℝ) : avg (fun x => avg (f x)) =
    avg fun y => avg fun x => f x y := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

lemma avg_prod (f : Ω × Y → ℝ) :
    avg f = avg fun x => avg fun y => f (x,y) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

lemma avg_equiv (e : Ω ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg,Equiv.sum_comp e,Fintype.card_congr e,avg]

lemma avg_perm (e : Equiv.Perm Ω) (f : Ω → ℝ) :
    avg (fun x => f (e x)) = avg f := avg_equiv e f

lemma avg_shift [AddGroup Ω] (a : Ω) (f : Ω → ℝ) :
    avg (fun x => f (x+a)) = avg f := avg_perm (Equiv.addRight a) f

lemma avg_le [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

lemma prob_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) : prob p ≤ prob q :=
  avg_mono fun x => win_mono (h x)

lemma prob_nonneg (p : Ω → Prop) : 0 ≤ prob p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => win_nonneg _) (by positivity)

lemma prob_add {p q u : Ω → Prop} (h : ∀ x, u x → p x ∨ q x) :
    prob u ≤ prob p + prob q := by
  unfold prob
  rw [← avg_add]
  exact avg_mono fun x => by
    by_cases hu : u x
    · rcases h x hu with hp|hq
      · exact (win_mono (fun _ => hp)).trans (le_add_of_nonneg_right (win_nonneg _))
      · exact (win_mono (fun _ => hq)).trans (le_add_of_nonneg_left (win_nonneg _))
    · simpa [hu,win] using add_nonneg (win_nonneg (p x)) (win_nonneg (q x))

lemma prob_union {p : I → Ω → Prop} {u : Ω → Prop} {b : ℝ}
    (h : ∀ x, u x → ∃ i, p i x) (hb : ∀ i, prob (p i) ≤ b) :
    prob u ≤ Fintype.card I * b := by
  calc
    _ ≤ avg (fun x => ∑ i, win (p i x)) := by
      refine avg_mono fun x => ?_
      by_cases hu : u x
      · obtain ⟨i,hi⟩ := h x hu
        exact (win_mono (fun _ => hi)).trans
          (Finset.single_le_sum (f := fun j => win (p j x)) (fun _ _ => win_nonneg _) (Finset.mem_univ i))
      · simpa only [win, ite_eq_right hu] using
          (Finset.sum_nonneg (s := Finset.univ) (f := fun j => win (p j x)) fun _ _ => win_nonneg _)
    _ = ∑ i, prob (p i) := avg_sum _
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp [nsmul_eq_mul]

lemma prob_unique {p : Ω → Prop} (h : ∀ a b, p a → p b → a = b) :
    prob p ≤ 1 / Fintype.card Ω := by
  unfold prob avg
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hp : ∃ x, p x
  · obtain ⟨x,hx⟩ := hp
    rw [Finset.sum_eq_single x]
    · exact win_le _
    · exact fun y _ hy => ite_eq_right fun h' => hy (h y x h' hx)
    · simp
  · simp [win,not_exists.mp hp]

/-- Count an event by translating a uniformly random table. -/
lemma prob_translate [AddGroup Ω] [Nonempty Y] (p : Ω → Prop) (f : Y → Ω)
    (h : ∀ x a b, p (x + f a) → p (x + f b) → a = b) :
    prob p ≤ 1 / Fintype.card Y := by
  calc
    _ = avg (fun y => avg fun x => win (p (x + f y))) := by
      simp_rw [avg_shift (f _) (fun x => win (p x))]
      rw [avg_const]
      rfl
    _ ≤ _ := by
      rw [avg_comm]
      exact avg_le fun x => prob_unique (p := fun y => p (x + f y)) (h x)

lemma abs_avg_sub {f g h : Ω → ℝ} (e : ∀ x, |f x - g x| ≤ h x) :
    |avg f - avg g| ≤ avg h := by
  rw [← avg_sub,abs_le]
  constructor
  · have h' : avg (fun x => -h x) = -avg h := by simp [avg,Finset.sum_neg_distrib,neg_div]
    rw [← h']
    exact avg_mono fun x => (abs_le.mp (e x)).1
  · exact avg_mono fun x => (abs_le.mp (e x)).2

lemma win_coupling {α : Type} {f g : Ω → α} {bad : Ω → Prop}
    (he : ∀ x, ¬bad x → f x = g x) (test : α → Prop) :
    |prob (fun x => test (f x)) - prob (fun x => test (g x))| ≤ prob bad := by
  refine abs_avg_sub fun x => ?_
  by_cases hb : bad x
  · unfold win
    rw [ite_eq_left hb]
    split_ifs <;> norm_num
  · simp [he x hb,win_nonneg]

end RandomOT
end
end

/-! ## Programming -/
section
/-! Reprogramming an injectively indexed set of oracle points is a
    permutation after adjoining a tape for the displaced values. -/
noncomputable section
open scoped Classical
namespace RandomOT
namespace Oracle
variable {I A V : Type}

def put (a : I → A) (v : I → V) (o : A → V) (x : A) : V :=
  if h : ∃ i, a i = x then v h.choose else o x

def read (a : I → A) (o : A → V) := fun i => o (a i)

lemma put_at {a : I → A} (ha : Function.Injective a) (v : I → V) (o : A → V) (i : I) :
    put a v o (a i) = v i := by
  have h : ∃ j, a j = a i := ⟨i,rfl⟩
  rw [put,dite_eq_left h,ha h.choose_spec]

lemma put_away {a : I → A} {x : A} (h : ∀ i, a i ≠ x) (v : I → V) (o : A → V) :
    put a v o x = o x := by rw [put,dite_eq_right (not_exists.mpr h)]

lemma put_twice (a : I → A) (o : A → V) (v : I → V) :
    put a (read a o) (put a v o) = o := by
  funext x
  by_cases hx : ∃ i, a i = x
  · rw [put,dite_eq_left hx,read,hx.choose_spec]
  · simp [put,hx]

def exchange (a : I → A) (s : (A → V) × (I → V)) :=
  (put a s.2 s.1,read a s.1)

lemma involution {a : I → A} (ha : Function.Injective a) :
    Function.Involutive (exchange (V := V) a) := by
  rintro ⟨o,v⟩
  exact Prod.ext (put_twice a o v) (funext (put_at ha v o))

variable [Fintype I] [Fintype A] [Fintype V] [DecidableEq I] [DecidableEq A]

lemma swap {a : I → A} (ha : Function.Injective a) (f : (A → V) → (I → V) → ℝ) :
    avg (fun o => avg fun v => f (put a v o) (read a o)) =
    avg (fun o => avg fun v => f o v) := by
  have h := avg_perm (involution ha).toPerm (fun s => f s.1 s.2)
  rw [avg_prod,avg_prod (fun s => f s.1 s.2)] at h
  exact h

lemma overwrite [Nonempty V] {a : I → A} (ha : Function.Injective a) (f : (A → V) → ℝ) :
    avg (fun o => avg fun v => f (put a v o)) = avg f := by
  simpa using swap ha (fun o (_ : I → V) => f o)

lemma program [Nonempty V] {a : I → A} (ha : Function.Injective a)
    (f : (A → V) → (I → V) → ℝ) :
    avg (fun o => avg fun v => f (put a v o) v) = avg (fun o => f o (read a o)) := by
  have h := overwrite ha (fun o => f o (read a o))
  have e (v : I → V) (o : A → V) : read a (put a v o) = v := funext (put_at ha v o)
  simp_rw [e] at h
  exact h

/-- The responses to fresh, separately tagged addresses are independent. -/
lemma fresh [Nonempty V] {a : I → A} (ha : Function.Injective a) (f : (I → V) → ℝ) :
    avg (fun o => f (read a o)) = avg f := by
  simpa using (program ha (fun _ v => f v)).symm

end Oracle

lemma win_not (p : Prop) : win (¬p) = 1 - win p := by
  by_cases h : p <;> simp [win,h]

lemma prob_complement {Ω : Type} [Fintype Ω] [Nonempty Ω] (u : Ω → Prop) :
    prob (fun x => ¬u x) = 1 - prob u := by
  simp only [prob,win_not,avg_sub,avg_const]

end RandomOT
end
end

/-! ## Projection -/
section
/-! Ordinary (unreduced) polynomial products and the two mask columns. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Check

abbrev Code (F : Type) [Field F] (d : ℕ) := ↥(degreeLT F d)
abbrev Vec (C R : Type) := (C → R) × R × R
abbrev Data (C F : Type) [Field F] (d : ℕ) := C → Code F d
abbrev Block (C F : Type) [Field F] (d : ℕ) := Vec C (Code F d)

variable {C F : Type} [Field F] {d : ℕ}

instance codeFinite [Fintype F] : Fintype (Code F d) :=
  Fintype.ofEquiv (Fin d → F) (degreeLTEquiv F d).symm.toEquiv

theorem code_card [Fintype F] :
    Fintype.card (Code F d) = Fintype.card F ^ d := by
  rw [Fintype.card_congr (degreeLTEquiv F d).toEquiv]
  simp

def values (u : Data C F d) (i : F) : C → F := fun j => eval i (u j).val

def evaluate (u : Block C F d) (i : F) : Vec C F :=
  (values u.1 i,eval i u.2.1.val,eval i u.2.2.val)

lemma prod_lt {e : ℕ} {f g : F[X]} (hf : f.degree < (d : WithBot ℕ))
    (hg : g.degree ≤ (e : WithBot ℕ)) : (f * g).degree < ((d+e : ℕ) : WithBot ℕ) := by
  rw [Nat.cast_add]
  exact (degree_mul_le _ _).trans_lt ((add_le_add le_rfl hg).trans_lt
    (WithBot.add_lt_add_of_lt_of_le WithBot.coe_ne_bot hf le_rfl))

variable [Fintype C]
def weighted (p y : Data C F d) := ∑ j, (p j).val * (y j).val

lemma weighted_mem (p y : Data C F d) : weighted p y ∈ degreeLT F (d+d) := by
  refine Submodule.sum_mem _ fun j _ => mem_degreeLT.mpr ?_
  exact prod_lt (mem_degreeLT.mp (p j).property) (mem_degreeLT.mp (y j).property).le

def project (p : Data C F d) (u : Block C F d) :=
  weighted p u.1 + (u.2.1.val + u.2.2.val * X ^ d)

def scalar (p : Data C F d) (i : F) (z : Vec C F) :=
  (∑ j, eval i (p j).val * z.1 j) + (z.2.1 + z.2.2 * i ^ d)

theorem projected_value (p : Data C F d) (u : Block C F d) (i : F) :
    eval i (project p u) = scalar p i (evaluate u i) := by
  simp [project,weighted,scalar,evaluate,values,eval_finsetSum]

theorem project_add (p : Data C F d) (u v : Block C F d) :
    project p (u+v) = project p u + project p v := by
  simp only [project,weighted,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
    mul_add,add_mul,Finset.sum_add_distrib]
  ring

theorem project_zero (p : Data C F d) : project p 0 = 0 := by
  simp [project,weighted]

theorem scalar_add (p : Data C F d) (i : F) (u v : Vec C F) :
    scalar p i (u+v) = scalar p i u + scalar p i v := by
  simp only [scalar,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    mul_add,add_mul,Finset.sum_add_distrib]
  ring

theorem project_challenge (p q : Data C F d) (u : Block C F d) :
    project (p+q) u = project p u + weighted q u.1 := by
  simp only [project,weighted,Pi.add_apply,Submodule.coe_add,add_mul,Finset.sum_add_distrib]
  ring

theorem scalar_challenge (p q : Data C F d) (i : F) (z : Vec C F) :
    scalar (p+q) i z = scalar p i z + ∑ j, eval i (q j).val * z.1 j := by
  simp only [scalar,Pi.add_apply,Submodule.coe_add,eval_add,add_mul,Finset.sum_add_distrib]
  ring

def maskEquiv (p u : Data C F d) : (Code F d × Code F d) ≃ Code F (d+d) :=
  (degreeLT.addLinearEquiv F d d).symm.toEquiv.trans
    (Equiv.addLeft ⟨weighted p u, weighted_mem p u⟩)

theorem mask_equation (p u : Data C F d) (m : Code F d × Code F d) :
    (maskEquiv p u m).val = project p (u,m) := by
  change weighted p u + ((degreeLT.addLinearEquiv F d d).symm m).val = _
  rw [degreeLT.addLinearEquiv_symm_apply]
  rfl

theorem mask_uniform [Fintype F] (p u : Data C F d) (test : F[X] → ℝ) :
    avg (fun m => test (project p (u,m))) = avg (fun z : Code F (d+d) => test z.val) := by
  simp_rw [← mask_equation]
  exact avg_equiv (maskEquiv p u) (fun z => test z.val)

theorem mask_only {p : Data C F d} {m : Code F d × Code F d}
    (h : project p (0,m) = 0) : m = 0 := by
  apply (maskEquiv p 0).injective
  apply Subtype.ext
  rw [mask_equation,mask_equation,h]
  exact (project_zero p).symm

/-- After fixing a nonzero data component, varying its multiplier is
    injective. A mask-only difference has no exceptional challenges. -/
theorem projection_bound [Fintype F] [DecidableEq C] {u : Block C F d} (hu : u ≠ 0) :
    prob (fun p : Data C F d => project p u = 0) ≤ 1 / (Fintype.card F : ℝ) ^ d := by
  by_cases he : u.1 = 0
  · have hne (p : Data C F d) : project p u ≠ 0 := by
      intro h
      exact hu (Prod.ext he (mask_only (p := p) (m := u.2) (by rw [← he]; exact h)))
    simp [prob,win,hne]
  obtain ⟨j,hj⟩ : ∃ j, u.1 j ≠ 0 := by
    by_contra! h
    exact he (funext h)
  let f : Code F d → Data C F d := fun a i => if i = j then a else 0
  have hf (a : Code F d) : weighted (f a) u.1 = a.val * (u.1 j).val := by
    unfold weighted
    rw [Finset.sum_eq_single j]
    · simp [f]
    · intro i _ hi; simp [f,hi]
    · simp
  have hc : (Fintype.card F : ℝ) ^ d = Fintype.card (Code F d) := by
    rw [code_card,Nat.cast_pow]
  rw [hc]
  refine prob_translate _ f fun p a b ha hb => ?_
  rw [project_challenge,hf] at ha hb
  exact Subtype.ext (mul_right_cancel₀ (show (u.1 j).val ≠ 0 from fun h =>
    hj (Subtype.ext h)) (add_left_cancel (ha.trans hb.symm)))

end RandomOT.Check
end
end

/-! ## Decode -/
section
/-! Simultaneous polynomial decoding. Any solution with a nonzero locator
    recovers a nearby word, if one exists. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Check
variable {C F : Type} [Field F] [Fintype F] {d e : ℕ}

def errors (Z : F → C → F) (U : Data C F d) : Finset F :=
  Finset.univ.filter fun i => values U i ≠ Z i

lemma err_iff (Z : F → C → F) (U : Data C F d) (i : F) :
    i ∈ errors Z U ↔ values U i ≠ Z i := by simp [errors]

def Locator (d e : ℕ) (Z : F → C → F) (E : F[X]) (A : C → F[X]) : Prop :=
  E ≠ 0 ∧ E.degree ≤ (e : WithBot ℕ) ∧
    (∀ j, (A j).degree < ((d+e : ℕ) : WithBot ℕ)) ∧
    ∀ (i : F) (j : C), eval i (A j) = eval i E * Z i j

theorem locator_exists {Z : F → C → F} {U : Data C F d}
    (h : (errors Z U).card ≤ e) : ∃ E A, Locator d e Z E A := by
  let S := errors Z U
  let E : F[X] := ∏ i ∈ S, (X - Polynomial.C i)
  have hE : E ≠ 0 :=
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C i).ne_zero
  have hdeg : E.degree ≤ (e : WithBot ℕ) := by
    unfold E
    rw [degree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
    simp only [degree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  refine ⟨E,fun j => (U j).val * E,hE,hdeg,fun j =>
    prod_lt (mem_degreeLT.mp (U j).property) hdeg,fun i j => ?_⟩
  rw [eval_mul,mul_comm]
  by_cases hi : i ∈ S
  · have h0 : eval i E = 0 := by
      rw [show E = _ from rfl,eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [h0,zero_mul,zero_mul]
  · have he : values U i = Z i := not_not.mp (mt (err_iff Z U i).mpr hi)
    rw [← he]; rfl

theorem locator_recovers {Z : F → C → F} {U : Data C F d} {E : F[X]} {A : C → F[X]}
    (size : d + 2*e ≤ Fintype.card F) (h : (errors Z U).card ≤ e)
    (sol : Locator d e Z E A) (j : C) : A j = (U j).val * E := by
  let S := Finset.univ \ errors Z U
  have hS : d+e ≤ S.card := by
    have ha := Finset.le_card_sdiff (errors Z U) (Finset.univ : Finset F)
    rw [Finset.card_univ] at ha
    unfold S
    omega
  have hn : ((d+e : ℕ) : WithBot ℕ) ≤ ↑S.card := by exact_mod_cast hS
  refine eq_of_degrees_lt_of_eval_index_eq (v := id) S (Set.injOn_id _) ((sol.2.2.1 j).trans_le hn)
    ((prod_lt (mem_degreeLT.mp (U j).property) sol.2.1).trans_le hn) fun i hi => ?_
  have he : values U i = Z i :=
    not_not.mp (mt (err_iff Z U i).mpr (Finset.mem_sdiff.mp hi).2)
  rw [id_eq,sol.2.2.2,eval_mul,mul_comm,← he]
  rfl

theorem decode_unique {Z : F → C → F} {U V : Data C F d}
    (size : d + 2*e ≤ Fintype.card F) (hu : (errors Z U).card ≤ e)
    (hv : (errors Z V).card ≤ e) : U = V := by
  obtain ⟨E,A,h⟩ := locator_exists hu
  funext j
  apply Subtype.ext
  apply mul_right_cancel₀ h.1
  exact (locator_recovers size hu h j).symm.trans (locator_recovers size hv h j)

def decode (d e : ℕ) (Z : F → C → F) : Data C F d :=
  if h : ∃ U : Data C F d, (errors Z U).card ≤ e then h.choose else 0

lemma decode_correct {Z : F → C → F} {U : Data C F d}
    (size : d + 2*e ≤ Fintype.card F) (h : (errors Z U).card ≤ e) :
    decode d e Z = U := by
  have he : ∃ V : Data C F d, (errors Z V).card ≤ e := ⟨U,h⟩
  rw [decode,dite_eq_left he]
  exact decode_unique size he.choose_spec h

def interpolate (S : Finset F) (hs : S.card ≤ d) (v : S → F) : Code F d :=
  ⟨Lagrange.interpolate Finset.univ (fun i : S => i.val) v,
    mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt v (Subtype.val_injective.injOn)).trans_le
      (by rw [Finset.card_univ,Fintype.card_coe]; exact_mod_cast hs))⟩

omit [Fintype F] in
theorem interpolate_spec (S : Finset F) (hs : S.card ≤ d) (v : S → F) (i : S) :
    eval i.val (interpolate S hs v).val = v i :=
  Lagrange.eval_interpolate_at_node v Subtype.val_injective.injOn (Finset.mem_univ i)

end RandomOT.Check
end
end

/-! ## Subset -/
section
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Check
variable {C F : Type} [Field F] [Fintype F] {d m e : ℕ}

variable [Fintype C] [DecidableEq C]

/-- Exactly one nonzero coefficient of each scalar equation is enough.
    The witness coordinate can vary between rows. -/
theorem subset_bound (S : Finset F) (hs : S.card ≤ d) (z : F → Vec C F)
    (h : ∀ i ∈ S, (z i).1 ≠ 0) :
    prob (fun p : Data C F d => ∀ i ∈ S, scalar p i (z i) = 0) ≤
      1 / (Fintype.card F : ℝ) ^ S.card := by
  have hne (i : S) : ∃ j, (z i.val).1 j ≠ 0 := by
    by_contra! hj
    exact h i i.property (funext hj)
  choose col hc using hne
  let perturb : (S → F) → Data C F d :=
    fun v j => interpolate S hs (fun i => if j = col i then v i else 0)
  have term (p : Data C F d) (v : S → F) (i : S) :
      scalar (p + perturb v) i.val (z i.val) =
      scalar p i.val (z i.val) + v i * (z i.val).1 (col i) := by
    rw [scalar_challenge]
    simp only [perturb,interpolate_spec,ite_mul,zero_mul,Fintype.sum_ite_eq']
  have hc' : (Fintype.card F : ℝ) ^ S.card = Fintype.card (S → F) := by simp
  rw [hc']
  refine prob_translate _ perturb fun p v w hv hw => ?_
  funext i
  have eq := (hv i i.property).trans (hw i i.property).symm
  rw [term,term] at eq
  exact mul_right_cancel₀ (hc i) (add_left_cancel eq)

def subsetBad (z : F → Vec C F) (m : ℕ) (p : Data C F d) :=
  ∃ S : Finset F, S.card = m ∧ ∀ i ∈ S, (z i).1 ≠ 0 ∧ scalar p i (z i) = 0

lemma subset_union (z : F → Vec C F) (hmd : m ≤ d) :
    prob (subsetBad (d := d) z m) ≤
      2 ^ Fintype.card F * (1 / (Fintype.card F : ℝ) ^ m) := by
  rw [show (2:ℝ) ^ Fintype.card F = Fintype.card (Finset F) by simp]
  refine prob_union (p := fun (S : Finset F) p => S.card = m ∧ ∀ i ∈ S,
    (z i).1 ≠ 0 ∧ scalar p i (z i) = 0) (fun _ h => h) fun S => ?_
  by_cases hs : S.card = m ∧ ∀ i ∈ S, (z i).1 ≠ 0
  · refine (prob_mono (q := fun p : Data C F d => ∀ i ∈ S, scalar p i (z i) = 0)
      fun _ h i hi => (h.2 i hi).2).trans ?_
    rw [← hs.1]
    exact subset_bound S (by omega) z hs.2
  · have hn (p : Data C F d) :
        ¬(S.card = m ∧ ∀ i ∈ S, (z i).1 ≠ 0 ∧ scalar p i (z i) = 0) :=
      fun h => hs ⟨h.1, fun i hi => (h.2 i hi).1⟩
    simp only [prob,win,hn,ite_false,avg_const]
    positivity

/-- Hidden checks use a fresh bit for every row. -/
def falseRows (u v : F → B → F) :=
  Finset.univ.filter fun i => u i ≠ v i

def Known (u v : F → B → F) (ζ : F → B) := ∀ i, u i (ζ i) = v i (ζ i)

omit [Fintype C] [DecidableEq C] [Field F] [Fintype F] in
lemma differ_only_one {u v : B → F} {a b : B} (hn : u ≠ v)
    (ha : u a = v a) (hb : u b = v b) : a = b := by
  by_contra h
  apply hn
  funext i
  have he : i = a ∨ i = b := by
    rcases bcases i with e|e <;> rcases bcases a with ea|ea <;>
      rcases bcases b with eb|eb <;> simp_all
  exact he.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

omit [Fintype C] [DecidableEq C] [Field F] in
theorem false_bound (u v : F → B → F) (m : ℕ) :
    prob (fun ζ => Known u v ζ ∧ m < (falseRows u v).card) ≤ 1 / (2:ℝ)^m := by
  by_cases h : m < (falseRows u v).card
  · obtain ⟨S,hS,he⟩ := Finset.exists_subset_card_eq h.le
    let f : (S → B) → F → B := fun y i => if hi : i ∈ S then y ⟨i,hi⟩ else 0
    have hc : (2:ℝ)^m = Fintype.card (S → B) := by simp [B,ZMod.card,he]
    rw [hc]
    refine prob_translate _ f fun ζ a b ha hb => ?_
    funext i
    have hn := (Finset.mem_filter.mp (hS i.property)).2
    have eq := differ_only_one hn (ha.1 i) (hb.1 i)
    simpa [f,i.property] using eq
  · simp [prob,win,h]

end RandomOT.Check
end
end

/-! ## Accept -/
section
/-! Fix the ordinary oracle and the prechallenge transcript. Malformed
    setup packets may induce an arbitrary function W of the secret. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT

abbrev Secret (K : Type) := K → B
def times {R : Type} [Zero R] (b : B) (u : R) := if b = 1 then u else 0

namespace Check
structure Setup (K C F : Type) [Field F] (d : ℕ) where
  W : Secret K → K → Block C F d
  packet : F → Vec C F
  streams : F → B → Vec C F

structure Answer (K F : Type) [Field F] where
  permit : Prop
  U : F[X]
  V : K → F[X]
  opening : F → B → F

variable {K C F : Type} [Field F] {d : ℕ}
namespace Setup
variable (S : Setup K C F d)

def word (i : F) := S.packet i + S.streams i 0 + S.streams i 1
def received (i : F) := (S.word i).1

/-- Deterministically select one differing coordinate before the challenge. -/
def difference (x y : Secret K) : Block C F d :=
  if h : ∃ k, x k ≠ y k then S.W x h.choose + S.W y h.choose else 0

def residual (x y : Secret K) (k : K) :=
  S.W x k + S.W y k - if x k = y k then 0 else S.difference x y

def gap (x y : Secret K) (i : F) := evaluate (S.difference x y) i - S.word i

variable [Fintype C]
def truth (p : Data C F d) (i : F) (b : B) := scalar p i (S.streams i b)

def Accept (p : Data C F d) (r : Answer K F) (ζ : F → B) (x : Secret K) :=
  r.permit ∧ Known r.opening (S.truth p) ζ ∧
  (∀ i, scalar p i (S.packet i) + r.opening i 0 + r.opening i 1 = eval i r.U) ∧
  ∀ k, project p (S.W x k) = r.V k + times (x k) r.U

lemma project_sub (p : Data C F d) (u v : Block C F d) :
    project p (u-v) = project p u - project p v :=
  eq_sub_iff_add_eq.mpr (by rw [← project_add,sub_add_cancel])

lemma scalar_sub (p : Data C F d) (i : F) (u v : Vec C F) :
    scalar p i (u-v) = scalar p i u - scalar p i v :=
  eq_sub_iff_add_eq.mpr (by rw [← scalar_add,sub_add_cancel])

variable {S} {p : Data C F d} {r : Answer K F} {ζ : F → B} {x y : Secret K}
variable [CharP F 2]

lemma pair_column (hx : S.Accept p r ζ x) (hy : S.Accept p r ζ y) (k : K) :
    project p (S.W x k + S.W y k) = if x k = y k then 0 else r.U := by
  rw [project_add,hx.2.2.2,hy.2.2.2,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  rcases bcases (x k) with a|a <;> rcases bcases (y k) with b|b <;>
    simp [a,b,times,CharTwo.add_self_eq_zero]

lemma pair_project (hx : S.Accept p r ζ x) (hy : S.Accept p r ζ y) (hne : x ≠ y) :
    project p (S.difference x y) = r.U := by
  have h : ∃ k, x k ≠ y k := not_forall.mp (mt funext hne)
  rw [difference,dite_eq_left h,pair_column hx hy,ite_eq_right h.choose_spec]

lemma residual_zero (hx : S.Accept p r ζ x) (hy : S.Accept p r ζ y)
    (hne : x ≠ y) (k : K) : project p (S.residual x y k) = 0 := by
  rw [residual,project_sub,pair_column hx hy]
  split
  · rw [project_zero,sub_self]
  · rw [pair_project hx hy hne,sub_self]

lemma gap_zero (hx : S.Accept p r ζ x) (hy : S.Accept p r ζ y)
    (hne : x ≠ y) {i : F} (ht : r.opening i = S.truth p i) :
    scalar p i (S.gap x y i) = 0 := by
  rw [gap,scalar_sub,← projected_value,pair_project hx hy hne,word,
    scalar_add,scalar_add,← hx.2.2.1 i,ht]
  exact sub_self _

variable [Fintype F]
def FalsePass (S : Setup K C F d) (p : Data C F d) (r : Answer K F)
    (m : ℕ) (ζ : F → B) := Known r.opening (S.truth p) ζ ∧
    m < (falseRows r.opening (S.truth p)).card

theorem too_far (hx : S.Accept p r ζ x) (hy : S.Accept p r ζ y)
    (hne : x ≠ y) {m e : ℕ} (hme : 2*m ≤ e) (hf : ¬S.FalsePass p r m ζ)
    (hd : e < (errors S.received (S.difference x y).1).card) :
    subsetBad (S.gap x y) m p := by
  let E := errors S.received (S.difference x y).1
  let U := falseRows r.opening (S.truth p)
  have hu : U.card ≤ m := le_of_not_gt fun h => hf ⟨hx.2.1,h⟩
  have he : e < E.card := hd
  have h : m ≤ (E \ U).card := (show m ≤ E.card - U.card by omega).trans
    (Finset.le_card_sdiff U E)
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq h
  refine ⟨T,ht,fun i hi => ?_⟩
  obtain ⟨hiE,hiU⟩ := Finset.mem_sdiff.mp (hT hi)
  have hneval := (err_iff S.received (S.difference x y).1 i).mp hiE
  refine ⟨sub_ne_zero.mpr hneval,gap_zero hx hy hne ?_⟩
  by_contra hn
  exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

end Setup
end Check
end RandomOT
end
end

/-! ## Binding -/
section
/-! A single accepting-set event before any delivery decision. -/
noncomputable section
open scoped Classical
namespace RandomOT

def pairLoss (K r d m : ℕ) : ℝ :=
  (2^K)^2 * (1 / (r:ℝ)^d + 2^r * (1 / (r:ℝ)^m))

def verifyLoss (K r d m : ℕ) : ℝ := 1/2^m + pairLoss K r d m

namespace Check.Setup
variable {K C F : Type} [Field F] {d m e : ℕ}
  [Fintype C] [Fintype F] (S : Setup K C F d)

def residualBad (x y : Secret K) (p : Data C F d) :=
  (∃ k, S.residual x y k ≠ 0) ∧ ∀ k, project p (S.residual x y k) = 0

def pairBad (m : ℕ) (a : Secret K × Secret K) (p : Data C F d) :=
  S.residualBad a.1 a.2 p ∨ subsetBad (S.gap a.1 a.2) m p

def challengeBad (m : ℕ) (p : Data C F d) :=
  ∃ a, S.pairBad m a p

def bad (m : ℕ) (r : Data C F d → Answer K F) (p : Data C F d) (ζ : F → B) :=
  S.FalsePass p (r p) m ζ ∨ S.challengeBad m p

section Counting
variable [DecidableEq C]

theorem residual_bound (x y : Secret K) :
    prob (S.residualBad x y) ≤ 1 / (Fintype.card F : ℝ)^d := by
  by_cases h : ∃ k, S.residual x y k ≠ 0
  · exact (prob_mono fun _ hp => hp.2 h.choose).trans (projection_bound h.choose_spec)
  · simp [prob,win,residualBad,h]

theorem pair_bound (hmd : m ≤ d) (a : Secret K × Secret K) :
    prob (S.pairBad m a) ≤ 1 / (Fintype.card F : ℝ)^d +
      2^(Fintype.card F) * (1 / (Fintype.card F : ℝ)^m) :=
  (prob_add (p := S.residualBad a.1 a.2) (q := subsetBad (S.gap a.1 a.2) m)
    (fun _ h => h)).trans (add_le_add (S.residual_bound a.1 a.2) (subset_union _ hmd))

variable [Fintype K] [DecidableEq K]
theorem challenge_bound (hmd : m ≤ d) :
    prob (S.challengeBad m) ≤ pairLoss (Fintype.card K) (Fintype.card F) d m := by
  refine (prob_union (fun _ h => h) (S.pair_bound hmd)).trans_eq ?_
  simp [pairLoss,Secret,B,ZMod.card,pow_two]

theorem verify_bound (hmd : m ≤ d) (r : Data C F d → Answer K F) :
    avg (fun p => prob (S.bad m r p)) ≤ verifyLoss (Fintype.card K) (Fintype.card F) d m := by
  calc
    _ ≤ avg (fun p => 1/2^m + win (S.challengeBad m p)) := by
      refine avg_mono fun p => ?_
      refine (prob_add (p := S.FalsePass p (r p) m) (q := fun _ => S.challengeBad m p)
        (fun _ h => h)).trans ?_
      exact add_le_add (false_bound _ _ m) (avg_const _).le
    _ ≤ _ := by
      rw [avg_add,avg_const]
      exact add_le_add le_rfl (S.challenge_bound hmd)

end Counting

def decoded (e : ℕ) := decode d e S.received

def corrected (e : ℕ) (bit : Data C F d →+ B) (x : Secret K) : Secret K :=
  fun k => bit (S.W x k).1 + bit (S.decoded e) * x k

variable {S} [CharP F 2] {p : Data C F d} {ζ : F → B}
    {r : Data C F d → Answer K F} {x y : Secret K}

theorem difference_exact (hme : 2*m ≤ e) (size : d + 2*e ≤ Fintype.card F)
    (good : ¬S.bad m r p ζ)
    (hx : S.Accept p (r p) ζ x) (hy : S.Accept p (r p) ζ y) (hne : x ≠ y) (k : K) :
    (S.W x k).1 + (S.W y k).1 = if x k = y k then 0 else S.decoded e := by
  have hpair : ¬S.pairBad m (x,y) p := fun h => good (.inr ⟨(x,y),h⟩)
  have hr : S.residual x y k = 0 := by
    by_contra hn
    exact hpair (.inl ⟨⟨k,hn⟩,residual_zero hx hy hne⟩)
  have hd : (errors S.received (S.difference x y).1).card ≤ e :=
    le_of_not_gt fun h => hpair (.inr (too_far hx hy hne hme (fun f => good (.inl f)) h))
  have eq := congrArg Prod.fst (sub_eq_zero.mp hr)
  rw [decoded,decode_correct size hd]
  split <;> rename_i h <;> simpa [h] using eq

/-- All corrected rows are equal throughout the accepting set, even
    when the probability of acceptance is very small. -/
theorem common (hme : 2*m ≤ e) (size : d + 2*e ≤ Fintype.card F) (good : ¬S.bad m r p ζ)
    (hx : S.Accept p (r p) ζ x) (hy : S.Accept p (r p) ζ y) (bit : Data C F d →+ B) :
    S.corrected e bit x = S.corrected e bit y := by
  by_cases h : x = y
  · rw [h]
  funext k
  have hq := congrArg bit (difference_exact hme size good hx hy h k)
  rw [map_add] at hq
  rw [corrected,corrected,← CharTwo.add_eq_zero,add_add_add_comm,hq,← mul_add]
  rcases bcases (x k) with a|a <;> rcases bcases (y k) with b|b <;> simp [a,b,badd]

end Check.Setup
end RandomOT
end
end

/-! ## Experiment -/
section
/-! Finite adaptive query trees describe arbitrary classical observations
    of the fresh output slice, before and after the delivery decision. -/
noncomputable section
open scoped Classical
namespace RandomOT
inductive Probe (A V X : Type) : Type where
  | ret (x : X)
  | ask (a : A) (next : V → Probe A V X)

namespace Probe
variable {A V X : Type}
def run (o : A → V) : Probe A V X → X
  | .ret x => x
  | .ask a next => run o (next (o a))

def queries (o : A → V) : Probe A V X → Finset A
  | .ret _ => ∅
  | .ask a next => insert a (queries o (next (o a)))

theorem local_run {o o' : A → V} (q : Probe A V X)
    (h : ∀ a ∈ queries o q, o' a = o a) : run o' q = run o q := by
  induction q with
  | ret x => rfl
  | ask a next ih =>
    rw [run,run,h a (Finset.mem_insert_self _ _)]
    exact ih _ fun b hb => h b (Finset.mem_insert_of_mem hb)
end Probe

abbrev Addr (K N : Type) := N × B × Secret K
abbrev Output (K N V : Type) := Addr K N → V
abbrev Delivery (N V : Type) := (N → B) × (N → V) × (N → V)
abbrev Test (K N V : Type) := Option (Delivery N V) → Probe (Addr K N) V Prop

namespace Check
structure Receiver (K C F N V : Type) [Field F] (d : ℕ) where
  setup : Setup K C F d
  bit : N → Data C F d →+ B
  pre : Data C F d → (N → B) → Probe (Addr K N) V (Answer K F × Test K N V)

namespace Receiver
variable {K C F N V : Type} [Field F] {d e Q : ℕ} (A : Receiver K C F N V d)

def answer (f : N → B) (o : Output K N V) (p : Data C F d) :=
  (Probe.run o (A.pre p f)).1

def finish (p : Data C F d) (f : N → B) (o : Output K N V) (out : Option (Delivery N V)) :=
  (Probe.run o (A.pre p f)).2 out

def result (p : Data C F d) (f : N → B) (o : Output K N V) (out : Option (Delivery N V)) :=
  Probe.run o (A.finish p f o out)

def log (p : Data C F d) (f : N → B) (o : Output K N V) (out : Option (Delivery N V)) :=
  Probe.queries o (A.pre p f) ∪ Probe.queries o (A.finish p f o out)

def Limited (Q : ℕ) := ∀ p f o out, (A.log p f o out).card ≤ Q

lemma same_result {p : Data C F d} {f : N → B} {o o' : Output K N V}
    {out : Option (Delivery N V)}
    (h : ∀ a ∈ A.log p f o out, o' a = o a) :
    A.answer f o' p = A.answer f o p ∧ A.result p f o' out = A.result p f o out := by
  have he := Probe.local_run (o := o) (o' := o') (A.pre p f)
    fun a ha => h a (Finset.mem_union_left _ ha)
  refine ⟨congrArg Prod.fst he, ?_⟩
  have hf : A.finish p f o' out = A.finish p f o out := by unfold finish; rw [he]
  rw [result,result,hf]
  exact Probe.local_run _ fun a ha => h a (Finset.mem_union_right _ ha)

variable [Fintype F]

def unpack (e : ℕ) : N → B := fun j => A.bit j (A.setup.decoded e)

def chosen (e : ℕ) (f : N → B) (x : Secret K) (j : N) : Addr K N :=
  (j,(f + A.unpack e) j,A.setup.corrected e (A.bit j) x)

def other (e : ℕ) (f : N → B) (x : Secret K) (j : N) : Addr K N :=
  (j,(f + A.unpack e) j + 1,A.setup.corrected e (A.bit j) x + x)

lemma chosen_inj (f : N → B) (x : Secret K) : Function.Injective (A.chosen e f x) :=
  fun _ _ h => congrArg Prod.fst h
lemma other_inj (f : N → B) (x : Secret K) : Function.Injective (A.other e f x) :=
  fun _ _ h => congrArg Prod.fst h

lemma distinct (f : N → B) (x : Secret K) (i j : N) :
    A.other e f x i ≠ A.chosen e f x j := by
  intro h
  have hi : i = j := congrArg Prod.fst h
  subst i
  have hb := congrArg (fun a : Addr K N => a.2.1) h
  simp [other,chosen] at hb

/-- Both addresses agree exactly with the original branch formula.
    The decoder only relabels the two branches in the real experiment. -/
def raw (f : N → B) (x : Secret K) (j : N) (b : B) : Secret K :=
  fun k => A.bit j (A.setup.W x k).1 + (b + f j) * x k

lemma chosen_raw (f : N → B) (x : Secret K) (j : N) :
    (A.chosen e f x j).2.2 = A.raw f x j (f j + A.unpack e j) := by
  funext k
  simp only [chosen,Setup.corrected,raw,unpack,add_right_comm (f j),badd,zero_add]

lemma other_raw (f : N → B) (x : Secret K) (j : N) :
    (A.other e f x j).2.2 = A.raw f x j (f j + A.unpack e j + 1) := by
  funext k
  simp only [other,Setup.corrected,Pi.add_apply,raw,unpack]
  rw [add_right_comm (f j + _), add_right_comm (f j), badd, zero_add,add_mul,one_mul,add_assoc]

def delivery (e : ℕ) (f : N → B) (x : Secret K) (o : Output K N V) (v : N → V) :
    Delivery N V := (f + A.unpack e,Oracle.read (A.chosen e f x) o,v)

variable [Fintype C]

def accepts (p : Data C F d) (f : N → B) (o : Output K N V) (ζ : F → B) (x : Secret K) :=
  A.setup.Accept p (A.answer f o p) ζ x

def hit (e : ℕ) (p : Data C F d) (f : N → B) (o : Output K N V) (ζ : F → B)
    (v : N → V) (x : Secret K) :=
  A.accepts p f o ζ x ∧ ∃ j, A.other e f x j ∈ A.log p f o (some (A.delivery e f x o v))

def outcome (p : Data C F d) (f : N → B) (o : Output K N V) (ζ : F → B)
    (x : Secret K) (out : Delivery N V) :=
  A.result p f o (if A.accepts p f o ζ x then some out else none)

def natural (e : ℕ) (p : Data C F d) (f : N → B) (o : Output K N V) (ζ : F → B)
    (x : Secret K) := A.outcome p f o ζ x (A.delivery e f x o (Oracle.read (A.other e f x) o))

def hybrid (e : ℕ) (p : Data C F d) (f : N → B) (o : Output K N V) (ζ : F → B)
    (x : Secret K) (v : N → V) := A.outcome p f o ζ x (A.delivery e f x o v)

/-- The ideal experiment supplies choices and selected strings before
    delivery. The simulator never sees the independent opposite strings. -/
def ideal (e : ℕ) (p : Data C F d) (a : N → B) (o : Output K N V) (ζ : F → B)
    (x : Secret K) (u v : N → V) :=
  let f := a + A.unpack e
  let o' := Oracle.put (A.chosen e f x) u o
  A.outcome p f o' ζ x (a,u,v)

end Receiver
end Check
end RandomOT
end
end

/-! ## Honest -/
section
noncomputable section
open Polynomial
namespace RandomOT

lemma char_two_cancel {R : Type} [NonAssocSemiring R] [CharP R 2] (x y : R) :
    x + (x + y) = y := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma char_two_cancel' {R : Type} [NonAssocSemiring R] [CharP R 2] (x y : R) :
    x + y + y = x := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

namespace Check
variable {K C F : Type} [Field F] {d : ℕ} [Fintype C]

def packets (U : Block C F d) (R : F → B → Vec C F) (i : F) :=
  R i 0 + R i 1 + evaluate U i

def honestAnswer (U : Block C F d) (V : K → Block C F d)
    (R : F → B → Vec C F) (p : Data C F d) : Answer K F :=
  ⟨True,project p U,fun k => project p (V k),fun i b => scalar p i (R i b)⟩

lemma project_times (p : Data C F d) (u : Block C F d) (b : B) :
    project p (times b u) = times b (project p u) := by
  unfold times
  split
  · rfl
  · exact project_zero _

variable [CharP F 2]

theorem packet_equation (U : Block C F d) (R : F → B → Vec C F) (p : Data C F d) (i : F) :
    scalar p i (packets U R i) + scalar p i (R i 0) + scalar p i (R i 1) =
      eval i (project p U) := by
  rw [packets,scalar_add,scalar_add,projected_value,add_assoc (_ + _ + _),
    add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem honest_accept (S : Setup K C F d) (U : Block C F d) (V : K → Block C F d)
    (p : Data C F d) (ζ : F → B) (x : Secret K)
    (hd : S.packet = packets U S.streams)
    (hw : ∀ k, S.W x k = V k + times (x k) U) :
    S.Accept p (honestAnswer U V S.streams p) ζ x := by
  refine ⟨trivial,fun _ => rfl,?_,?_⟩
  · rw [hd]
    exact packet_equation _ _ _
  · intro k
    rw [hw,project_add,project_times]
    rfl

omit [Fintype C] in
theorem honest_address {x : Secret K} {u f : B} {V W : Secret K}
    (hw : ∀ k, W k = V k + u * x k) :
    (fun k => W k + (u + f + f) * x k) = V := by
  funext k
  rw [hw,bcancel',bcancel']

variable {N : Type}
def branch (x : Secret K) (W : N → Secret K) (f : N → B) (j : N × B) : Addr K N :=
  (j.1,j.2,fun k => W j.1 k + (j.2 + f j.1) * x k)

lemma branch_inj (x : Secret K) (W : N → Secret K) (f : N → B) :
    Function.Injective (branch x W f) :=
  fun _ _ h => Prod.ext (congrArg (fun a : Addr K N => a.1) h) (congrArg (fun a : Addr K N => a.2.1) h)

section Delivery
variable [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
  {L : Type} [Fintype L] [Nonempty L]

/-- Independently uniform flips make the delivered choices uniform.
    Pair and branch tags separate all fresh addresses. -/
theorem honest_outputs (x : Secret K) (W : N → Secret K) (u : N → B)
    (test : (N → B) → (N × B → L) → ℝ) :
    (avg fun f => avg fun o => test (u + f) (Oracle.read (branch x W f) o)) =
      avg fun a => avg fun pairs => test a pairs := by
  have h (f : N → B) := Oracle.fresh (branch_inj x W f) (test (u+f))
  simp_rw [h]
  exact avg_perm (Equiv.addLeft u) (fun a => avg fun pairs => test a pairs)
end Delivery
end Check
end RandomOT
end
end

/-! ## SenderView -/
section
/-! Sender's packet transcript after the inaccessible expansions have
    been replaced by private tapes. The challenge may be any function
    of its entire view so far. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Check

structure Sender (K C F N P V : Type) [Field F] (d : ℕ) where
  x : Secret K
  ζ : F → B
  known : F → Vec C F
  encode : (N → B) → Data C F d
  bit : N → Data C F d →+ B
  pad : Block C F d → P
  source : P → K → Block C F d
  completed : P → K → Block C F d
  challenge : P → (F → Vec C F) → Data C F d
  flip : P → (F → Vec C F) → N → B
  observe : P → (F → Vec C F) → Answer K F → Output K N V → (N → B) → (N × B → V) → Prop

namespace Sender
variable {K C F N P V : Type} [Field F] {d : ℕ} (A : Sender K C F N P V d)

def streams (v : F → Vec C F) (i : F) (b : B) :=
  if b = A.ζ i then A.known i else v i

def offset (U : Block C F d) (i : F) := A.known i + evaluate U i

lemma stream_packet (v : F → Vec C F) (U : Block C F d) :
    packets U (A.streams v) = v + A.offset U := by
  funext i
  rcases bcases (A.ζ i) with e|e
  · simp [packets,streams,e,offset,add_comm (A.known i) (v i),add_assoc]
  · simp [packets,streams,e,offset,add_assoc]

def address (c : P) (D : F → Vec C F) :=
  branch A.x (fun j k => A.bit j (A.completed c k).1) (A.flip c D)

lemma injective (c : P) (D : F → Vec C F) : Function.Injective (A.address c D) :=
  branch_inj _ _ _

variable [Fintype C]

def reconstruct (c : P) (D : F → Vec C F) (Z : F[X]) : Answer K F :=
  let p := A.challenge c D
  ⟨True,Z,fun k => project p (A.completed c k) - times (A.x k) Z,
    fun i b => if b = A.ζ i then scalar p i (A.known i)
      else eval i Z - scalar p i (D i) - scalar p i (A.known i)⟩

variable [CharP F 2]
lemma reconstruct_opening (v : F → Vec C F) (U : Block C F d) (p : Data C F d)
    (i : F) (b : B) :
    scalar p i (A.streams v i b) =
      if b = A.ζ i then scalar p i (A.known i)
      else eval i (project p U) - scalar p i (packets U (A.streams v) i) -
        scalar p i (A.known i) := by
  by_cases h : b = A.ζ i
  · simp [streams,h]
  · rw [ite_eq_right h,A.stream_packet,Pi.add_apply,offset,scalar_add,scalar_add,projected_value]
    rw [streams,ite_eq_right h]
    have he := CharTwo.add_self_eq_zero (scalar p i (v i))
    have hk := CharTwo.add_self_eq_zero (scalar p i (A.known i))
    linear_combination he + hk

variable [AddCommGroup P]

def Correlated := ∀ z U k, A.completed (z + A.pad U) k = A.source z k + times (A.x k) U

theorem transcript (h : A.Correlated) (z : P) (v : F → Vec C F) (U : Block C F d) :
    let c := z + A.pad U
    let D := packets U (A.streams v)
    let p := A.challenge c D
    honestAnswer U (A.source z) (A.streams v) p = A.reconstruct c D (project p U) := by
  intro c D p
  have hw (k : K) : project p (A.source z k) = project p (A.completed c k) -
      times (A.x k) (project p U) := by
    rw [show c = z + A.pad U from rfl,h,project_add,project_times,add_sub_cancel_right]
  unfold honestAnswer reconstruct
  exact congrArg₂ (fun a b => Answer.mk True (project p U) a b) (funext hw)
    (funext fun i => funext fun b => A.reconstruct_opening v U p i b)

end Sender
end RandomOT.Check
end
end

/-! ## Sender -/
section
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Check.Sender

variable {K C F N P V : Type} [Field F] [AddCommGroup P] {d : ℕ}
  (A : Sender K C F N P V d) [Fintype C] [Fintype F]
  [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
  [Fintype V] [Nonempty V] [Fintype P]

abbrev Tx (C F P : Type) := P × (F → Vec C F)

def actual (a : N → B) (m : Code F d × Code F d) (t : Tx C F P) :=
  let U : Block C F d := (A.encode a,m)
  let c := t.1 + A.pad U
  let D := packets U (A.streams t.2)
  let r := honestAnswer U (A.source t.1) (A.streams t.2) (A.challenge c D)
  prob fun o => A.observe c D r o (a + A.flip c D) (Oracle.read (A.address c D) o)

def exposed (t : Tx C F P) (a : N → B) (Z : F[X]) :=
  prob fun o => A.observe t.1 t.2 (A.reconstruct t.1 t.2 Z) o a
    (Oracle.read (A.address t.1 t.2) o)

def programmed (t : Tx C F P) (a : N → B) (Z : Code F (d+d)) :=
  avg fun o => prob fun pairs => A.observe t.1 t.2 (A.reconstruct t.1 t.2 Z.val)
    (Oracle.put (A.address t.1 t.2) pairs o) a pairs

def real := avg fun a => avg fun m => avg (A.actual a m)

def simulated := avg fun t => avg fun a => avg (A.programmed t a)

omit [AddCommGroup P] [Fintype F] [Fintype P] in
lemma program_exact (t : Tx C F P) (a : N → B) (Z : Code F (d+d)) :
    A.programmed t a Z = A.exposed t a Z.val :=
  Oracle.program (A.injective _ _) (fun o pairs =>
    win (A.observe t.1 t.2 (A.reconstruct t.1 t.2 Z.val) o a pairs))

variable [CharP F 2]

omit [Nonempty V] in
lemma packet_shift (h : A.Correlated) (a : N → B) (m : Code F d × Code F d) :
    avg (A.actual a m) =
      avg fun t : Tx C F P => A.exposed t (a + A.flip t.1 t.2)
        (project (A.challenge t.1 t.2) (A.encode a,m)) := by
  let U : Block C F d := (A.encode a,m)
  rw [← avg_shift (A.pad U,A.offset U) (fun t : Tx C F P =>
    A.exposed t (a + A.flip t.1 t.2) (project (A.challenge t.1 t.2) (A.encode a,m)))]
  refine avg_congr fun t => ?_
  have hr := A.transcript h t.1 t.2 U
  dsimp only at hr
  unfold actual exposed
  dsimp only
  rw [hr,A.stream_packet]
  rfl

omit [CharP F 2] [AddCommGroup P] [Fintype P] in
lemma mask_shift (t : Tx C F P) (a : N → B) :
    (avg fun m => A.exposed t (a + A.flip t.1 t.2)
      (project (A.challenge t.1 t.2) (A.encode a,m))) =
    avg (A.programmed t (a + A.flip t.1 t.2)) := by
  rw [mask_uniform]
  exact avg_congr fun _ => (A.program_exact _ _ _).symm

theorem security (h : A.Correlated) : A.real = A.simulated := by
  unfold real simulated
  simp_rw [A.packet_shift h]
  have hc (a : N → B) :
      (avg fun m => avg fun t : Tx C F P =>
        A.exposed t (a + A.flip t.1 t.2) (project (A.challenge t.1 t.2) (A.encode a,m))) =
      avg fun t : Tx C F P => avg (A.programmed t (a + A.flip t.1 t.2)) := by
    rw [avg_comm]
    exact avg_congr fun t => A.mask_shift t a
  simp_rw [hc]
  rw [avg_comm]
  exact avg_congr fun t => avg_shift (A.flip t.1 t.2) (fun a => avg (A.programmed t a))

end RandomOT.Check.Sender
end
end

/-! ## Batch -/
section
/-! Reuse one packed set of choice blocks across every secret chunk. -/
noncomputable section
namespace RandomOT
namespace Batch
open Check

variable {I A J W C F H R N V : Type} [Field F] {d : ℕ}
  [Fintype I] [Fintype A] [Fintype J] [Fintype W]
  [DecidableEq A] [DecidableEq J] [DecidableEq W]
  (D : Frame I A J W)
  (pack : ((R × A) → B) ≃+ Block C F d)
  (x : Secret (H × J))
  (r : R → H → I → (W → B) → B)

abbrev Packet (R H I : Type) := R → H → I → B

def label (h : H) (i : I) := mat (D.p i) (fun j => x (h,j))

def bits (z : Packet R H I) (b : R) (h : H) (i : I) (y : W → B) :=
  if y = label D x h i then z b h i else r b h i y

def pad (U : Block C F d) : Packet R H I :=
  fun b h i => (∑ y ∈ Finset.univ.erase (label D x h i), r b h i y) +
    mat D.g (fun a => pack.symm U (b,a)) i

def source (z : Packet R H I) (k : H × J) :=
  pack (fun w => D.table (bits D x r z w.1 k.1) w.2 k.2)

def completed (c : Packet R H I) (k : H × J) :=
  pack (fun w => D.table
    (fun i => complete (r w.1 k.1 i) (label D x k.1 i) (c w.1 k.1 i)) w.2 k.2)

omit [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq J] in
lemma sum_except (z : Packet R H I) (b : R) (h : H) (i : I) :
    (∑ y ∈ Finset.univ.erase (label D x h i), bits D x r z b h i y) =
    ∑ y ∈ Finset.univ.erase (label D x h i), r b h i y :=
  Finset.sum_congr rfl fun _ hy => ite_eq_right (Finset.mem_erase.mp hy).1

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
lemma packet (z : Packet R H I) (U : Block C F d) (b : R) (h : H) (i : I) :
    (z + pad D pack x r U) b h i =
      D.packet (fun a => pack.symm U (b,a)) (bits D x r z b h) i := by
  rw [Frame.packet,← Finset.add_sum_erase _ _ (Finset.mem_univ (label D x h i)),
    sum_except]
  simp only [bits,ite_true,Pi.add_apply,pad,add_assoc]

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
lemma assembled (z : Packet R H I) (U : Block C F d) (b : R) (h : H) :
    (fun i => complete (r b h i) (label D x h i) ((z + pad D pack x r U) b h i)) =
    D.fill (fun a => pack.symm U (b,a)) (fun j => x (h,j)) (bits D x r z b h) := by
  funext i y
  rw [packet]
  change complete _ (label D x h i) _ y =
    complete (bits D x r z b h i) (label D x h i) _ y
  rw [complete,complete,sum_except]
  split
  · rfl
  · rename_i hn; simp [bits,hn]

theorem correlation (hD : D.Valid) (z : Packet R H I) (U : Block C F d) (k : H × J) :
    completed D pack x r (z + pad D pack x r U) k =
    source D pack x r z k + times (x k) U := by
  unfold completed source
  have hg : times (x k) U = pack (fun w => pack.symm U w * x k) := by
    rcases bcases (x k) with e|e <;> simp [times,e]
    exact (map_zero pack).symm
  rw [hg,← map_add]
  refine congrArg pack (funext fun w => ?_)
  rw [assembled,D.correlation hD]
  rfl

/-- The packet construction discharges the correlation condition of the
    sender simulation independently of the continuation. -/
def sender (T : Sender (H × J) C F N (Packet R H I) V d) :=
  { T with
    x := x
    pad := pad D pack x r
    source := source D pack x r
    completed := completed D pack x r }

theorem sender_correlated (hD : D.Valid) (T : Sender (H × J) C F N (Packet R H I) V d) :
    (sender D pack x r T).Correlated := correlation D pack x r hD

end Batch
end RandomOT
end
end

/-! ## CostError -/
section
namespace RandomOT.Cost

/-! Security loss in a finite experiment. The scale is λ = 4s.
C counts the constant in the oracle collision and guessing estimate. -/
noncomputable def loss (C P Q : ℝ) (s K r d : ℕ) : ℝ :=
  C * (P+Q)^2 / 2^(8*s) + Q / 2^K + 1 / 2^(r/8) +
  (2^K)^2 * (1 / (r:ℝ)^d + 2^r * (1 / (r:ℝ)^(r/8)))

lemma pow_mono {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

lemma large {r d : ℕ} (hr : 65536 ≤ r) (h : 2*r ≤ 16*d) :
    (2:ℝ)^(2*r) ≤ (r:ℝ)^d := by
  have hc : (2:ℝ)^16 ≤ (r:ℝ) := by norm_num; exact_mod_cast hr
  exact (pow_mono h).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hc _)

theorem error_bound {C P Q : ℝ} {s K r d : ℕ}
    (hc : 0 ≤ C) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hP : P ≤ 2^s) (hQ : Q ≤ 2^s)
    (hk : 8*s ≤ K) (hK : K ≤ 12*s) (hr : 65536 ≤ r) (hrs : 512*s ≤ r)
    (he : 8 ∣ r) (hd : r/8 ≤ d) :
    loss C P Q s K r d ≤ (4*C + 4) / 2^(6*s) := by
  have h8 := Nat.mul_div_cancel' he
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h1 : C * (P+Q)^2 / 2^(8*s) ≤ 4*C / 2^(6*s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * (2^s+2^s)^2 * 2^(6*s) := by gcongr
      _ = _ := by
        rw [show 8*s = s*2+6*s by omega,pow_add,pow_mul]
        ring
  have h2 : Q / 2^K ≤ (1:ℝ) / 2^(6*s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hQ (by positivity : (0:ℝ) ≤ 2^(6*s))).trans
      (by rw [← pow_add]; exact pow_mono (by omega))
  have h3 : (1:ℝ)/2^(r/8) ≤ 1/2^(6*s) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_mono (by omega))
  have h4 : (2^K:ℝ)^2 * (1 / (r:ℝ)^d) ≤ 1/2^(6*s) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul,
      ← pow_mul,← pow_add]
    exact (pow_mono (show K*2+6*s ≤ 2*r by omega)).trans (large hr (by omega))
  have h5 : (2^K:ℝ)^2 * (2^r * (1 / (r:ℝ)^(r/8))) ≤ 1/2^(6*s) := by
    rw [← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul,
      ← pow_mul,← pow_add,← pow_add]
    exact (pow_mono (show K*2+r+6*s ≤ 2*r by omega)).trans (large hr (by omega))
  unfold loss
  rw [mul_add (((2:ℝ)^K)^2)]
  convert add_le_add (add_le_add (add_le_add h1 h2) h3) (add_le_add h4 h5) using 1
  ring
end RandomOT.Cost
end

/-! ## CostSchedule -/
section
namespace RandomOT.Cost

/-! k is the binary logarithm of the security parameter. -/
def depth (k : ℕ) := Nat.log 7 k
def level (k : ℕ) := 2^k
def fieldSize (k : ℕ) := 128 * level k
def copies (k : ℕ) := 2 * level k / 8^depth k + 1
def secret (k : ℕ) := copies k * 8^depth k
def degree (k : ℕ) := (16 * level k / 84^depth k + 1) * 84^depth k
def columns (k N : ℕ) := N / (degree k * (k+7)) + 1
def volume (k N : ℕ) := degree k * (k+7) * (columns k N+2)

lemma cube {k : ℕ} (h : 16 ≤ k) : k^3 ≤ level k := by
  unfold level
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    have h1 : (k+1)^3 * 16^3 ≤ k^3 * 17^3 := by
      rw [← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    omega

theorem logs {k : ℕ} (h : 16 ≤ k) :
    7^depth k ≤ k ∧ k < 7^depth k * 7 ∧ 8^depth k ≤ level k ∧
    84^depth k ≤ level k ∧ 92^depth k ≤ level k ∧ 2^(7^depth k) ≤ level k := by
  have ht : 7^depth k ≤ k := Nat.pow_log_le_self _ (by omega)
  have hu : k < 7^depth k * 7 := by
    simpa only [depth,pow_succ] using Nat.lt_pow_succ_log_self (b:=7) (by decide) k
  have hx : (7^3)^depth k ≤ level k := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left ht 3).trans (cube h)
  exact ⟨ht,hu,(Nat.pow_le_pow_left (by decide : 8 ≤ 7^3) _).trans hx,
    (Nat.pow_le_pow_left (by decide : 84 ≤ 7^3) _).trans hx,
    (Nat.pow_le_pow_left (by decide : 92 ≤ 7^3) _).trans hx,
    Nat.pow_le_pow_right (by decide) ht⟩

lemma round {a b : ℕ} (hb : 0 < b) : a ≤ (a/b+1)*b ∧ (a/b+1)*b ≤ a+b := by
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a hb
  rw [add_mul,one_mul,mul_comm (a/b)]
  omega

theorem parameters {k : ℕ} (h : 16 ≤ k) :
    2*level k ≤ secret k ∧ secret k ≤ 3*level k ∧
    fieldSize k / 8 ≤ degree k ∧ degree k ≤ fieldSize k / 4 ∧
    84^depth k ∣ degree k ∧ fieldSize k = 2^(k+7) ∧
    65536 ≤ fieldSize k ∧ 8 ∣ fieldSize k ∧ 4 * (level k / 4) = level k := by
  have hl : 65536 ≤ level k := Nat.pow_le_pow_right (n:=2) (by decide) h
  have hu : 4 * (level k / 4) = level k := Nat.mul_div_cancel' (by
    exact pow_dvd_pow 2 (show 2 ≤ k by omega))
  obtain ⟨_,_,hL,hn,_⟩ := logs h
  obtain ⟨ha,hb⟩ := round (a:=2 * level k) (show 0 < 8^depth k by positivity)
  obtain ⟨hc,hd⟩ := round (a:=16 * level k) (show 0 < 84^depth k by positivity)
  have hr : fieldSize k = 2^(k+7) := by unfold fieldSize level; rw [pow_add,mul_comm]; rfl
  refine ⟨ha,?_,?_,?_,dvd_mul_left _ _,hr,?_,?_,hu⟩ <;>
    simp only [secret,copies,degree,fieldSize] <;> omega

theorem padding {k N : ℕ} (h : 16 ≤ k) :
    N ≤ volume k N ∧ volume k N ≤ N + 192 * level k * k ∧
    84^depth k ∣ volume k N := by
  have hd : 0 < degree k := by unfold degree; positivity
  have hv : degree k * (k+7) ≤ 64 * level k * k := by
    have hg := (parameters h).2.2.2.1
    unfold fieldSize at hg
    calc
      _ ≤ (32 * level k)*(2*k) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  obtain ⟨hl,hu⟩ := round (a:=N) (show 0 < degree k * (k+7) by positivity)
  rw [mul_assoc 64] at hv
  refine ⟨?_,?_,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (parameters h).2.2.2.2.1 _) _⟩ <;>
    unfold volume columns <;> rw [mul_add,mul_comm _ (N / _ + 1)] <;> first | (rw [mul_assoc 192]; omega) | omega

theorem schedule_error {C P Q : ℝ} {k : ℕ} (h : 16 ≤ k)
    (hc : 0 ≤ C) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hP : P ≤ 2^(level k / 4)) (hQ : Q ≤ 2^(level k / 4)) :
    loss C P Q (level k / 4) (secret k) (fieldSize k) (degree k) ≤
      (4*C+4)/2^(6*(level k/4)) := by
  obtain ⟨a,b,c,_,_,_,d,e,f⟩ := parameters h
  apply error_bound hc hp hq hP hQ (by omega) (by omega) d _ e c
  unfold fieldSize
  omega
end RandomOT.Cost
end

/-! ## Packing -/
section
/-! A binary basis and explicit reindexing of all padded rows. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RandomOT.Layout
open Check Cost

abbrev GF (s : ℕ) := GaloisField 2 s
abbrev Index (s d : ℕ) := Fin d × Fin s
abbrev All (C : Type) := C ⊕ Bool

def fieldBasis {s : ℕ} (hs : s ≠ 0) : GF s ≃+ (Fin s → B) :=
  (Module.finBasisOfFinrankEq B (GF s) (GaloisField.finrank 2 hs)).equivFun.toAddEquiv

def codeBits {s : ℕ} (hs : s ≠ 0) (d : ℕ) : Code (GF s) d ≃+ (Index s d → B) :=
  ((degreeLTEquiv (GF s) d).toAddEquiv.trans (AddEquiv.arrowCongr (Equiv.refl _) (fieldBasis hs))).trans
    (AddEquiv.curry _ _ _).symm

def dataBits {s : ℕ} (hs : s ≠ 0) (d : ℕ) (C : Type) :
    Data C (GF s) d ≃+ (C × Index s d → B) :=
  (AddEquiv.arrowCongr (Equiv.refl _) (codeBits hs d)).trans (AddEquiv.curry _ _ _).symm

def merge {R C : Type} [Add R] : Vec C R ≃+ (All C → R) where
  toFun u j := match j with
    | .inl c => u.1 c
    | .inr false => u.2.1
    | .inr true => u.2.2
  invFun f := (fun c => f (.inl c),f (.inr false),f (.inr true))
  left_inv u := rfl
  right_inv f := by funext j; cases j with
    | inl => rfl
    | inr b => cases b <;> rfl
  map_add' u v := by funext j; cases j with
    | inl => rfl
    | inr b => cases b <;> rfl

def blockBits {s : ℕ} (hs : s ≠ 0) (d : ℕ) (C : Type) :
    Block C (GF s) d ≃+ (All C × Index s d → B) :=
  merge.trans (dataBits hs d (All C))

abbrev Column (k N : ℕ) := Fin (columns k N)
abbrev Rows (k : ℕ) := Fin (depth k) → Base.A
abbrev Blocks (k N : ℕ) := Fin (volume k N / 84^depth k)
abbrev PackedIndex (k N : ℕ) := Column k N × Index (k+7) (degree k)

theorem enough (k N : ℕ) : N ≤ Fintype.card (PackedIndex k N) := by
  simp only [PackedIndex,Column,Index,Fintype.card_prod,Fintype.card_fin]
  exact (round (a:=N) (show 0 < degree k*(k+7) by unfold Cost.degree; positivity)).1

def rowMap (k N : ℕ) : Fin N ↪ PackedIndex k N :=
  (Fin.castLEEmb (enough k N)).trans (Fintype.equivFin _).symm.toEmbedding

def encode (k N : ℕ) (a : Fin N → B) : Data (Column k N) (GF (k+7)) (degree k) :=
  (dataBits (by omega) _ _).symm (Oracle.put (rowMap k N) a 0)

def bit (k N : ℕ) (j : Fin N) :
    Data (Column k N) (GF (k+7)) (degree k) →+ B where
  toFun u := dataBits (by omega) _ _ u (rowMap k N j)
  map_zero' := by simp
  map_add' x y := by simp

theorem bit_encode (k N : ℕ) (a : Fin N → B) (j : Fin N) :
    bit k N j (encode k N a) = a j := by
  unfold encode
  change dataBits (s := k+7) (by omega) _ _ _ _ = _
  rw [AddEquiv.apply_symm_apply,Oracle.put_at (rowMap k N).injective]

theorem rows_count {k : ℕ} (hk : 16 ≤ k) (N : ℕ) :
    Fintype.card (Blocks k N × Rows k) =
    Fintype.card (All (Column k N) × Index (k+7) (degree k)) := by
  have h := (Base.dimensions (depth k)).2.1
  simp only [Fintype.card_prod,Blocks,Rows,h,Fintype.card_fin,All,Fintype.card_sum,
    Fintype.card_bool,Column,Index]
  rw [Nat.div_mul_cancel (padding hk).2.2,volume,mul_comm]

def pack {k : ℕ} (hk : 16 ≤ k) (N : ℕ) :
    ((Blocks k N × Rows k) → B) ≃+ Block (Column k N) (GF (k+7)) (degree k) :=
  (AddEquiv.arrowCongr (Fintype.equivOfCardEq (rows_count hk N)) (AddEquiv.refl _)).trans
    (blockBits (by omega) _ _).symm

end RandomOT.Layout
end
end

/-! ## CostRate -/
section
namespace RandomOT.Cost
noncomputable section

def gain : ℝ := Real.logb 7 (24/23)
def exponent : ℝ := 1 + gain
def mainRatio (k : ℕ) : ℝ := (92 / (84*8) : ℝ)^depth k
def setupRatio (k : ℕ) : ℝ := (92 * 7 / 8 : ℝ)^depth k

theorem gain_range : 0 < gain ∧ gain < 1 := by
  refine ⟨Real.logb_pos (by norm_num) (by norm_num),?_⟩
  unfold gain
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

theorem exponent_range : 1 < exponent ∧ exponent < 2 := by
  unfold exponent
  constructor <;> linarith [gain_range.1,gain_range.2]

theorem main_rate {k : ℕ} (hk : 16 ≤ k) :
    mainRatio k * ((k:ℝ)^exponent) ≤ 168/23 := by
  have h1 : (k:ℝ) ≤ 7^(depth k)*7 := by exact_mod_cast (logs hk).2.1.le
  have hr : (7:ℝ)^exponent = 168/23 := by
    rw [exponent,gain,Real.rpow_add (by norm_num),Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h1 (by linarith [exponent_range.1]))
    (by unfold mainRatio; positivity))
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num),
    mul_comm (↑(depth k)) exponent,Real.rpow_mul_natCast (by norm_num),hr,← mul_assoc,
    mainRatio,← mul_pow]
  norm_num

theorem setup_rate {k : ℕ} (hk : 16 ≤ k) :
    setupRatio k ≤ (k:ℝ)^(5/2:ℝ) := by
  have hu : (7:ℝ)^depth k ≤ k := by exact_mod_cast (logs hk).1
  have hb : (92 * 7 / 8 : ℝ) ≤ (7:ℝ)^(5/2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  apply le_trans (pow_le_pow_left₀ (by positivity) hb (depth k))
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (5/2:ℝ),Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) hu (by norm_num)

theorem setup_dominates {k : ℕ} (hk : 16 ≤ k) :
    (k:ℝ) ≤ (k:ℝ)^(5/2:ℝ) := by
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast (show 1 ≤ k by omega)) (by norm_num)

theorem rate_dominates {k : ℕ} (hk : 16 ≤ k) : (k:ℝ)^exponent ≤ level k := by
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  apply le_trans (Real.rpow_le_rpow_of_exponent_le h1
    (show exponent ≤ ((3:ℕ):ℝ) by norm_num; linarith [exponent_range.2]))
  rw [Real.rpow_natCast]
  exact_mod_cast cube hk

theorem correction_factor {k : ℕ} (hk : 16 ≤ k) :
    (copies k:ℝ) * 92^depth k / 84^depth k ≤ 3 * level k * mainRatio k := by
  have hu : (copies k:ℝ) * 8^depth k ≤ 3 * level k := by
    exact_mod_cast (show copies k * 8^depth k ≤ 3 * level k from (parameters hk).2.1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by unfold mainRatio; positivity))
  unfold mainRatio
  rw [div_pow,mul_pow]
  exact le_of_eq (by field_simp)

theorem tree_factor {k : ℕ} (hk : 16 ≤ k) :
    (copies k:ℝ) * 92^depth k * 7^depth k ≤ 3 * level k * setupRatio k := by
  have hu : (copies k:ℝ) * 8^depth k ≤ 3 * level k := by
    exact_mod_cast (show copies k * 8^depth k ≤ 3 * level k from (parameters hk).2.1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by unfold setupRatio; positivity))
  unfold setupRatio
  rw [div_pow,mul_pow]
  exact le_of_eq (by field_simp)
end
end RandomOT.Cost
end

/-! ## CostTraffic -/
section
namespace RandomOT.Cost
noncomputable section

/-! Message ledger. The setup envelope reserves 32 blocks per label bit.
The base service is charged for both supplied strings and a selected copy.
The last bit records the decision. -/
def extras (k N : ℕ) : ℕ :=
  let a := level k
  let r := fieldSize k
  let d := degree k
  let b := k + 7
  let c := columns k N
  let K := secret k
  3 * (2*a) * (K+r) + r*b*(c+2) + d*b*c + 6*a + N +
    2*d*b*(1+K) + 2*r*b + 1

def budget (k N : ℕ) : ℝ :=
  volume k N * ((copies k : ℝ) * 92^depth k / 84^depth k) +
  64 * (level k:ℝ) * ((copies k : ℝ) * 92^depth k * 7^depth k) + extras k N

lemma small_terms {k N : ℕ} (hk : 16 ≤ k) :
    extras k N ≤ 10*N + 4000*level k^2*k := by
  let a := level k
  let r := fieldSize k
  let d := degree k
  let b := k + 7
  let c := columns k N
  let K := secret k
  have ha : 1 ≤ a := by unfold a level; exact Nat.one_le_pow _ _ (by decide)
  have hk1 : 1 ≤ k := by omega
  have hb : b ≤ 2*k := by unfold b; omega
  have hr : r = 128*a := rfl
  obtain ⟨_,hK,hl,hu,_⟩ := parameters hk
  change K ≤ 3*a at hK
  change r/8 ≤ d at hl
  change d ≤ r/4 at hu
  have hv : d*b*(c+2) ≤ N+192*a*k := (padding hk).2.1
  have hu1 : 3 * (2*a) * (K+r) ≤ 786*a^2*k := by
    calc
      _ ≤ 3 * (2*a) * (3*a + 128*a) * k :=
        le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hK hr.le)) (Nat.le_mul_of_pos_right _ hk1)
      _ = _ := by ring
  have hu2 : r*b*(c+2) ≤ 8*(N+192*a*k) := by
    calc
      _ ≤ (8*d)*b*(c+2) := by gcongr; omega
      _ = 8*(d*b*(c+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  have hu3 : d*b*c ≤ N+192*a*k :=
    le_trans (Nat.mul_le_mul_left _ (by omega : c ≤ c+2)) hv
  have hu4 : 2*d*b*(1+K) ≤ 512*a^2*k := by
    calc
      _ ≤ 2*(32*a)*(2*k)*(4*a) := by gcongr <;> omega
      _ = _ := by ring
  have hu5 : 2*r*b ≤ 512*a*k := by
    calc
      _ ≤ 2*(128*a)*(2*k) := by gcongr; exact hr.le
      _ = _ := by ring
  have hc : a*k ≤ a^2*k := Nat.mul_le_mul_right _ (by nlinarith)
  have hd := Nat.le_mul_of_pos_right a hk1
  change 3*(2*a)*(K+r) + r*b*(c+2) + d*b*c + 6*a + N + 2*d*b*(1+K) + 2*r*b + 1 ≤
    10*N + 4000*a^2*k
  linarith

lemma main_le_one (k : ℕ) : mainRatio k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 92/(84*8)) (by norm_num)

theorem traffic {k N : ℕ} (hk : 16 ≤ k) :
    budget k N ≤
    32 * ((N:ℝ)*level k / (k:ℝ)^exponent) + 5000 * (level k:ℝ)^2 * (k:ℝ)^(5/2:ℝ) := by
  let a := (level k : ℝ)
  let b := (k : ℝ)^exponent
  let s := (k : ℝ)^(5/2:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : 0 < b := by unfold b; positivity
  have hv : (volume k N : ℝ) ≤ (N:ℝ)+192*a*k := by unfold a; exact_mod_cast (padding (N:=N) hk).2.1
  have he : (extras k N : ℝ) ≤ 10*(N:ℝ)+4000*a^2*k := by
    unfold a; exact_mod_cast (small_terms (N:=N) hk)
  have hN : (N:ℝ) ≤ N*a/b := (le_div_iff₀ hb).mpr
    (mul_le_mul_of_nonneg_left (rate_dominates hk) (by positivity))
  have hR : (N:ℝ)*a*mainRatio k ≤ (168/23)*(N*a/b) := by
    rw [← mul_div_assoc,le_div_iff₀ hb]
    calc
      _ = N*a*(mainRatio k*b) := by ring
      _ ≤ N*a*(168/23) := mul_le_mul_of_nonneg_left (main_rate hk) (by positivity)
      _ = _ := by ring
  have hS : a^2 * k ≤ a^2 * s := mul_le_mul_of_nonneg_left (setup_dominates hk) (by positivity)
  have hU : a^2 * setupRatio k ≤ a^2*s :=
    mul_le_mul_of_nonneg_left (setup_rate hk) (by positivity)
  have hV : a^2 * k * mainRatio k ≤ a^2*k :=
    mul_le_of_le_one_right (by positivity) (main_le_one _)
  apply le_trans (b := ((N:ℝ)+192*a*k) * (3*a*mainRatio k) +
    64*a*(3*a*setupRatio k) + (10*N+4000*a^2*k))
  · unfold budget
    exact add_le_add (add_le_add (mul_le_mul hv (correction_factor hk) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (tree_factor hk) (by positivity))) he
  change _ ≤ 32*((N:ℝ)*a/b) + 5000*a^2*s
  have hs : 0 ≤ s := by unfold s; positivity
  have hnn : 0 ≤ (N:ℝ)*a/b := by positivity
  have ha2 : 0 ≤ a^2*s := by positivity
  linarith
end
end RandomOT.Cost
end

/-! ## Circuit -/
section
/-! Evaluation of the stacked label transform by applying one factor at
    a time. Every batch of subcircuits is shared by the next layer. -/
noncomputable section
namespace RandomOT.Base

abbrev Tuple (t : ℕ) (Y : Type) := Fin t → Y

def cons {Y : Type} {n : ℕ} (a : Y) (u : Tuple n Y) : Tuple (n+1) Y :=
  Fin.cons (α := fun _ => Y) a u

def tail {Y : Type} {n : ℕ} (u : Tuple (n+1) Y) : Tuple n Y := fun i => u i.succ

def run : (t : ℕ) → (Tuple t J → B) → Tuple t I → Tuple t W → B
  | 0, x, _, _ => x (fun _ => 0)
  | t+1, x, i, w =>
    ∑ j : J, gadget.p (i 0) (w 0) j *
      run t (fun v => x (cons j v)) (tail i) (tail w)

theorem run_labels (t : ℕ) (x : Tuple t J → B) (i : Tuple t I) (w : Tuple t W) :
    run t x i w = mat ((tensor t).p i) x w := by
  induction t with
  | zero =>
    rw [run,mat,Fintype.sum_unique]
    simp [tensor,Frame.power]
    congr
    exact Subsingleton.elim _ _
  | succ t ih =>
    rw [run,mat,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => J)),
      Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun j => ?_
    rw [ih,mat,Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun v => ?_
    simp only [tensor,Frame.power,Fin.consEquiv_apply,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ,tail,cons,mul_assoc]

lemma gate_inputs (i : I) (w : W) (x : J → B) :
    (∑ j, gadget.p i w j * x j) =
    ∑ j ∈ Finset.univ.filter (fun j => gadget.p i w j = 1), x j := by
  rw [Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun j => ?_
  rcases bcases (gadget.p i w j) with e|e <;> simp [e]

theorem layer_size (t : ℕ) : Fintype.card (Tuple t I × Tuple t W) = 644^t := by
  rw [Fintype.card_prod,(dimensions t).1,(dimensions t).2.2.2,← mul_pow]
  rfl

/-- Each gate transmits one block per input plus a single header. -/
def keyBlocks : ℕ → ℕ
  | 0 => 0
  | t+1 => Fintype.card J * keyBlocks t +
      (Fintype.card J + 1) * Fintype.card (Tuple (t+1) I × Tuple (t+1) W)

theorem layer_bound (t : ℕ) : keyBlocks t ≤ 10 * 644^t := by
  induction t with
  | zero => simp [keyBlocks]
  | succ t ih =>
    rw [keyBlocks,layer_size,pow_succ]
    have h : Fintype.card J = 8 := Fintype.card_fin _
    rw [h]
    omega

theorem setup_bound (t : ℕ) : keyBlocks t +
    2 * Fintype.card (Tuple t I × Tuple t W) ≤ 32 * 92^t * 7^t := by
  rw [layer_size,mul_assoc 32,← mul_pow]
  have h := layer_bound t
  change keyBlocks t + 2 * 644^t ≤ 32 * 644^t
  omega

end RandomOT.Base
end
end

/-! ## Commitment -/
section
/-! Adaptive extraction of a one-block hash commitment. Charge a collision
to the later of two first queries. Charge opening without a query to an
extra final read. The decision to make the first read at a is independent
of the value in cell a. -/
noncomputable section
open scoped Classical
namespace RandomOT.Commit
open Probe
variable {H X : Type}

def prior (o : H → H) (a : H) : Probe H H X → Finset H
  | .ret _ => ∅
  | .ask b t => if b = a then ∅ else insert (o b) (prior o a (t (o b)))

lemma prior_sub (o : H → H) (a : H) (p : Probe H H X) :
    prior o a p ⊆ (queries o p).image o := by
  induction p with
  | ret => simp [prior]
  | ask b t ih =>
    rw [queries,Finset.image_insert,prior]
    split
    · exact Finset.empty_subset _
    · exact Finset.insert_subset_insert _ (ih _)

lemma stable {a : H} {o u : H → H} (h : ∀ b, b ≠ a → u b = o b) (p : Probe H H X) :
    (a ∈ queries u p ↔ a ∈ queries o p) ∧ prior u a p = prior o a p := by
  induction p with
  | ret => simp [prior,queries]
  | ask b t ih =>
    by_cases he : b = a
    · simp [queries,prior,he]
    · simp only [queries,prior,ite_eq_right he,Finset.mem_insert,h b he,(ih (o b)).1,(ih (o b)).2]
      simp

lemma later (o : H → H) {a b : H} (hab : a ≠ b) (p : Probe H H X)
    (ha : a ∈ queries o p) (hb : b ∈ queries o p) :
    o b ∈ prior o a p ∨ o a ∈ prior o b p := by
  induction p with
  | ret => simp [queries] at ha
  | ask c t ih =>
    by_cases h : c = a
    · subst c; exact Or.inr (by simp [prior,hab])
    by_cases h' : c = b
    · subst c; exact Or.inl (by simp [prior,Ne.symm hab])
    simp only [queries,Finset.mem_insert,Ne.symm h,Ne.symm h',false_or] at ha hb
    rcases ih _ ha hb with l|r
    · exact Or.inl (by simp [prior,h,l])
    · exact Or.inr (by simp [prior,h',r])

variable (p : Probe H H (H × X)) (u : X → Probe H H H)
def opening (o : H → H) := run o (u (run o p).2)
def reads (o : H → H) := queries o p ∪ queries o (u (run o p).2)
def allReads (o : H → H) := insert (opening p u o) (reads p u o)
def targets (o : H → H) (a : H) :=
  if a ∈ queries o p then prior o a p else
    if a ∈ allReads p u o then {(run o p).1} else (∅ : Finset H)
def preimages (o : H → H) := (queries o p).filter fun b => o b = (run o p).1
def extract (o : H → H) := if h : (preimages p o).Nonempty then some h.choose else none
def bad (o : H → H) := o (opening p u o) = (run o p).1 ∧ extract p o ≠ some (opening p u o)

lemma covered (o : H → H) (h : bad p u o) : ∃ a, o a ∈ targets p u o a := by
  let a := opening p u o
  by_cases ha : a ∈ queries o p
  · have hx : (preimages p o).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,h.1⟩⟩
    have hb := Finset.mem_filter.mp hx.choose_spec
    have hn : hx.choose ≠ a := by
      intro he; apply h.2
      rw [extract,dite_eq_left hx,he]
    have he : o hx.choose = o a := hb.2.trans h.1.symm
    rcases later o hn p hb.1 ha with l|r
    · exact ⟨hx.choose,by rw [targets,ite_eq_left hb.1,he]; exact l⟩
    · exact ⟨a,by rw [targets,ite_eq_left ha,← he]; exact r⟩
  · have hi : a ∈ allReads p u o := Finset.mem_insert_self _ _
    exact ⟨a,by rw [targets,ite_eq_right ha,ite_eq_left hi]; exact Finset.mem_singleton.mpr h.1⟩

lemma stable_targets {a : H} {o v : H → H} (h : ∀ b, b ≠ a → v b = o b) :
    targets p u v a = targets p u o a := by
  obtain ⟨hq,hr⟩ := stable h p
  unfold targets
  by_cases ha : a ∈ queries o p
  · rw [ite_eq_left (hq.mpr ha),ite_eq_left ha,hr]
  have hp := Probe.local_run (o:=o) (o':=v) p fun b hb => h b (by rintro rfl; contradiction)
  rw [ite_eq_right (mt hq.mp ha),ite_eq_right ha,hp]
  have hh : a ∈ allReads p u v ↔ a ∈ allReads p u o := by
    simp only [allReads,opening,reads,hp,Finset.mem_insert,Finset.mem_union,hq,
      (stable h (u (run o p).2)).1]
    by_cases hs : a ∈ queries o (u (run o p).2)
    · simp [hs]
    · rw [Probe.local_run (o:=o) (o':=v) (u (run o p).2)
        fun b hb => h b (by rintro rfl; contradiction)]
  simp only [hh]

variable [Fintype H] [Nonempty H]

omit [Nonempty H] in
lemma count (s : Finset H) : ∑ x, win (x ∈ s) = (s.card : ℝ) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro a _ ha
    exact ite_eq_right ha)]
  exact (Finset.sum_congr rfl fun _ ha => show win _ = (1:ℝ) from ite_eq_left ha).trans
    (by simp)

theorem first_read (D : (H → H) → H → Finset H)
    (hD : ∀ a o v, (∀ b, b ≠ a → v b = o b) → D v a = D o a) (a : H) :
    avg (fun o => win (o a ∈ D o a)) =
      avg (fun o => ((D o a).card : ℝ) / Fintype.card H) := by
  let loc : Unit → H := fun _ => a
  have hi : Function.Injective loc := fun i j _ => Subsingleton.elim i j
  rw [← Oracle.overwrite hi]
  apply avg_congr
  intro o
  have hu (v : Unit → H) : D (Oracle.put loc v o) a = D o a :=
    hD a o _ fun b hb => Oracle.put_away (fun _ => Ne.symm hb) _ _
  have ha (v : Unit → H) : Oracle.put loc v o a = v () := Oracle.put_at hi _ _ ()
  simp only [hu,ha]
  let e : (Unit → H) ≃ H := ⟨fun v => v (),fun b _ => b,fun f => by funext i; cases i; rfl,fun _ => rfl⟩
  calc
    _ = avg (fun b => win (b ∈ D o a)) := by
      have he := avg_equiv e (fun b => win (b ∈ D o a))
      exact he
    _ = _ := by rw [avg,count]

theorem extraction {Q : ℕ} (hq : ∀ o, (reads p u o).card ≤ Q) :
    prob (bad p u) ≤ ((Q:ℝ)+1)^2 / Fintype.card H := by
  calc
    _ ≤ avg (fun o => ∑ a, win (o a ∈ targets p u o a)) := by
      refine avg_mono fun o => ?_
      by_cases ho : bad p u o
      · obtain ⟨a,ha⟩ := covered p u o ho
        exact (win_mono (fun _ => ha)).trans
          (Finset.single_le_sum (f:=fun b => win (o b ∈ targets p u o b))
            (fun _ _ => win_nonneg _) (Finset.mem_univ a))
      · simpa only [win,ite_eq_right ho] using
          (Finset.sum_nonneg (s:=Finset.univ) (f:=fun b => win (o b ∈ targets p u o b))
            fun _ _ => win_nonneg _)
    _ = avg (fun o => ∑ a, ((targets p u o a).card : ℝ) / Fintype.card H) := by
      rw [avg_sum,avg_sum]
      exact Finset.sum_congr rfl fun a _ =>
        first_read (targets p u) (fun _ _ _ => stable_targets p u) a
    _ ≤ _ := by
      refine avg_le fun o => ?_
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h0 : (queries o p).card ≤ Q :=
        (Finset.card_le_card (Finset.subset_union_left (s₂:=queries o (u (run o p).2)))).trans (hq o)
      have h1 : (allReads p u o).card ≤ Q+1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hq o) 1)
      let S := allReads p u o
      have h2 (a : H) : (targets p u o a).card ≤ Q+1 := by
        unfold targets
        split
        · exact (Finset.card_le_card (prior_sub _ _ _)).trans
            (Finset.card_image_le.trans (Nat.le_succ_of_le h0))
        · split <;> simp
      rw [← Finset.sum_subset (Finset.subset_univ S) (by
        intro a _ ha
        have hh : a ∉ queries o p := fun h => ha (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
        simp [targets,hh,show a ∉ allReads p u o from ha])]
      apply le_trans (b:=∑ _a ∈ S, ((Q:ℝ)+1))
      · exact Finset.sum_le_sum fun a _ => by exact_mod_cast h2 a
      rw [Finset.sum_const,nsmul_eq_mul,pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
end RandomOT.Commit
end
end

/-! ## Nonce -/
section
/-! Conditioning on an arbitrary adaptive prefix before a fresh nonce.
    A query to a nonce row can even return its entire contents. -/
noncomputable section
open scoped Classical
namespace RandomOT

lemma avg_lower {Ω : Type} [Fintype Ω] {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

lemma prob_one {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) : prob p ≤ 1 :=
  avg_le fun _ => win_le _

lemma avg_interval {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ}
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : avg f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨avg_lower fun x => (h x).1,avg_le fun x => (h x).2⟩

lemma prob_interval {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) :
    prob p ∈ Set.Icc (0:ℝ) 1 := ⟨prob_nonneg p,prob_one p⟩

namespace Oracle
variable {H V : Type} [Fintype H] [Fintype V] [Nonempty V]

theorem one_cell (h : H) (f : (H → V) → ℝ) :
    (avg fun o => avg fun v => f (Function.update o h v)) = avg f := by
  let loc : Unit → H := fun _ => h
  have hi : Function.Injective loc := fun i j _ => Subsingleton.elim i j
  rw [← overwrite hi f]
  refine avg_congr fun o => ?_
  let e : (Unit → V) ≃ V := ⟨fun a => a (),fun v _ => v,fun g => by funext i; cases i; rfl,
    fun _ => rfl⟩
  rw [← avg_equiv e (fun v => f (Function.update o h v))]
  refine avg_congr fun w => congrArg f ?_
  funext a
  by_cases ha : a = h
  · subst a
    rw [Function.update_self]
    exact (put_at hi w o ()).symm
  · rw [Function.update_of_ne ha]
    exact (put_away (a := loc) (x := a) (fun _ => Ne.symm ha) w o).symm

lemma change_bound {a b : ℝ} {p : Prop} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (he : ¬p → a = b) : |a-b| ≤ win p := by
  by_cases h : p
  · rw [show win p = 1 by simp [win,h],abs_le]
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    constructor <;> linarith
  · simp [he h,win_nonneg]

variable {X : Type} [Nonempty H] (q : Probe H V X)
  (f : X → H → (H → V) → ℝ)

def before := avg fun o => avg fun h => f (Probe.run o q) h o
def apart := avg fun o => avg fun h => avg fun v =>
  f (Probe.run o q) h (Function.update o h v)

theorem nonce {Q : ℕ} (hq : ∀ o, (Probe.queries o q).card ≤ Q)
    (hi : ∀ x h o, f x h o ∈ Set.Icc (0:ℝ) 1) :
    |before q f - apart q f| ≤ (Q:ℝ) / Fintype.card H := by
  have hr : before q f = avg fun o => avg fun h => avg fun v =>
      f (Probe.run (Function.update o h v) q) h (Function.update o h v) := by
    unfold before
    rw [avg_comm,avg_comm (fun o h => avg fun v =>
        f (Probe.run (Function.update o h v) q) h (Function.update o h v))]
    exact avg_congr fun h => (one_cell h (fun o => f (Probe.run o q) h o)).symm
  rw [hr,apart]
  refine (abs_avg_sub (h := fun o => prob fun h => h ∈ Probe.queries o q) fun o => ?_).trans ?_
  · refine abs_avg_sub fun h => change_bound (avg_interval fun _ => hi _ _ _)
      (avg_interval fun _ => hi _ _ _) fun hn => ?_
    refine avg_congr fun v => ?_
    rw [Probe.local_run (o := o) (o' := Function.update o h v) q fun b hb =>
      Function.update_of_ne (show b ≠ h from fun h' => hn (h' ▸ hb)) v o]
  · refine avg_le fun o => ?_
    rw [prob,avg,Commit.count]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hq o) (by positivity)

theorem transfer (g : X → H → (H → V) → ℝ) {Q : ℕ} {b : ℝ}
    (hq : ∀ o, (Probe.queries o q).card ≤ Q)
    (hf : ∀ x h o, f x h o ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x h o, g x h o ∈ Set.Icc (0:ℝ) 1)
    (hcore : ∀ x h o, |(avg fun v => f x h (Function.update o h v)) -
      (avg fun v => g x h (Function.update o h v))| ≤ b) :
    |before q f - before q g| ≤ 2*(Q:ℝ)/Fintype.card H + b := by
  have ha : |apart q f - apart q g| ≤ b := by
    unfold apart
    exact (abs_avg_sub fun o => abs_avg_sub fun h => hcore (Probe.run o q) h o).trans
      (avg_le fun _ => (avg_const b).le)
  have hb := nonce q f hq hf
  have hc := nonce q g hq hg
  have ht := abs_sub_le (before q f) (apart q f) (before q g)
  have hu := abs_sub_le (apart q f) (apart q g) (before q g)
  rw [abs_sub_comm (apart q g) (before q g)] at hu
  rw [mul_div_assoc]
  linarith

end Oracle
end RandomOT
end
end

/-! ## Slice -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Oracle
variable {X H D W A : Type} [Nonempty W]
  (select : X → H → D) (build : X → H → (H → D → W) → A)

/-- Hide one distinguished cell of the fresh row from the continuation.
    All other cells can be passed to it in the clear. -/
def slice (f : A → W → ℝ) (x : X) (h : H) (o : H → D → W) :=
  let d := select x h
  let blind := Function.update o h (Function.update (o h) d (Classical.arbitrary W))
  f (build x h blind) (o h d)

variable [Fintype H] [Fintype D] [Fintype W] [Nonempty H]
  (q : Probe H (D → W) X)

def staged (f : A → W → ℝ) := before q (slice select build f)

theorem slice_transfer (f g : A → W → ℝ) {Q : ℕ} {b : ℝ}
    (hq : ∀ o, (Probe.queries o q).card ≤ Q)
    (hf : ∀ a v, f a v ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ a v, g a v ∈ Set.Icc (0:ℝ) 1)
    (hcore : ∀ a, |avg (f a) - avg (g a)| ≤ b) :
    |staged select build q f - staged select build q g| ≤ 2*(Q:ℝ)/Fintype.card H + b := by
  refine transfer q _ _ hq (fun _ _ _ => hf _ _) (fun _ _ _ => hg _ _) fun x h o => ?_
  rw [← one_cell (select x h) (fun v => slice select build f x h (Function.update o h v)),
    ← one_cell (select x h) (fun v => slice select build g x h (Function.update o h v))]
  simp only [slice,Function.update_self,Function.update_idem]
  exact (abs_avg_sub fun _ => hcore _).trans (avg_const _).le

end RandomOT.Oracle
end
end

/-! ## Hit -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Check.Receiver

variable {K C F N V : Type} [Field F] [Fintype C] [Fintype F]
  {d e m Q : ℕ} (A : Receiver K C F N V d)
  {p : Data C F d} {f : N → B} {o : Output K N V} {ζ : F → B} {x : Secret K} {v : N → V}

theorem coupled (ha : A.accepts p f o ζ x) (hn : ¬A.hit e p f o ζ v x) :
    let o' := Oracle.put (A.other e f x) v o
    A.accepts p f o' ζ x ∧ A.natural e p f o' ζ x = A.hybrid e p f o ζ x v := by
  let o' := Oracle.put (A.other e f x) v o
  have he (a) (h : a ∈ A.log p f o (some (A.delivery e f x o v))) : o' a = o a :=
    Oracle.put_away (a := A.other e f x) (x := a) (fun i hi => hn ⟨ha,i,hi.symm ▸ h⟩) v o
  obtain ⟨hr,hs⟩ := A.same_result he
  have ha' : A.accepts p f o' ζ x := by rw [accepts,hr]; exact ha
  have hu : Oracle.read (A.chosen e f x) o' = Oracle.read (A.chosen e f x) o :=
    funext fun j => Oracle.put_away (fun i => A.distinct f x i j) v o
  have hv : Oracle.read (A.other e f x) o' = v := funext (Oracle.put_at (A.other_inj f x) v o)
  refine ⟨ha',?_⟩
  change A.natural e p f o' ζ x = A.hybrid e p f o ζ x v
  rw [natural,hybrid,outcome,outcome,ite_eq_left ha,ite_eq_left ha',delivery,hu,hv]
  exact hs

section Count
variable [Fintype K] [DecidableEq K] [CharP F 2]

theorem hit_bound (hq : A.Limited Q) (hme : 2*m ≤ e) (size : d + 2*e ≤ Fintype.card F)
    (good : ¬A.setup.bad m (A.answer f o) p ζ) (v : N → V) :
    prob (A.hit e p f o ζ v) ≤ (Q:ℝ) / 2^Fintype.card K := by
  by_cases hex : ∃ y, A.accepts p f o ζ y
  · obtain ⟨y,hy⟩ := hex
    let L := A.log p f o (some (A.delivery e f y o v))
    have hc (x : Secret K) (hx : A.accepts p f o ζ x) (j : N) :
        A.setup.corrected e (A.bit j) x = A.setup.corrected e (A.bit j) y :=
      Setup.common hme size good hx hy _
    have hd (x : Secret K) (hx : A.accepts p f o ζ x) :
        A.delivery e f x o v = A.delivery e f y o v := by
      have hh : A.chosen e f x = A.chosen e f y := by
        funext j
        rw [chosen,chosen,hc x hx]
      rw [delivery,delivery,hh]
    let collision : L → Secret K → Prop := fun a x =>
      a.val.2.2 = A.setup.corrected e (A.bit a.val.1) y + x
    have cover (x) (h : A.hit e p f o ζ v x) : ∃ a, collision a x := by
      obtain ⟨hx,j,hj⟩ := h
      rw [hd x hx] at hj
      refine ⟨⟨A.other e f x j,hj⟩,?_⟩
      exact congrArg (· + x) (hc x hx j)
    have hu (a : L) : prob (collision a) ≤ 1 / Fintype.card (Secret K) :=
      prob_unique fun _ _ h₁ h₂ => add_left_cancel (h₁.symm.trans h₂)
    refine (prob_union cover hu).trans ?_
    have hL : L.card ≤ Q := hq _ _ _ _
    rw [Fintype.card_coe,← mul_div_assoc,mul_one]
    have hk : (Fintype.card (Secret K) : ℝ) = 2^Fintype.card K := by simp [Secret,B,ZMod.card]
    rw [hk]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  · have hh (x) : ¬A.hit e p f o ζ v x := fun h => hex ⟨x,h.1⟩
    simp [prob,win,hh]
    positivity

end Count

end RandomOT.Check.Receiver
end
end

/-! ## Coupling -/
section
/-! Abort is compared on the original table. For delivered outcomes
    we exchange the opposite points with an independent tape. -/
noncomputable section
open scoped Classical
namespace RandomOT

lemma delivered_inequality {a a' h u w b : Prop} (abort : ¬a → h = u)
    (ok : a → ¬b → a' ∧ w = h) (test : Prop → Prop) :
    win (test h) - win (test u) ≤ win (a' ∧ test w) - win (a ∧ test u) + win b := by
  by_cases ha : a
  · simp only [ha,true_and]
    by_cases hb : b
    · rw [show win b = 1 by simp [win,hb]]
      linarith [win_le (test h),win_nonneg (a' ∧ test w)]
    · obtain ⟨ha',hw⟩ := ok ha hb
      simp [ha',hw,win_nonneg]
  · simp only [ha,abort ha,false_and,sub_self]
    have h0 : win False = 0 := by simp [win]
    rw [h0,sub_zero]
    exact add_nonneg (win_nonneg _) (win_nonneg _)

namespace Check.Receiver
variable {K C F N V : Type} [Field F] [Fintype C] [Fintype F]
  [Fintype N] [Fintype K] [Fintype V] [Nonempty V] [DecidableEq K] [DecidableEq N]
  {d e : ℕ} (A : Receiver K C F N V d)
  (p : Data C F d) (f : N → B) (ζ : F → B) (x : Secret K)

def realAt (e : ℕ) (p : Data C F d) (f : N → B) (ζ : F → B) (x : Secret K) :=
  prob fun o => A.natural e p f o ζ x

def hybridAt (e : ℕ) (p : Data C F d) (f : N → B) (ζ : F → B) (x : Secret K) :=
  avg fun o => prob fun v => A.hybrid e p f o ζ x v

def idealAt (e : ℕ) (p : Data C F d) (a : N → B) (ζ : F → B) (x : Secret K) :=
  avg fun o => avg fun u => prob fun v => A.ideal e p a o ζ x u v

def hitAt (e : ℕ) (p : Data C F d) (f : N → B) (ζ : F → B) (x : Secret K) :=
  avg fun o => prob fun v => A.hit e p f o ζ v x

theorem ideal_hybrid (e : ℕ) :
    A.idealAt e p (f + A.unpack e) ζ x = A.hybridAt e p f ζ x := by
  have hf : f + A.unpack e + A.unpack e = f := funext fun i => bcancel' _ _
  unfold idealAt ideal
  simp only [hf]
  exact Oracle.program (A.chosen_inj f x)
    (fun o u => prob fun v => A.outcome p f o ζ x (f + A.unpack e,u,v))

theorem delivered_bound (e : ℕ) (test : Prop → Prop) :
    (avg fun o => prob fun v => test (A.hybrid e p f o ζ x v)) -
      (prob fun o => test (A.natural e p f o ζ x)) ≤ A.hitAt e p f ζ x := by
  let value := fun o => win (A.accepts p f o ζ x ∧ test (A.natural e p f o ζ x))
  let diff := fun o v => value (Oracle.put (A.other e f x) v o) - value o
  have zero : avg (fun o => avg (diff o)) = 0 := by
    simp only [diff,avg_sub,avg_const]
    rw [Oracle.overwrite (A.other_inj f x),sub_self]
  have bound (o : Output K N V) (v : N → V) :
      win (test (A.hybrid e p f o ζ x v)) - win (test (A.natural e p f o ζ x)) ≤
      diff o v + win (A.hit e p f o ζ v x) := by
    apply delivered_inequality (a := A.accepts p f o ζ x) _ _ test
    · intro hn
      simp [hybrid,natural,outcome,hn]
    · exact fun ha hn => A.coupled ha hn
  have h := avg_mono (fun o => avg_mono fun v => bound o v)
  simp only [avg_sub,avg_const,avg_add] at h
  rw [zero,zero_add] at h
  exact h

theorem coupling (e : ℕ) :
    |A.realAt e p f ζ x - A.idealAt e p (f + A.unpack e) ζ x| ≤ A.hitAt e p f ζ x := by
  rw [A.ideal_hybrid p f ζ x e,abs_le]
  have h := A.delivered_bound p f ζ x e (fun t => ¬t)
  simp only [prob_complement,avg_sub,avg_const] at h
  constructor
  · have ht : A.hybridAt e p f ζ x - A.realAt e p f ζ x ≤ A.hitAt e p f ζ x :=
      A.delivered_bound p f ζ x e id
    linarith
  · unfold realAt hybridAt
    linarith
end Check.Receiver
end RandomOT
end
end

/-! ## Receiver -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Check.Receiver

variable {K C F N V : Type} [Field F] [Fintype C] [Fintype F]
  [Fintype N] [Fintype K] [Fintype V] [Nonempty V] [DecidableEq K] [DecidableEq N]
  [DecidableEq C] {d e m Q : ℕ} (A : Receiver K C F N V d)

def real (e : ℕ) := avg fun f => avg fun p => avg fun ζ => avg fun x => A.realAt e p f ζ x
def simulated (e : ℕ) := avg fun a => avg fun p => avg fun ζ => avg fun x => A.idealAt e p a ζ x

section Hits
variable [CharP F 2] (hq : A.Limited Q)
  (hmd : m ≤ d) (hme : 2*m ≤ e) (size : d + 2*e ≤ Fintype.card F)

include hq hme size in
omit [DecidableEq C] in
lemma hits_at (f : N → B) (p : Data C F d) (ζ : F → B) :
    avg (A.hitAt e p f ζ) ≤
    (Q:ℝ)/2^Fintype.card K + avg (fun o => win (A.setup.bad m (A.answer f o) p ζ)) := by
  unfold hitAt
  rw [avg_comm,← avg_const (Ω := Output K N V) ((Q:ℝ)/2^Fintype.card K),← avg_add]
  refine avg_mono fun o => ?_
  unfold prob
  rw [avg_comm]
  refine avg_le fun v => ?_
  by_cases h : A.setup.bad m (A.answer f o) p ζ
  · rw [show win (A.setup.bad m (A.answer f o) p ζ) = 1 by simp [win,h]]
    exact (avg_le fun _ => win_le _).trans (le_add_of_nonneg_left (by positivity))
  · exact (A.hit_bound hq hme size h v).trans (le_add_of_nonneg_right (win_nonneg _))

include hq hme size hmd in
theorem hits (f : N → B) :
    (avg fun p => avg fun ζ => avg (A.hitAt e p f ζ)) ≤
    (Q:ℝ)/2^Fintype.card K + verifyLoss (Fintype.card K) (Fintype.card F) d m := by
  refine (avg_mono fun p => avg_mono fun ζ => A.hits_at hq hme size f p ζ).trans ?_
  simp only [avg_add,avg_const]
  refine add_le_add le_rfl ?_
  have he (p : Data C F d) :
      (avg fun ζ => avg fun o => win (A.setup.bad m (A.answer f o) p ζ)) =
      avg fun o => prob (A.setup.bad m (A.answer f o) p) := avg_comm _
  simp_rw [he]
  rw [avg_comm]
  exact avg_le fun o => A.setup.verify_bound hmd (A.answer f o)

include hq hme size hmd in
/-- Receiver simulation for every adaptive test on a fresh output slice.
    The bound includes the verification loss and post-delivery queries. -/
theorem security :
    |A.real e - A.simulated e| ≤
    (Q:ℝ)/2^Fintype.card K + verifyLoss (Fintype.card K) (Fintype.card F) d m := by
  unfold real simulated
  rw [← avg_shift (A.unpack e) (fun a => avg fun p => avg fun ζ => avg fun x =>
    A.idealAt e p a ζ x)]
  exact (abs_avg_sub fun f => abs_avg_sub fun p => abs_avg_sub fun ζ =>
    abs_avg_sub fun x => A.coupling p f ζ x e).trans
      (avg_le fun f => A.hits hq hmd hme size f)
end Hits

end RandomOT.Check.Receiver
end
end

/-! ## Full -/
section
/-! The transcript used to choose the output addresses may depend
    adaptively on the oracle, including earlier guesses of the nonce. -/
noncomputable section
open scoped Classical
namespace RandomOT.Check
variable {K C F N V : Type} [Field F] [Fintype C] [Fintype F]
  [Fintype N] [Fintype K] [Fintype V] [Nonempty V] [DecidableEq K] [DecidableEq N]
  {X H D : Type} [Fintype H] [Fintype D] [Nonempty H]
  {d e m Q : ℕ}

namespace Receiver
variable [DecidableEq C] (A : Receiver K C F N V d)

def realSlice (e : ℕ) (o : Output K N V) :=
  avg fun f => avg fun p => avg fun ζ => prob fun x => A.natural e p f o ζ x

def idealSlice (e : ℕ) (o : Output K N V) :=
  avg fun a => avg fun p => avg fun ζ => avg fun x => avg fun u =>
    prob fun v => A.ideal e p a o ζ x u v

omit [Nonempty V] in
lemma real_order (e : ℕ) : avg (A.realSlice e) = A.real e := by
  unfold realSlice real realAt prob
  rw [avg_comm]
  refine avg_congr fun f => ?_
  rw [avg_comm]
  refine avg_congr fun p => ?_
  rw [avg_comm]
  exact avg_congr fun ζ => avg_comm _

omit [Nonempty V] in
lemma ideal_order (e : ℕ) : avg (A.idealSlice e) = A.simulated e := by
  unfold idealSlice simulated idealAt
  rw [avg_comm]
  refine avg_congr fun a => ?_
  rw [avg_comm]
  refine avg_congr fun p => ?_
  rw [avg_comm]
  exact avg_congr fun ζ => avg_comm _

/-- A fresh β chooses the row and the earlier commitment fixes its
    distinguished α index. All other output cells may be public. -/
theorem full_security [CharP F 2]
    (select : X → H → D)
    (build : X → H → (H → D → Output K N V) → {A : Receiver K C F N V d // A.Limited Q})
    (q : Probe H (D → Output K N V) X)
    (hq : ∀ o, (Probe.queries o q).card ≤ Q)
    (hmd : m ≤ d) (hme : 2*m ≤ e) (size : d + 2*e ≤ Fintype.card F) :
    |Oracle.staged select build q (fun a => a.val.realSlice e) -
      Oracle.staged select build q (fun a => a.val.idealSlice e)| ≤
      2*(Q:ℝ)/Fintype.card H +
        ((Q:ℝ)/2^Fintype.card K + verifyLoss (Fintype.card K) (Fintype.card F) d m) := by
  refine Oracle.slice_transfer _ _ _ _ _ hq ?_ ?_ ?_
  · exact fun _ _ => avg_interval fun _ => avg_interval fun _ =>
      avg_interval fun _ => prob_interval _
  · exact fun _ _ => avg_interval fun _ => avg_interval fun _ =>
      avg_interval fun _ => avg_interval fun _ => avg_interval fun _ => prob_interval _
  · intro a
    rw [real_order,ideal_order]
    exact a.val.security a.property hmd hme size

end Receiver

namespace Sender
variable {P : Type} [AddCommGroup P] [Fintype P] (A : Sender K C F N P V d)

def realSlice (o : Output K N V) :=
  avg fun a => avg fun m => prob fun t : Tx C F P =>
    let U : Block C F d := (A.encode a,m)
    let c := t.1 + A.pad U
    let D := packets U (A.streams t.2)
    let r := honestAnswer U (A.source t.1) (A.streams t.2) (A.challenge c D)
    A.observe c D r o (a + A.flip c D) (Oracle.read (A.address c D) o)

def idealSlice (o : Output K N V) :=
  avg fun t : Tx C F P => avg fun a => avg fun Z : Code F (d+d) =>
    prob fun pairs => A.observe t.1 t.2 (A.reconstruct t.1 t.2 Z.val)
      (Oracle.put (A.address t.1 t.2) pairs o) a pairs

omit [Nonempty V] in
lemma real_order : avg A.realSlice = A.real := by
  unfold realSlice real actual prob
  rw [avg_comm]
  refine avg_congr fun a => ?_
  rw [avg_comm]
  exact avg_congr fun m => avg_comm _

omit [Nonempty V] [AddCommGroup P] in
lemma ideal_order : avg A.idealSlice = A.simulated := by
  unfold idealSlice simulated programmed
  rw [avg_comm]
  refine avg_congr fun t => ?_
  rw [avg_comm]
  exact avg_congr fun a => avg_comm _

theorem full_security [CharP F 2]
    (select : X → H → D)
    (build : X → H → (H → D → Output K N V) → {A : Sender K C F N P V d // A.Correlated})
    (q : Probe H (D → Output K N V) X)
    (hq : ∀ o, (Probe.queries o q).card ≤ Q) :
    |Oracle.staged select build q (fun a => a.val.realSlice) -
      Oracle.staged select build q (fun a => a.val.idealSlice)| ≤
      2*(Q:ℝ)/Fintype.card H := by
  rw [← add_zero (2*(Q:ℝ)/Fintype.card H)]
  refine Oracle.slice_transfer _ _ _ _ _ hq ?_ ?_ ?_
  · exact fun _ _ => avg_interval fun _ => avg_interval fun _ => prob_interval _
  · exact fun _ _ => avg_interval fun _ => avg_interval fun _ =>
      avg_interval fun _ => prob_interval _
  · intro a
    rw [real_order,ideal_order,a.val.security a.property,sub_self,abs_zero]
end Sender
end RandomOT.Check
end
end

/-! ## Concrete -/
section
/-! The scheduled instance. A row corresponds to one actual requested
    transfer. Unused positions in the last data column are zero. -/
noncomputable section
open scoped Classical
namespace RandomOT.Layout
open Check Cost

instance gfFinite (s : ℕ) : Fintype (GF s) := Fintype.ofFinite _

abbrev FieldAt (k : ℕ) := GF (k+7)
abbrev Chunks (k : ℕ) := Fin (copies k)
abbrev Slots (k : ℕ) := Fin (depth k) → Base.I
abbrev Coord (k : ℕ) := Fin (depth k) → Base.J
abbrev Labels (k : ℕ) := Fin (depth k) → Base.W
abbrev Hidden (k : ℕ) := Chunks k × Coord k
abbrev KeySpace (k : ℕ) := Fin (2*level k) → B
abbrev Payload (k : ℕ) := Fin (level k) → B
abbrev Corrections (k N : ℕ) := Batch.Packet (Blocks k N) (Chunks k) (Slots k)
instance correctionsFinite (k N : ℕ) : Fintype (Corrections k N) := by
  letI : Fintype (Chunks k → Slots k → B) := inferInstance
  infer_instance

abbrev KnownBits (k N : ℕ) := Blocks k N → Chunks k → Slots k → (Labels k → B) → B
abbrev SenderAt (k N : ℕ) := Sender (Hidden k) (Column k N) (FieldAt k)
    (Fin N) (Corrections k N) (Payload k) (degree k)
abbrev ReceiverAt (k N : ℕ) := Receiver (Hidden k) (Column k N) (FieldAt k)
    (Fin N) (Payload k) (degree k)

theorem hidden_count (k : ℕ) : Fintype.card (Hidden k) = secret k := by
  simp [Hidden,Chunks,Coord,Base.J,secret]

theorem field_count {k : ℕ} (hk : 16 ≤ k) : Fintype.card (FieldAt k) = fieldSize k := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (k+7) (by omega)]
  exact (parameters hk).2.2.2.2.2.1.symm

theorem key_count (k : ℕ) : Fintype.card (KeySpace k) = 2^(2*level k) := by
  simp [KeySpace,B,ZMod.card]

theorem packet_count {k : ℕ} (hk : 16 ≤ k) (N : ℕ) :
    (Fintype.card (Blocks k N × Chunks k × Slots k) : ℝ) =
      volume k N * ((copies k:ℝ) * 92^depth k / 84^depth k) := by
  have h : volume k N / 84^depth k * 84^depth k = volume k N :=
    Nat.div_mul_cancel (padding hk).2.2
  have ht : ((volume k N / 84^depth k : ℕ):ℝ) * 84^depth k = volume k N := by exact_mod_cast h
  simp only [Blocks,Chunks,Slots,Fintype.card_prod,Fintype.card_fin,
    (Base.dimensions (depth k)).1,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← ht]
  field_simp

variable {k N : ℕ}

def sender (hk : 16 ≤ k) (x : Secret (Hidden k)) (r : KnownBits k N) (S : SenderAt k N) :
    SenderAt k N :=
  { Batch.sender (Base.tensor (depth k)) (pack hk N) x r S with
    bit := bit k N
    encode := encode k N }

theorem sender_valid (hk : 16 ≤ k) (x : Secret (Hidden k)) (r : KnownBits k N)
    (S : SenderAt k N) : (sender hk x r S).Correlated :=
  Batch.sender_correlated (Base.tensor (depth k)) (pack hk N) x r
    (Base.tensor_valid (depth k)) S

theorem sender_security (hk : 16 ≤ k) (x : Secret (Hidden k)) (r : KnownBits k N)
    (S : SenderAt k N) : (sender hk x r S).real = (sender hk x r S).simulated :=
  Sender.security _ (sender_valid hk x r S)

def receiver (A : ReceiverAt k N) : ReceiverAt k N := { A with bit := bit k N }

theorem receiver_security (hk : 16 ≤ k) (A : ReceiverAt k N) {Q : ℕ}
    (hq : (receiver A).Limited Q) :
    |(receiver A).real (fieldSize k/4) - (receiver A).simulated (fieldSize k/4)| ≤
      (Q:ℝ)/2^secret k + verifyLoss (secret k) (fieldSize k) (degree k) (fieldSize k/8) := by
  obtain ⟨_,_,hmd,hd,_⟩ := parameters hk
  have hsize : degree k + 2*(fieldSize k / 4) ≤ Fintype.card (FieldAt k) := by
    rw [field_count hk]
    omega
  have hs := (receiver A).security hq hmd (show 2*(fieldSize k/8) ≤ fieldSize k/4 by omega) hsize
  rw [hidden_count,field_count hk] at hs
  exact hs

end RandomOT.Layout
end
end

/-! ## Adaptive -/
section
/-! A table of inaccessible expansions whose addresses can themselves
    depend on earlier expansions. No indexing by the oracle is assumed
    independent until the exact change of variables has been proved. -/
noncomputable section
open scoped Classical
namespace RandomOT.Oracle
variable {I A V : Type} [Fintype I] [Fintype A] [Fintype V]
  [Nonempty V] [DecidableEq I] [DecidableEq A]

/-- The address function need not be fixed. The coincidence condition
    forces each oracle to select exactly one consistent tape. -/
theorem adaptive_program (a : (I → V) → I → A) (T : (A → V) → I → V)
    (inj : ∀ t, Function.Injective (a t))
    (unique : ∀ o t, read (a t) o = t ↔ T o = t)
    (f : (A → V) → (I → V) → ℝ) :
    avg (fun o => f o (T o)) = avg (fun o => avg fun t => f (put (a t) t o) t) := by
  let term := fun (o : A → V) (t u : I → V) => if u = t then f o t else 0
  have he (o : A → V) : f o (T o) = ∑ t, term o t (read (a t) o) := by
    simp [term,unique]
  simp_rw [he]
  rw [avg_sum]
  have h (t : I → V) :
      (avg fun o => term o t (read (a t) o)) =
      avg fun o => avg fun u => term (put (a t) u o) t u :=
    (program (inj t) (fun o u => term o t u)).symm
  simp_rw [h]
  rw [← avg_sum (fun o t => avg fun u => term (put (a t) u o) t u)]
  refine avg_congr fun o => ?_
  simp [avg,term,Finset.sum_div]

end RandomOT.Oracle
end
end

/-! ## Forest -/
section
/-! A finite acyclic family of oracle expansions. Each call has its own
    tag. The same input key may be used at many different tags. -/
noncomputable section
open scoped Classical
namespace RandomOT.Oracle

structure Forest (I J : Type) where
  parent : I → J ⊕ I
  rank : I → ℕ
  earlier : ∀ i k, parent i = .inr k → rank k < rank i

namespace Forest
variable {I J H : Type} (G : Forest I J)

def Leaf (i : I) := ∀ j, G.parent j ≠ .inr i

def reveal (t : I → H) := fun i : {i : I // G.Leaf i} => t i.val

def address (r : J → H) (t : I → H) (i : I) : I × H :=
  (i,Sum.elim r t (G.parent i))

lemma injective (r : J → H) (t : I → H) : Function.Injective (G.address r t) :=
  fun _ _ h => congrArg Prod.fst h

def expand (r : J → H) (o : I × H → H) (i : I) : H :=
  match _he : G.parent i with
  | .inl j => o (i,r j)
  | .inr k => o (i,expand r o k)
termination_by G.rank i
decreasing_by exact G.earlier _ _ _he

lemma solution (r : J → H) (o : I × H → H) :
    read (G.address r (G.expand r o)) o = G.expand r o := by
  funext i
  simp only [read,address]
  conv => rhs; rw [expand]
  cases h : G.parent i <;> rfl

lemma unique (r : J → H) (o : I × H → H) (t : I → H) :
    read (G.address r t) o = t ↔ G.expand r o = t := by
  refine ⟨fun h => ?_,fun h => h ▸ G.solution r o⟩
  funext i
  induction i using WellFounded.induction (measure G.rank).wf with
  | h i ih =>
    have ht := congrFun h i
    rw [← congrFun (G.solution r o) i,← ht]
    simp only [read,address]
    cases e : G.parent i with
    | inl j => rfl
    | inr k => simp only [Sum.elim_inr, ih k (G.earlier _ _ e)]

/-- Updating a parent seed has no effect on the exposed terminal tape. -/
lemma hidden (t : I → H) {i k : I} (h : G.parent i = .inr k) (v : H) :
    G.reveal (Function.update t k v) = G.reveal t := by
  funext j
  exact Function.update_of_ne (show j.val ≠ k from fun e =>
    j.property i (by rw [e,h])) v t

end Forest
end RandomOT.Oracle
end
end

/-! ## Hidden -/
section
/-! Erasure remains valid after arbitrary post-delivery queries. Queries
    for exposed keys can be included in the same log. -/
noncomputable section
open scoped Classical
namespace RandomOT.Oracle
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] [Nonempty H]
  (G : Forest I J)
  (raw : (J → H) → (I → H) → Probe (I × H) H Prop)
  (view : ({i // G.Leaf i} → H) → Probe (I × H) H Prop)

def expandedGame := avg fun r => prob fun o =>
  Probe.run o (raw r (G.expand r o))

def erasedGame := avg fun o => prob fun t => Probe.run o (view (G.reveal t))

omit [Fintype I] [Nonempty H] in
lemma guess_bound (i : I) (L : Finset (I × H)) {Q : ℕ} (hq : L.card ≤ Q) :
    prob (fun v => (i,v) ∈ L) ≤ (Q:ℝ) / Fintype.card H := by
  let collision := fun a : L => fun v => (i,v) = a.val
  have hu (a : L) : prob (collision a) ≤ 1 / Fintype.card H :=
    prob_unique fun _ _ h₁ h₂ => congrArg Prod.snd (h₁.trans h₂.symm)
  have h := prob_union (u := fun v => (i,v) ∈ L) (fun v hv => ⟨⟨_,hv⟩,rfl⟩) hu
  rw [Fintype.card_coe,← mul_div_assoc,mul_one] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity))

lemma node_bound (L : ({i // G.Leaf i} → H) → Finset (I × H))
    {Q : ℕ} (hq : ∀ u, (L u).card ≤ Q) (i : I) :
    (avg fun r => prob fun t => G.address r t i ∈ L (G.reveal t)) ≤
      (Q:ℝ) / Fintype.card H := by
  unfold prob
  cases hp : G.parent i with
  | inl j =>
    rw [avg_comm]
    refine avg_le fun t => ?_
    rw [← one_cell j]
    refine avg_le fun r => ?_
    simp only [Forest.address,hp,Sum.elim_inl,Function.update_self]
    exact guess_bound i _ (hq _)
  | inr k =>
    refine avg_le fun r => ?_
    rw [← one_cell k]
    refine avg_le fun t => ?_
    simp only [Forest.address,hp,Sum.elim_inr,Function.update_self,G.hidden _ hp]
    exact guess_bound i _ (hq _)

lemma hidden_hits (L : ({i // G.Leaf i} → H) → Finset (I × H))
    {Q : ℕ} (hq : ∀ u, (L u).card ≤ Q) :
    (avg fun r => prob fun t => ∃ i, G.address r t i ∈ L (G.reveal t)) ≤
      (Fintype.card I:ℝ) * Q / Fintype.card H := by
  calc
    _ ≤ avg (fun r => avg fun t => ∑ i, win (G.address r t i ∈ L (G.reveal t))) := by
      refine avg_mono fun r => avg_mono fun t => ?_
      by_cases h : ∃ i, G.address r t i ∈ L (G.reveal t)
      · obtain ⟨i,hi⟩ := h
        exact (win_mono (fun _ => hi)).trans
          (Finset.single_le_sum (f := fun j => win (G.address r t j ∈ L (G.reveal t)))
            (fun _ _ => win_nonneg _) (Finset.mem_univ i))
      · rw [show win (∃ i, G.address r t i ∈ L (G.reveal t)) = 0 by simp [win,h]]
        exact Finset.sum_nonneg fun _ _ => win_nonneg _
    _ ≤ _ := by
      simp_rw [avg_sum]
      exact (Finset.sum_le_sum fun i _ => node_bound G L hq i).trans_eq
        (by simp [nsmul_eq_mul,mul_div_assoc])

/-- A root-dependent permutation of the terminal tape may be used to
    simulate gate packets. Parent seeds and all their addresses stay fixed. -/
theorem hidden_security {Q : ℕ}
    (π : (J → H) → (I × H → H) → Equiv.Perm (I → H))
    (address : ∀ r o t, G.address r (π r o t) = G.address r t)
    (mask : ∀ r o t, Probe.run o (raw r (π r o t)) = Probe.run o (view (G.reveal t)))
    (log : ∀ r o t, Probe.queries o (raw r (π r o t)) ⊆ Probe.queries o (view (G.reveal t)))
    (hq : ∀ u o, (Probe.queries o (view u)).card ≤ Q) :
    |expandedGame G raw - erasedGame G view| ≤
      (Fintype.card I:ℝ) * Q / Fintype.card H := by
  have h (r : J → H) :
      (prob fun o => Probe.run o (raw r (G.expand r o))) =
      avg fun o => prob fun t => Probe.run (put (G.address r (π r o t)) (π r o t) o) (raw r (π r o t)) := by
    rw [prob,adaptive_program (G.address r) (G.expand r) (G.injective r) (G.unique r)
      (fun o t => win (Probe.run o (raw r t)))]
    refine avg_congr fun o => ?_
    rw [← avg_perm (π r o)]
    rfl
  unfold expandedGame erasedGame
  simp_rw [h]
  rw [avg_comm]
  refine (abs_avg_sub fun o => ?_).trans (avg_const _).le
  let L := fun u => Probe.queries o (view u)
  refine le_trans ?_ (hidden_hits G L (fun u => hq u o))
  rw [← avg_const (Ω := J → H) (prob fun t => Probe.run o (view (G.reveal t)))]
  refine abs_avg_sub fun r => win_coupling (test := id) ?_
  intro t ht
  rw [← mask r o t]
  refine Probe.local_run _ fun a ha => ?_
  have hv := log r o t ha
  exact put_away (a := G.address r (π r o t)) (x := a)
    (fun i hi => ht ⟨i,by rw [← address r o t,hi]; exact hv⟩) _ _

end RandomOT.Oracle
end
end

/-! ## Gate -/
section
/-! XOR keys and gates. The masks for two occurrences of a wire are
    indexed separately, even if they use the same input key. -/
noncomputable section
open scoped Classical
namespace RandomOT
abbrev Key (L : Type) := L → B

namespace Gate
variable {J L : Type}

lemma kdouble (a : Key L) : a + a = 0 := funext fun _ => badd _
lemma kcancel (a b : Key L) : a + b + b = a := by rw [add_assoc,kdouble,add_zero]

lemma times_add (a b : B) (x : Key L) : times (a+b) x = times a x + times b x := by
  rcases bcases a with e|e <;> rcases bcases b with e'|e' <;> simp [e,e',times,badd,kdouble]

lemma times_sum (S : Finset J) (a : J → B) (x : Key L) :
    (∑ j ∈ S, times (a j) x) = times (∑ j ∈ S, a j) x := by
  induction S using Finset.induction_on with
  | empty => simp [times]
  | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,ih,times_add]

def select (a : B) (q : B → Key L) := q a

def correction (p q : B → Key L) := p 0 + p 1 + (q 0 + q 1)

lemma corrected (p q : B → Key L) (a : B) :
    p a + times a (correction p q) = p 0 + times a (q 0 + q 1) := by
  rcases bcases a with e|e
  · simp [e,times]
  · simp only [e,times,ite_true,correction]
    rw [← add_assoc,add_comm (p 1),kcancel]

lemma result (q : B → Key L) (a : B) : q 0 + times a (q 0 + q 1) = q a := by
  rcases bcases a with e|e
  · simp [e,times]
  · simp only [e,times,ite_true]
    rw [← add_assoc,kdouble,zero_add]

def pair (b : B) (known missing : Key L) (c : B) := if c = b then known else missing

def shift (known : Key L) (q : B → Key L) := known + (q 0 + q 1)

lemma mask (b : B) (k d : Key L) (q : B → Key L) :
    correction (pair b k (d + shift k q)) q = d := by
  rcases bcases b with e|e
  · simp only [e,correction,pair,shift,ite_true,one_ne_zero,ite_false]
    rw [add_left_comm k d,← add_assoc k,kdouble,zero_add,kcancel]
  · simp only [e,correction,pair,shift,ite_true,zero_ne_one,ite_false]
    rw [add_assoc,add_assoc,kdouble,add_zero]

variable [Fintype J]
def header (p : J → B → Key L) (q : B → Key L) := q 0 + ∑ j, p j 0

def decode (a : J → B) (k d : J → Key L) (e : Key L) :=
  e + ∑ j, (k j + times (a j) (d j))

theorem correct (p : J → B → Key L) (q : B → Key L) (a : J → B) :
    decode a (fun j => p j (a j)) (fun j => correction (p j) q) (header p q) =
      q (∑ j, a j) := by
  unfold decode header
  simp_rw [corrected,Finset.sum_add_distrib,times_sum]
  rw [← add_assoc,kcancel,result]

theorem simulate (a : J → B) (k d : J → Key L) (q : B → Key L) :
    let p := fun j => pair (a j) (k j) (d j + shift (k j) q)
    (∀ j, correction (p j) q = d j) ∧
    header p q = decode a k d (q (∑ j, a j)) := by
  intro p
  have hc (j : J) : correction (p j) q = d j := mask _ _ _ _
  have hp (j : J) : p j (a j) = k j := by simp [p,pair]
  have h := correct p q a
  simp only [hc,hp] at h
  refine ⟨hc,?_⟩
  rw [← h,decode,decode,kcancel]

end Gate
end RandomOT
end
end

/-! ## GateMask -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Oracle

variable {I J A L : Type} (slot : A ↪ I)

def rest (t : I → Key L) := put slot 0 t

lemma put_put {V : Type} (u v : A → V) (t : I → V) :
    put slot u (put slot v t) = put slot u t := by
  funext i
  unfold put
  split <;> rfl

def translate (offset : (I → Key L) → A → Key L) (t : I → Key L) :=
  put slot (read slot t + offset (rest slot t)) t

lemma rest_translate (offset : (I → Key L) → A → Key L) (t : I → Key L) :
    rest slot (translate slot offset t) = rest slot t := put_put _ _ _ _

lemma read_translate (offset : (I → Key L) → A → Key L) (t : I → Key L) :
    read slot (translate slot offset t) = read slot t + offset (rest slot t) :=
  funext (put_at slot.injective _ _)

def leafPerm (offset : (I → Key L) → A → Key L) : Equiv.Perm (I → Key L) :=
  Function.Involutive.toPerm (translate slot offset) (by
    intro t
    change put slot (read slot (translate slot offset t) + offset (rest slot
      (translate slot offset t))) (translate slot offset t) = _
    rw [read_translate,rest_translate]
    have he : read slot t + offset (rest slot t) + offset (rest slot t) = read slot t :=
      funext fun _ => Gate.kcancel _ _
    rw [he,translate,put_twice])

theorem terminal (G : Forest I J) (leaf : ∀ a, G.Leaf (slot a))
    (offset : (I → Key L) → A → Key L) (r : J → Key L) (t : I → Key L) :
    G.address r (leafPerm slot offset t) = G.address r t := by
  funext i
  simp only [Forest.address]
  cases h : G.parent i with
  | inl => rfl
  | inr k =>
    have hne (a : A) : slot a ≠ k := fun e => leaf a i (by rw [e,h])
    exact congrArg (Prod.mk i) (put_away (a := slot) (x := k) hne _ t)

end RandomOT.Oracle

namespace RandomOT.Gate
open Oracle
variable {L I G : Type} {E : G → Type} [∀ g, Fintype (E g)]
  (slot : Sigma E ↪ I)
  (a : (g : G) → E g → B)
  (known : (I → Key L) → (g : G) → E g → Key L)
  (q : (I → Key L) → G → B → Key L)

def gateOffset (t : I → Key L) (s : Sigma E) :=
  shift (known t s.fst s.snd) (q t s.fst)

/-- All gates can be masked simultaneously. The desired outputs may
    be correlated with other seeds and visible tree totals. -/
theorem batch (t : I → Key L) (g : G) :
    let u := leafPerm slot (gateOffset known q) t
    let d := fun j => t (slot ⟨g,j⟩)
    let k := known (rest slot u) g
    let out := q (rest slot u) g
    let p := fun j => pair (a g j) (k j) (u (slot ⟨g,j⟩))
    (∀ j, correction (p j) out = d j) ∧
    header p out = decode (a g) k d (out (∑ j, a g j)) := by
  intro u d k out p
  have he : rest slot u = rest slot t := rest_translate _ _ _
  have hh (j : E g) : u (slot ⟨g,j⟩) = d j + shift (k j) out := by
    unfold k out
    rw [he]
    exact congrFun (read_translate slot (gateOffset known q) t) ⟨g,j⟩
  have hp : p = fun j => pair (a g j) (k j) (d j + shift (k j) out) :=
    funext fun j => congrArg (pair (a g j) (k j)) (hh j)
  rw [hp]
  exact simulate (a g) k d out

end RandomOT.Gate
end
end

/-! ## Puncture -/
section
/-! Punctured binary trees. One opposite total is supplied at every
    level. The receiver has no root key. -/
noncomputable section
namespace RandomOT.Tree
abbrev Path (n : ℕ) := Fin n → B
abbrev Children (L : Type) := (n : ℕ) → Path n → B → Key L → Key L
abbrev Levels (L : Type) := (n : ℕ) → Path n → Key L

variable {L : Type}
def path (b : ℕ → B) (n : ℕ) : Path n := fun i => b i.val

def push {n : ℕ} (i : Path n) (a : B) : Path (n+1) :=
  Fin.snoc (α := fun _ => B) i a

def prev {n : ℕ} (i : Path (n+1)) : Path n := Fin.init (α := fun _ => B) i

lemma last_push {n : ℕ} (i : Path n) (a : B) : push i a (Fin.last n) = a :=
  Fin.snoc_last (α := fun _ => B) _ _

lemma prev_push {n : ℕ} (i : Path n) (a : B) : prev (push i a) = i :=
  Fin.init_snoc (α := fun _ => B) _ _

lemma push_prev {n : ℕ} (i : Path (n+1)) : push (prev i) (i (Fin.last n)) = i :=
  Fin.snoc_init_self (α := fun _ => B) i

lemma push_path (b : ℕ → B) (n : ℕ) : push (path b n) (b n) = path b (n+1) :=
  push_prev (path b (n+1))

def nodes (root : Key L) (child : Children L) : Levels L
  | 0, _ => root
  | n+1, i => child n (prev i) (i (Fin.last n)) (nodes root child n (prev i))

def total (b : ℕ → B) (R : Levels L) (n : ℕ) :=
  ∑ i : Path n, R (n+1) (push i (b n + 1))

lemma outside (b : ℕ → B) (n : ℕ) (i : Path n) : push i (b n + 1) ≠ path b (n+1) := by
  intro he
  have h := congrFun he (Fin.last n)
  rw [last_push] at h
  exact one_ne_zero (add_left_cancel (show b n + 1 = b n + 0 by rw [add_zero]; exact h))

theorem total_omits (b : ℕ → B) (R S : Levels L) (n : ℕ)
    (h : ∀ i, i ≠ path b (n+1) → R (n+1) i = S (n+1) i) :
    total b R n = total b S n :=
  Fintype.sum_congr _ _ fun i => h _ (outside b n i)

def recover (b : ℕ → B) (msg : ℕ → Key L) (child : Children L) : Levels L
  | 0, _ => 0
  | n+1, i =>
    if prev i = path b n then
      msg n + ∑ j ∈ Finset.univ.erase (path b n),
        child n j (b n + 1) (recover b msg child n j)
    else child n (prev i) (i (Fin.last n)) (recover b msg child n (prev i))

theorem recover_all (b : ℕ → B) (root : Key L) (child : Children L)
    (n : ℕ) (i : Path n) (hi : i ≠ path b n) :
    recover b (total b (nodes root child)) child n i = nodes root child n i := by
  induction n with
  | zero => exact False.elim (hi (funext fun j => Fin.elim0 j))
  | succ n ih =>
    rw [recover]
    split
    · rename_i hp
      have hn : i (Fin.last n) ≠ b n := fun e =>
        hi ((push_prev i).symm.trans (by rw [hp,e,push_path]))
      have he : i (Fin.last n) = b n + 1 := by
        rcases bcases (i (Fin.last n)) with a|a <;> rcases bcases (b n) with c|c <;>
          simp_all [badd]
      have hs : push (path b n) (b n+1) = i := by
        simpa only [hp,he] using push_prev i
      let f := fun j : Path n => nodes root child (n+1) (push j (b n+1))
      have hc : (∑ j ∈ Finset.univ.erase (path b n),
          child n j (b n+1) (recover b (total b (nodes root child)) child n j)) =
          ∑ j ∈ Finset.univ.erase (path b n), f j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih j (Finset.mem_erase.mp hj).1]
        unfold f
        rw [nodes,prev_push,last_push]
      rw [hc,show total b (nodes root child) n = ∑ j, f j from rfl,
        ← Finset.add_sum_erase _ f (Finset.mem_univ (path b n)),Gate.kcancel]
      unfold f
      rw [hs]
    · rename_i hp
      rw [ih (prev i) hp,nodes]

end RandomOT.Tree
end
end

/-! ## Transition -/
section
/-! The gate transcript is generated after arbitrary visible-key queries.
    The rest of the adversary, including delivery and subsequent queries,
    is represented by the continuation. -/
noncomputable section
open scoped Classical
namespace RandomOT

namespace Probe
variable {A V X Y : Type}

def bind (p : Probe A V X) (k : X → Probe A V Y) : Probe A V Y :=
  match p with
  | .ret x => k x
  | .ask a t => .ask a (fun v => bind (t v) k)

lemma run_bind (o : A → V) (p : Probe A V X) (k : X → Probe A V Y) :
    run o (bind p k) = run o (k (run o p)) := by
  induction p with
  | ret => rfl
  | ask a t ih => simp only [bind,run,ih]

lemma log_bind (o : A → V) (p : Probe A V X) (k : X → Probe A V Y) :
    queries o (bind p k) = queries o p ∪ queries o (k (run o p)) := by
  induction p with
  | ret => simp [bind,queries,run]
  | ask a t ih => simp only [bind,queries,run,ih,Finset.insert_union]
end Probe

namespace Gate
open Oracle Probe
variable {I J G L X : Type} {E : G → Type} [∀ g, Fintype (E g)]
  (F : Forest I J) (slot : Sigma E ↪ I)

abbrev Public (F : Forest I J) {A : Type} (slot : A ↪ I) :=
  {i : I // F.Leaf i ∧ ∀ a, slot a ≠ i}
abbrev GateMail (E : G → Type) (L : Type) := (g : G) → (E g → Key L) × Key L

/-- Public here means available to the remainder of the experiment.
    This may include private streams subsequently used to mask packets. -/
structure Stage (L X : Type) (Address : Type := I × Key L) where
  terminal : ∀ a, F.Leaf (slot a)
  choice : (g : G) → E g → B
  visible : (Public F slot → Key L) → Probe Address (Key L) X
  known : X → (g : G) → E g → Key L
  chosen : X → G → Key L
  unseen : (J → Key L) → (I → Key L) → X → G → Key L
  post : X → GateMail E L → Probe Address (Key L) Prop

namespace Stage
variable {F slot} {Address : Type} (S : Stage F slot L X Address)
  (r : J → Key L) (o : Address → Key L) (t : I → Key L)

def input (t : I → Key L) := S.visible (fun i => t i.val)

def out (r : J → Key L) (t : I → Key L) (x : X) (g : G) :=
  pair (∑ j, S.choice g j) (S.chosen x g) (S.unseen r t x g)

def rawMail (r : J → Key L) (t : I → Key L) (x : X) : GateMail E L := fun g =>
  let p := fun j => pair (S.choice g j) (S.known x g j) (t (slot ⟨g,j⟩))
  let q := S.out r (rest slot t) x g
  (fun j => correction (p j) q,header p q)

def simMail (x : X) (d : Sigma E → Key L) : GateMail E L := fun g =>
  let w := fun j => d ⟨g,j⟩
  (w,decode (S.choice g) (S.known x g) w (S.chosen x g))

def raw (r : J → Key L) (t : I → Key L) :=
  bind (S.input t) (fun x => S.post x (S.rawMail r t x))

def view (u : {i // F.Leaf i} → Key L) :=
  bind (S.visible (fun i => u ⟨i.val,i.property.1⟩))
    (fun x => S.post x (S.simMail x (fun a => u ⟨slot a,S.terminal a⟩)))

def state (o : Address → Key L) (t : I → Key L) := run o (S.input t)

def visiblePads (o : Address → Key L) (t : I → Key L) := S.known (S.state o t)

def outputKeys (r : J → Key L) (o : Address → Key L) (t : I → Key L) :=
  S.out r t (S.state o t)

def π (r : J → Key L) (o : Address → Key L) :=
  leafPerm slot (gateOffset (S.visiblePads o) (S.outputKeys r o))

omit [∀ g, Fintype (E g)] in
lemma same_input (v : Sigma E → Key L) : S.input (put slot v t) = S.input t := by
  refine congrArg S.visible (funext fun i => ?_)
  exact put_away (a := slot) (x := i.val) i.property.2 v t

lemma input_permuted : S.input (S.π r o t) = S.input t :=
  S.same_input t _

lemma simulated_mail :
    S.rawMail r (S.π r o t) (S.state o t) = S.simMail (S.state o t) (read slot t) := by
  let u := S.π r o t
  have he : S.state o (rest slot u) = S.state o t := by
    unfold state rest
    rw [S.same_input]
    exact congrArg (run o) (S.input_permuted r o t)
  funext g
  have hh := batch slot S.choice (S.visiblePads o) (S.outputKeys r o) t g
  have hk : S.visiblePads o (rest slot u) = S.known (S.state o t) := by rw [visiblePads,he]
  have hq : S.outputKeys r o (rest slot u) = S.out r (rest slot u) (S.state o t) :=
    by rw [outputKeys,he]
  change (let d := fun j => t (slot ⟨g,j⟩)
          let k := S.visiblePads o (rest slot u) g
          let q := S.outputKeys r o (rest slot u) g
          let p := fun j => pair (S.choice g j) (k j) (u (slot ⟨g,j⟩))
          (∀ j, correction (p j) q = d j) ∧
            header p q = decode (S.choice g) k d (q (∑ j, S.choice g j))) at hh
  simp only [hk,hq] at hh
  have hs : S.out r (rest slot u) (S.state o t) g (∑ j, S.choice g j) =
      S.chosen (S.state o t) g := by simp [out,pair]
  rw [hs] at hh
  exact Prod.ext (funext hh.1) hh.2

lemma same_run : run o (S.raw r (S.π r o t)) = run o (S.view (F.reveal t)) := by
  rw [raw,view,run_bind,run_bind,S.input_permuted]
  exact congrArg (fun m => run o (S.post (S.state o t) m)) (S.simulated_mail r o t)

lemma same_log : queries o (S.raw r (S.π r o t)) ⊆ queries o (S.view (F.reveal t)) := by
  rw [raw,view,log_bind,log_bind,S.input_permuted]
  have hm : S.rawMail r (S.π r o t) (run o (S.input t)) =
      S.simMail (run o (S.input t)) (read slot t) := S.simulated_mail r o t
  rw [hm]
  exact Finset.Subset.refl _

theorem security (S : Stage F slot L X) [Fintype I] [Fintype J] [Fintype L] {Q : ℕ}
    (hq : ∀ u o, (queries o (S.view u)).card ≤ Q) :
    |expandedGame F S.raw - erasedGame F S.view| ≤
      (Fintype.card I : ℝ)*Q/2^Fintype.card L := by
  have h := hidden_security F S.raw S.view S.π
    (fun r o t => Oracle.terminal slot F S.terminal _ r t)
    S.same_run S.same_log hq
  simpa [Key,B,ZMod.card] using h

end Stage
end Gate
end RandomOT
end
end

/-! ## CostDigest -/
section
/-! The honestly generated commitment contains a fresh hidden nonce.
Move its oracle assignment past all queries preceding disclosure. -/
noncomputable section
open scoped Classical
namespace RandomOT.Commit
open Oracle Probe
variable {H X : Type} [Fintype H] [Nonempty H]
  (q : H → Probe H H X) (f : H → X → H → (H → H) → ℝ)

def hashed := avg fun o => avg fun a => f (o a) (run o (q (o a))) a o
def delayed := avg fun o => avg fun b => avg fun a =>
  f b (run o (q b)) a (Function.update o a b)

theorem hide_nonce {Q : ℕ} (hq : ∀ b o, (queries o (q b)).card ≤ Q)
    (hi : ∀ b x a o, f b x a o ∈ Set.Icc (0:ℝ) 1) :
    |hashed q f - delayed q f| ≤ (Q:ℝ) / Fintype.card H := by
  have he : hashed q f = avg fun o => avg fun b => avg fun a =>
      f b (run (Function.update o a b) (q b)) a (Function.update o a b) := by
    unfold hashed
    rw [avg_comm]
    conv => rhs; arg 1; ext o; rw [avg_comm]
    rw [avg_comm (fun o a => avg fun b =>
      f b (run (Function.update o a b) (q b)) a (Function.update o a b))]
    refine avg_congr fun a => ?_
    simpa only [Function.update_self] using
      (one_cell a (fun o => f (o a) (run o (q (o a))) a o)).symm
  rw [he,delayed]
  apply le_trans (abs_avg_sub (h := fun _ => (Q:ℝ) / Fintype.card H) ?_) (avg_const _).le
  intro o
  apply le_trans (abs_avg_sub (h := fun _ => (Q:ℝ) / Fintype.card H) ?_) (avg_const _).le
  intro b
  have h0 (a : H) : |f b (run (Function.update o a b) (q b)) a (Function.update o a b) -
      f b (run o (q b)) a (Function.update o a b)| ≤ win (a ∈ queries o (q b)) := by
    refine change_bound (hi _ _ _ _) (hi _ _ _ _) fun hn => ?_
    rw [local_run (o:=o) (o':=Function.update o a b) (q b)
      fun i h => Function.update_of_ne (show i ≠ a from fun e => hn (e ▸ h)) b o]
  apply le_trans (abs_avg_sub h0)
  unfold avg
  rw [count]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq b o) (by positivity)

theorem extract_change {Q : ℕ} (p : Probe H H (H × X)) (u : X → Probe H H H)
    (hq : ∀ o, (reads p u o).card ≤ Q)
    {f g : (H → H) → ℝ} (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ o, g o ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ o, (o (opening p u o) = (run o p).1 → extract p o = some (opening p u o)) →
      f o = g o) :
    |avg f - avg g| ≤ ((Q:ℝ)+1)^2 / Fintype.card H := by
  apply le_trans _ (extraction p u hq)
  exact abs_avg_sub fun o => change_bound (hf o) (hg o)
    (fun hn => h o fun ho => by_contra fun he => hn ⟨ho,he⟩)

end RandomOT.Commit
end
end

/-! ## CostLimit -/
section
noncomputable section
open Filter
open scoped Topology
namespace RandomOT.Cost

def relative (k N : ℕ) : ℝ :=
  budget k N * k / ((N:ℝ) * level k)

lemma relative_bound {k N : ℕ} (hk : 16 ≤ k) (hn : level k * k^4 ≤ N) :
    relative k N ≤ 32 * (k:ℝ)^(-gain) + 5000 * (k:ℝ)^(-(1/2:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < (level k:ℝ) := by unfold level; positivity
  have hn' : (level k:ℝ)*k^4 ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn'
  rw [relative,div_le_iff₀ (by positivity),add_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (traffic hk) hk'.le)
  rw [add_mul]
  apply add_le_add
  · rw [exponent,Real.rpow_add hk',Real.rpow_one,Real.rpow_neg hk'.le]
    exact le_of_eq (by field_simp)
  · have he : (k:ℝ)^(5/2:ℝ) * k = (k:ℝ)^(-(1/2:ℝ)) * k^4 := by
      rw [← Real.rpow_add_one hk'.ne',← Real.rpow_natCast (k:ℝ) 4,← Real.rpow_add hk']
      norm_num
    calc
      _ = 5000*(k:ℝ)^(-(1/2:ℝ)) * (((level k:ℝ)*k^4)*level k) := by
        rw [mul_assoc (5000*_ : ℝ),he]
        ring
      _ ≤ _ := by gcongr

theorem improvement (N : ℕ → ℕ) (hn : ∀ᶠ k in atTop, level k * k^4 ≤ N k) :
    Tendsto (fun k => relative k (N k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k:ℝ)^(-gain)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop gain_range.1).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => (k:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun k : ℕ => 32 * (k:ℝ)^(-gain) + 5000*(k:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (h1.const_mul 32).add (h2.const_mul 5000)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => by simp only [relative,budget]; positivity
  · filter_upwards [eventually_ge_atTop 16,hn] with k hk hN
    exact relative_bound hk hN
end RandomOT.Cost
end
end

/-! ## Tags -/
section
/-! Hidden calls consist of both children on the active path, blocks
    from the punctured leaf, one pad per gate occurrence, and check blocks.
    Different check blocks may use the same underlying root. -/
noncomputable section
open scoped Classical
namespace RandomOT.Tags
open Oracle

abbrev Tag (w : ℕ) (T U A C : Type) :=
  (T × Fin w) ⊕ (T × Fin w) ⊕ (T × U) ⊕ A ⊕ C

variable {T U A C R : Type} {w : ℕ}

def prior (t : T) (n : ℕ) (h : n ≤ w) : (T ⊕ R) ⊕ Tag w T U A C :=
  match n with
  | 0 => .inl (.inl t)
  | k+1 => .inr (.inl (t,⟨k,by omega⟩))

def rank : Tag w T U A C → ℕ
  | .inl (_,n) => n.val
  | .inr (.inl (_,n)) => n.val
  | .inr (.inr (.inl _)) => w
  | .inr (.inr (.inr _)) => 0

def parent (owner : A ⊕ C → R) : Tag w T U A C → (T ⊕ R) ⊕ Tag w T U A C
  | .inl (t,n) => prior t n n.isLt.le
  | .inr (.inl (t,n)) => prior t n n.isLt.le
  | .inr (.inr (.inl (t,_))) => prior t w le_rfl
  | .inr (.inr (.inr a)) => .inl (.inr (owner a))

lemma prior_info {t : T} {n : ℕ} {h : n ≤ w} {i : Tag w T U A C}
    (he : prior (R := R) t n h = .inr i) :
    rank i < n ∧ ∃ x, i = .inl x := by
  cases n with
  | zero => simp [prior] at he
  | succ k =>
    simp only [prior, Sum.inr.injEq] at he
    subst i
    exact ⟨Nat.lt_succ_self _,_,rfl⟩

variable (owner : A ⊕ C → R)

def forest (w : ℕ) (T U : Type) : Forest (Tag w T U A C) (T ⊕ R) where
  parent := parent owner
  rank := rank
  earlier i j h := by
    rcases i with ⟨t,n⟩|⟨t,n⟩|⟨t,u⟩|a
    · exact (prior_info h).1
    · exact (prior_info h).1
    · exact (prior_info h).1
    · contradiction

theorem exposed (a : (T × Fin w) ⊕ (T × U) ⊕ A ⊕ C) :
    (forest owner w T U).Leaf (.inr a) := by
  intro i hi
  have h : ∃ x, (Sum.inr a : Tag w T U A C) = .inl x := by
    rcases i with ⟨t,n⟩|⟨t,n⟩|⟨t,u⟩|b
    · exact (prior_info hi).2
    · exact (prior_info hi).2
    · exact (prior_info hi).2
    · contradiction
  simp at h

def slot (w : ℕ) (T U A C : Type) : A ↪ Tag w T U A C where
  toFun a := .inr (.inr (.inr (.inl a)))
  inj' := by intro a b h; simpa using h

theorem gate_terminal (a : A) : (forest owner w T U).Leaf (slot w T U A C a) :=
  exposed owner _

theorem count [Fintype T] [Fintype U] [Fintype A] [Fintype C] :
    Fintype.card (Tag w T U A C) =
      Fintype.card T * (2*w + Fintype.card U) + Fintype.card A + Fintype.card C := by
  simp [Tag]
  ring

end RandomOT.Tags
end
end

/-! ## TaggedTree -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Tags
open Oracle RandomOT.Tree

variable {T U A C R L : Type} {w : ℕ} (owner : A ⊕ C → R)
  (t : T) (b : ℕ → B) (away : Children L) (r : T ⊕ R → Key L)
  (o : Tag w T U A C × Key L → Key L)

/-- All tags off the active path may be fixed in advance. -/
def children : Children L := fun n y a key =>
  if h : n < w then
    if y = path b n then
      if a = b n then o (.inl (t,⟨n,h⟩),key)
      else o (.inr (.inl (t,⟨n,h⟩)),key)
    else away n y a key
  else away n y a key

def actual : Levels L := nodes (r (.inl t)) (children t b away o)

def sibling (u : Tag w T U A C → Key L) (i : Fin w) :=
  u (.inr (.inl (t,i)))

def shown (s : Fin w → Key L) : Levels L
  | 0, _ => 0
  | n+1, y =>
    if h : n < w then
      if prev y = path b n then s ⟨n,h⟩
      else away n (prev y) (y (Fin.last n)) (shown s n (prev y))
    else 0

theorem active (n : ℕ) (hn : n ≤ w) :
    actual t b away r o n (path b n) =
      Sum.elim r ((forest owner w T U).expand r o) (prior t n hn) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← push_path]
    unfold actual
    rw [nodes,prev_push,last_push]
    have hl : n < w := hn
    rw [children,dite_eq_left hl,ite_eq_left rfl,ite_eq_left rfl]
    have e := ih (Nat.le_of_lt hl)
    unfold actual at e
    rw [e,prior,Sum.elim_inr]
    change _ = (forest owner w T U).expand r o (.inl (t,⟨n,hl⟩))
    rw [← congrFun ((forest owner w T U).solution r o) (.inl (t,⟨n,hl⟩))]
    rfl

theorem offpath (n : ℕ) (hn : n ≤ w) (y : Path n) (hy : y ≠ path b n) :
    actual t b away r o n y =
      shown b away (sibling t ((forest owner w T U).expand r o)) n y := by
  induction n with
  | zero => exact False.elim (hy (funext fun i => Fin.elim0 i))
  | succ n ih =>
    have hl : n < w := hn
    rw [shown,dite_eq_left hl]
    unfold actual
    rw [nodes,children,dite_eq_left hl]
    by_cases hp : prev y = path b n
    · have hb : y (Fin.last n) ≠ b n := fun h =>
        hy ((push_prev y).symm.trans (by rw [hp,h,push_path]))
      rw [ite_eq_left hp,ite_eq_left hp,ite_eq_right hb,hp]
      have h := active owner t b away r o n hl.le
      unfold actual at h
      rw [h,sibling,← congrFun ((forest owner w T U).solution r o) (.inr (.inl (t,⟨n,hl⟩)))]
      rfl
    · rw [ite_eq_right hp,ite_eq_right hp]
      exact congrArg (away n (prev y) (y (Fin.last n))) (ih hl.le _ hp)

theorem opposite (n : Fin w) :
    total b (actual t b away r o) n.val =
    total b (shown b away (sibling t ((forest owner w T U).expand r o))) n.val :=
  total_omits _ _ _ _ (offpath owner t b away r o _ n.isLt)

theorem missing (i : U) :
    o (.inr (.inr (.inl (t,i))),actual t b away r o w (path b w)) =
    (forest owner w T U).expand r o (.inr (.inr (.inl (t,i)))) := by
  rw [active owner t b away r o w le_rfl,
    ← congrFun ((forest owner w T U).solution r o) (.inr (.inr (.inl (t,i))))]
  rfl

end RandomOT.Tags
end
end

/-! ## Streams -/
section
/-! Serialization of the two independent streams used for the correction
    and verification packets. Unused bits of the last blocks are ignored. -/
noncomputable section
open scoped Classical
namespace RandomOT
namespace Oracle
variable {I L A Z V : Type} [Fintype I] [Fintype L] [Fintype A] [Fintype Z] [Fintype V]

def unused (idx : A ↪ I × L) (t : I → Key L) :=
  (Equiv.curry I L B) (restBits idx ((Equiv.curry I L B).symm t))
where
  restBits (p : A ↪ I × L) (u : I × L → B) := put p 0 u

def streams (idx : A ↪ I × L) (decode : (A → B) ≃ Z × V) (t : I → Key L) :=
  decode (read idx ((Equiv.curry I L B).symm t))

theorem stream_split [DecidableEq I] [DecidableEq L] [DecidableEq A] (idx : A ↪ I × L) (decode : (A → B) ≃ Z × V)
    (test : (I → Key L) → Z × V → ℝ) :
    (avg fun t => test (unused idx t) (streams idx decode t)) =
    avg fun t => avg fun z => avg fun v => test (unused idx t) (z,v) := by
  let c := Equiv.curry I L B
  rw [← avg_equiv c,← avg_equiv c (fun t => avg fun z => avg fun v => test (unused idx t) (z,v))]
  rw [← overwrite idx.injective (fun u => test (unused idx (c u)) (streams idx decode (c u)))]
  refine avg_congr fun u => ?_
  have he (b : A → B) : unused idx (c (put idx b u)) = unused idx (c u) := by
    simp only [unused,unused.restBits,c,Equiv.symm_apply_apply,put_put]
  have hv (b : A → B) : streams idx decode (c (put idx b u)) = decode b := by
    simp only [streams,c,Equiv.symm_apply_apply]
    exact congrArg decode (funext (put_at idx.injective b u))
  simp_rw [he,hv]
  rw [avg_equiv decode (test (unused idx (c u))),avg_prod]

end Oracle

namespace Layout
open Cost Check

def chunksFor (n k : ℕ) := n/(2*level k) + 1

def splitIndex (k : ℕ) (Y : Type) [Fintype Y] :
    Y ↪ Fin (chunksFor (Fintype.card Y) k) × Fin (2*level k) :=
  let h : Fintype.card Y ≤ Fintype.card
      (Fin (chunksFor (Fintype.card Y) k) × Fin (2*level k)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (round (a := Fintype.card Y) (show 0 < 2*level k by unfold level; positivity)).1
  (Fintype.equivFin Y).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin _).symm.toEmbedding)

abbrev CheckWidth (k N : ℕ) := All (Column k N) × Fin (k+7)
abbrev Addresses (k N : ℕ) := (Blocks k N × Chunks k × Slots k) ⊕ (FieldAt k × CheckWidth k N)
abbrev Leaves (k N : ℕ) := Fin (chunksFor (Fintype.card (Blocks k N)) k)
abbrev Tests (k N : ℕ) := FieldAt k × Fin (chunksFor (Fintype.card (CheckWidth k N)) k)
abbrev Calls (k N : ℕ) (A : Type) :=
  Tags.Tag (7^depth k) (Chunks k × Slots k) (Leaves k N) A (Tests k N)

def leafIndex (k N : ℕ) :
    (Blocks k N × Chunks k × Slots k) ↪ ((Chunks k × Slots k) × Leaves k N) × Fin (2*level k) :=
  (Equiv.prodComm _ _).toEmbedding.trans
    (((Function.Embedding.refl _).prodMap (splitIndex k (Blocks k N))).trans
      (Equiv.prodAssoc _ _ _).symm.toEmbedding)

def checkIndex (k N : ℕ) :
    (FieldAt k × CheckWidth k N) ↪ Tests k N × Fin (2*level k) :=
  ((Function.Embedding.refl _).prodMap (splitIndex k (CheckWidth k N))).trans
      (Equiv.prodAssoc _ _ _).symm.toEmbedding

def ports (k N : ℕ) (A : Type) :
    ((Chunks k × Slots k) × Leaves k N) ⊕ Tests k N ↪ Calls k N A where
  toFun
    | .inl i => .inr (.inr (.inl i))
    | .inr j => .inr (.inr (.inr (.inr j)))
  inj' := by intro a b; cases a <;> cases b <;> simp

def streamIndex (k N : ℕ) (A : Type) :
    Addresses k N ↪ Calls k N A × Fin (2*level k) :=
  ((leafIndex k N).sumMap (checkIndex k N)).trans
    ((Equiv.sumProdDistrib _ _ _).symm.toEmbedding.trans
      ((ports k N A).prodMap (Function.Embedding.refl _)))

def decodeStreams (k N : ℕ) :
    (Addresses k N → B) ≃ Sender.Tx (Column k N) (FieldAt k) (Corrections k N) :=
  let left := (Equiv.curry (Blocks k N) (Chunks k × Slots k) B).trans
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _))
  let words := ((Equiv.curry (All (Column k N)) (Fin (k+7)) B).trans
    (Equiv.arrowCongr (Equiv.refl _) (fieldBasis (s := k+7) (by omega)).symm.toEquiv)).trans
      merge.symm.toEquiv
  let right := (Equiv.curry (FieldAt k) (CheckWidth k N) B).trans
    (Equiv.arrowCongr (Equiv.refl _) words)
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (left.prodCongr right)

set_option synthInstance.maxSize 256 in
theorem uniform_streams (k N : ℕ) {A : Type} [Fintype (Calls k N A)] [DecidableEq (Calls k N A)]
    (test : (Calls k N A → KeySpace k) →
      Sender.Tx (Column k N) (FieldAt k) (Corrections k N) → ℝ) :
    (avg fun t => test (Oracle.unused (streamIndex k N A) t)
      (Oracle.streams (streamIndex k N A) (decodeStreams k N) t)) =
    avg fun t => avg fun z => avg fun v => test (Oracle.unused (streamIndex k N A) t) (z,v) :=
  Oracle.stream_split (streamIndex k N A) (decodeStreams k N) test

end Layout
end RandomOT
end
end

/-! ## Delivery -/
section
/-! Relating the choice-indexed presentation of a delivery to the
    branch-indexed random pairs. -/
noncomputable section
namespace RandomOT

variable {K N V : Type}

def pairEquiv (a : N → B) : ((N → V) × (N → V)) ≃ (N × B → V) where
  toFun uv j := if j.2 = a j.1 then uv.1 j.1 else uv.2 j.1
  invFun p := (fun j => p (j,a j),fun j => p (j,a j + 1))
  left_inv uv := by simp
  right_inv p := by
    funext j
    rcases j with ⟨j,b⟩
    dsimp only
    split
    · rename_i h; rw [h]
    · rename_i hn
      have h : a j + 1 = b := by
        rcases bcases b with h|h <;> rcases bcases (a j) with e|e <;> simp_all [badd]
      rw [h]

theorem uniform_pairs [Fintype N] [DecidableEq N] [Fintype V] (a : N → B)
    (test : (N × B → V) → ℝ) :
    (avg fun u => avg fun v => test (pairEquiv a (u,v))) = avg test := by
  rw [← avg_prod (fun z => test (pairEquiv a z))]
  exact avg_equiv (pairEquiv a) test

namespace Check.Receiver
variable {C F : Type} [Field F] [Fintype F] {d : ℕ}
  (A : Receiver K C F N V d)

/-- The real delivery is exactly the two branch hashes, with no use
    of a decoding algorithm in the honest party's address rule. -/
theorem read_pairs (e : ℕ) (f : N → B) (x : Secret K) (o : Output K N V) :
    pairEquiv (f + A.unpack e)
      (Oracle.read (A.chosen e f x) o,Oracle.read (A.other e f x) o) =
    Oracle.read (branch x (fun j k => A.bit j (A.setup.W x k).1) f) o := by
  apply (pairEquiv (f + A.unpack e)).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · refine congrArg o (Prod.ext rfl (Prod.ext rfl ?_))
    exact A.chosen_raw f x j
  · refine congrArg o (Prod.ext rfl (Prod.ext rfl ?_))
    exact A.other_raw f x j

end Check.Receiver
end RandomOT
end
end

/-! ## Correctness -/
section
/-! End-to-end correctness from complete leaf tapes. The messages are
    defined independently of both the secret and the verification choices. -/
noncomputable section
open scoped Classical
namespace RandomOT
namespace Batch
open Check

variable {I A J W C F H R : Type} [Field F] {d : ℕ}
  [Fintype I] [Fintype A] [Fintype J] [Fintype W]
  [DecidableEq A] [DecidableEq J] [DecidableEq W]
  (D : Frame I A J W)
  (pack : ((R × A) → B) ≃+ Block C F d)
  (r : R → H → I → (W → B) → B)

def allRows (k : H × J) := pack (fun w => D.table (r w.1 k.1) w.2 k.2)

def sent (U : Block C F d) : Packet R H I :=
  fun b h => D.packet (fun a => pack.symm U (b,a)) (r b h)

def missing (x : Secret (H × J)) : Packet R H I :=
  fun b h i => r b h i (label D x h i)

omit [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq J] [DecidableEq W] in
lemma all_bits (x : Secret (H × J)) :
    bits D x r (missing D r x) = r := by
  funext b h i y
  simp only [bits,missing]
  split
  · rename_i he; rw [he]
  · rfl

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
lemma parity (x : Secret (H × J)) (U : Block C F d) :
    missing D r x + pad D pack x r U = sent D pack r U := by
  funext b h i
  rw [packet,all_bits]
  rfl

theorem all_tables (hD : D.Valid) (x : Secret (H × J)) (U : Block C F d) (k : H × J) :
    completed D pack x r (sent D pack r U) k =
    allRows D pack r k + times (x k) U := by
  rw [← parity D pack r x,correlation D pack x r hD,source,all_bits]
  rfl
end Batch

namespace Layout
open Check Cost

variable {k N : ℕ} (hk : 16 ≤ k) (r : KnownBits k N)
  (a : Fin N → B) (m : Code (FieldAt k) (degree k) × Code (FieldAt k) (degree k))
  (streams : FieldAt k → B → Vec (Column k N) (FieldAt k))

def honestSetup (hk : 16 ≤ k) (r : KnownBits k N) (a : Fin N → B)
    (m : Code (FieldAt k) (degree k) × Code (FieldAt k) (degree k))
    (streams : FieldAt k → B → Vec (Column k N) (FieldAt k)) :
    Setup (Hidden k) (Column k N) (FieldAt k) (degree k) where
  W x := Batch.completed (Base.tensor (depth k)) (pack hk N) x r
    (Batch.sent (Base.tensor (depth k)) (pack hk N) r (encode k N a,m))
  packet := packets (encode k N a,m) streams
  streams := streams

def vtable (hk : 16 ≤ k) (r : KnownBits k N) :=
  Batch.allRows (Base.tensor (depth k)) (pack hk N) r

theorem raw_tables (x : Secret (Hidden k)) (i : Hidden k) :
    (honestSetup hk r a m streams).W x i =
      vtable hk r i + times (x i) (encode k N a,m) :=
  Batch.all_tables _ _ _ (Base.tensor_valid _) _ _ _

theorem always_accepts (x : Secret (Hidden k)) (ζ : FieldAt k → B)
    (p : Data (Column k N) (FieldAt k) (degree k)) :
    (honestSetup hk r a m streams).Accept p
      (honestAnswer (encode k N a,m) (vtable hk r) streams p) ζ x :=
  honest_accept _ _ _ _ _ _ rfl (raw_tables hk r a m streams x)

def readRows (k N : ℕ)
    (W : Hidden k → Block (Column k N) (FieldAt k) (degree k)) (j : Fin N) (i : Hidden k) :=
  bit k N j (W i).1

theorem address_match (x : Secret (Hidden k)) (f : Fin N → B) (j : Fin N) :
    branch x (readRows k N ((honestSetup hk r a m streams).W x)) f (j,(a+f) j) =
      (j,(a+f) j,readRows k N (vtable hk r) j) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply honest_address (u := a j) (f := f j)
  intro i
  unfold readRows
  rw [raw_tables,Prod.fst_add,map_add]
  rcases bcases (x i) with e|e
  · simp [times,e]
  · simp [times,e,bit_encode]

/-- The observer receives the entire pair vector as well as the selected
    outputs. Every joint event has the same probability as in random OT. -/
theorem random_OT (x : Secret (Hidden k))
    (test : (Fin N → B) → (Fin N × B → Payload k) → (Fin N → Payload k) → ℝ) :
    (avg fun f => avg fun o : Output (Hidden k) (Fin N) (Payload k) =>
      test (a+f) (Oracle.read (branch x (readRows k N ((honestSetup hk r a m streams).W x)) f) o)
        (fun j => o (j,(a+f) j,readRows k N (vtable hk r) j))) =
    avg fun c => avg fun pairs => test c pairs (fun j => pairs (j,c j)) := by
  let observe := fun c pairs => test c pairs (fun j => pairs (j,c j))
  have h := honest_outputs x (readRows k N ((honestSetup hk r a m streams).W x)) a observe
  refine Eq.trans ?_ h
  refine avg_congr fun f => avg_congr fun o => ?_
  exact congrArg (test _ _) (funext fun j => congrArg o (address_match hk r a m streams x f j).symm)

end Layout
end RandomOT
end
end

/-! ## PrefixLaw -/
section
/-! An adaptive preselection may determine the entire active forest and
    its embedding in the global oracle. We sum the original probability
    over possible prefix outcomes before doing any table changes. -/
noncomputable section
open scoped Classical
namespace RandomOT.Gate.Stage
open Oracle Probe

variable {I J G L X Y A : Type} {E : G → Type} [∀ g, Fintype (E g)] {slot : Sigma E ↪ I}
  (q : Probe A (Key L) X) (F : X → Forest I J) (tags : X → ((I × Key L) ↪ A))
  (S : (x : X) → Stage (F x) slot L Y A)

def prefixLog (o : A → Key L) (u : {i // (F (run o q)).Leaf i} → Key L) :=
  queries o q ∪ queries o ((S (run o q)).view u)

def prefixOut (o : A → Key L) (r : J → Key L) :=
  let x := run o q
  let t := (F x).expand r (o ∘ tags x)
  run o ((S x).raw r t)

def prefixCoin (o : A → Key L) (t : I → Key L) :=
  let x := run o q
  run o ((S x).view ((F x).reveal t))

def point (x : X) (r : J → Key L) (t : I → Key L) := tags x ∘ (F x).address r t

def patched (x : X) (o : A → Key L) (r : J → Key L) (t : I → Key L) :=
  let v := (S x).π r o t
  put (point F tags x r v) v o

def score (test : Prop → Prop) (x : X) (o : A → Key L) (r : J → Key L) (t : I → Key L) :=
  if run o q = x then win (test (run o ((S x).raw r t))) else 0

def term (test : Prop → Prop) (x : X) (o : A → Key L) (r : J → Key L) (t : I → Key L) :=
  score q F S test x (patched F tags S x o r t) r ((S x).π r o t)

def prefixBad (o : A → Key L) (r : J → Key L) (t : I → Key L) :=
  let x := run o q
  ∃ i, point F tags x r t i ∈ prefixLog q F S o ((F x).reveal t)

lemma point_stable (x : X) (o : A → Key L) (r : J → Key L) (t : I → Key L) :
    point F tags x r ((S x).π r o t) = point F tags x r t := by
  unfold point
  rw [show (F x).address r ((S x).π r o t) = _ from
    Oracle.terminal slot (F x) (S x).terminal _ r t]

lemma prefix_match (test : Prop → Prop) (o : A → Key L) (r : J → Key L) (t : I → Key L)
    (h : ¬prefixBad q F tags S o r t) :
    term q F tags S test (run o q) o r t = win (test (prefixCoin q F S o t)) := by
  let x := run o q
  let u := (F x).reveal t
  let v := (S x).π r o t
  let o' := patched F tags S x o r t
  have he (a) (ha : a ∈ prefixLog q F S o u) : o' a = o a := by
    refine put_away (a := point F tags x r v) (x := a) ?_ v o
    intro i hi
    exact h ⟨i,by change point F tags x r t i ∈ _; rw [← point_stable F tags S x o r t,hi]; exact ha⟩
  have hq : run o' q = x :=
    local_run q fun a ha => he a (Finset.mem_union_left _ ha)
  have hr : run o' ((S x).raw r v) = run o ((S x).view u) :=
    (local_run (o' := o') (o := o) ((S x).raw r v) fun a ha =>
      he a (Finset.mem_union_right _ ((S x).same_log r o t ha))).trans ((S x).same_run r o t)
  change (if run o' q = x then win (test (run o' ((S x).raw r v))) else 0) =
    win (test (run o ((S x).view u)))
  rw [ite_eq_left hq,hr]

variable [Fintype I] [Fintype J] [Fintype L] [Fintype A]

def prefixedReal := avg fun o => prob fun r => prefixOut q F tags S o r
def prefixedErased := avg fun o => prob fun t => prefixCoin q F S o t

omit [Fintype J] in
theorem score_eq (test : Prop → Prop) (x : X) (r : J → Key L) :
    (avg fun o => score q F S test x o r ((F x).expand r (o ∘ tags x))) =
    avg fun o => avg fun t => term q F tags S test x o r t := by
  have hi (t : I → Key L) : Function.Injective (point F tags x r t) :=
    (tags x).injective.comp ((F x).injective r t)
  have hun (o : A → Key L) (t : I → Key L) :
      read (point F tags x r t) o = t ↔ (F x).expand r (o ∘ tags x) = t :=
    (F x).unique r (o ∘ tags x) t
  rw [adaptive_program _ _ hi hun (fun o t => score q F S test x o r t)]
  exact avg_congr fun o => (avg_perm ((S x).π r o) _).symm

variable [Fintype X]

theorem prefix_identity (test : Prop → Prop) :
    (avg fun o => prob fun r => test (prefixOut q F tags S o r)) =
      avg fun o => avg fun r => avg fun t => ∑ x, term q F tags S test x o r t := by
  have he (o : A → Key L) (r : J → Key L) :
      win (test (prefixOut q F tags S o r)) =
        ∑ x, score q F S test x o r ((F x).expand r (o ∘ tags x)) := by
    simp [score,prefixOut]
  unfold prob
  simp_rw [he,avg_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [avg_comm,avg_comm (fun o r => avg fun t => term q F tags S test x o r t)]
  exact avg_congr (score_eq q F tags S test x)

end RandomOT.Gate.Stage
end
end

/-! ## Prefix -/
section
/-! The prefix and suffix on the erased table are charged jointly.
    The comparison uses only the term of the sum matching the observed
    prefix. The complementary test gives the other direction. -/
noncomputable section
open scoped Classical
namespace RandomOT.Gate.Stage
open Oracle Probe

variable {I J G L X Y A : Type} {E : G → Type} [∀ g, Fintype (E g)] {slot : Sigma E ↪ I}
  (q : Probe A (Key L) X) (F : X → Forest I J) (tags : X → ((I × Key L) ↪ A))
  (S : (x : X) → Stage (F x) slot L Y A)
  [Fintype I] [Fintype J] [Fintype L] {Q : ℕ}

lemma prefix_bad_bound (hq : ∀ o u, (prefixLog q F S o u).card ≤ Q) (o : A → Key L) :
    (avg fun r => prob fun t => prefixBad q F tags S o r t) ≤
      (Fintype.card I : ℝ) * Q / 2^Fintype.card L := by
  let x := run o q
  let D := fun u => (prefixLog q F S o u).preimage (tags x) (tags x).injective.injOn
  have hd (u) : (D u).card ≤ Q := by
    refine le_trans ?_ (hq o u)
    exact Finset.card_le_card_of_injOn (tags x)
      (fun _ h => Finset.mem_preimage.mp h) (tags x).injective.injOn
  have he (r : J → Key L) (t : I → Key L) :
      prefixBad q F tags S o r t ↔ ∃ i, (F x).address r t i ∈ D ((F x).reveal t) := by
    simp only [prefixBad,point,Function.comp_apply,D,Finset.mem_preimage,x]
  have hh := hidden_hits (F x) D hd
  simp only [prob,he]
  simpa [prob,Key,B,ZMod.card] using hh

variable [Fintype X]

omit [Fintype I] [Fintype J] [Fintype L] in
lemma prefix_ineq (test : Prop → Prop) (o : A → Key L) (r : J → Key L) (t : I → Key L) :
    win (test (prefixCoin q F S o t)) ≤
      (∑ x, term q F tags S test x o r t) + win (prefixBad q F tags S o r t) := by
  have hnn (x) : 0 ≤ term q F tags S test x o r t := by
    unfold term score
    split
    · exact win_nonneg _
    · exact le_rfl
  by_cases h : prefixBad q F tags S o r t
  · rw [show win (prefixBad q F tags S o r t) = 1 by simp [win,h]]
    exact (win_le _).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hnn _))
  · rw [← prefix_match q F tags S test o r t h]
    exact (Finset.single_le_sum (f := fun x => term q F tags S test x o r t)
      (fun _ _ => hnn _) (Finset.mem_univ _)).trans (le_add_of_nonneg_right (win_nonneg _))

variable [Fintype A]

lemma prefix_upper (hq : ∀ o u, (prefixLog q F S o u).card ≤ Q) (test : Prop → Prop) :
    (avg fun o => prob fun t => test (prefixCoin q F S o t)) -
    (avg fun o => prob fun r => test (prefixOut q F tags S o r)) ≤
      (Fintype.card I : ℝ) * Q / 2^Fintype.card L := by
  rw [prefix_identity,sub_le_iff_le_add',show (avg fun o => prob fun t => test (prefixCoin q F S o t))
    = (avg fun o => avg fun _ : J → Key L => prob fun t => test (prefixCoin q F S o t)) from by
      simp only [avg_const]]
  have h := avg_mono fun o => avg_mono fun r => avg_mono fun t => prefix_ineq q F tags S test o r t
  simp only [avg_add] at h
  exact h.trans (add_le_add le_rfl (avg_le (prefix_bad_bound q F tags S hq)))

theorem prefixed_security (hq : ∀ o u, (prefixLog q F S o u).card ≤ Q) :
    |prefixedReal q F tags S - prefixedErased q F S| ≤
      (Fintype.card I : ℝ) * Q / 2^Fintype.card L := by
  have h₀ := prefix_upper q F tags S hq id
  have h₁ := prefix_upper q F tags S hq (fun p => ¬p)
  simp only [prob_complement,avg_sub,avg_const] at h₁
  simp only [id_eq] at h₀
  unfold prefixedReal prefixedErased
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁]

end RandomOT.Gate.Stage
end
end

/-! ## SenderHistory -/
section
/-! The sender may query the output oracle after receiving the masked
    packets. Its choice of the second nonce can depend on those queries. -/
noncomputable section
open scoped Classical
namespace RandomOT.Check
open Sender Probe
abbrev OutputRows (H K N V : Type) := H → Output K N V

structure SenderSession (K C F N P V H X Y : Type) [Field F] [AddCommGroup P] (d : ℕ) where
  pre : Probe H (OutputRows H K N V) X
  setup : X → {S : Sender K C F N P V d // S.Correlated}
  afterPackets : X → Tx C F P → Probe H (OutputRows H K N V) Y
  challenge : X → Tx C F P → Y → Data C F d
  flip : X → Tx C F P → Y → N → B
  beta : X → Tx C F P → Y → H
  test : X → Tx C F P → Y → H → Answer K F → (H → OutputRows H K N V) →
    (N → B) → (N × B → V) → Prop

namespace SenderSession
variable {K C F N P V H X Y : Type} [Field F] [AddCommGroup P] {d : ℕ}
  (R : SenderSession K C F N P V H X Y d)

def history (t : Tx C F P) :=
  bind R.pre fun x => bind (R.afterPackets x t) fun y => Probe.ret (x,y)

lemma history_run (o : H → OutputRows H K N V) (t : Tx C F P) :
    run o (R.history t) = (run o R.pre,run o (R.afterPackets (run o R.pre) t)) := by
  rw [history,run_bind,run_bind,run]

def atState (x : X) (choose : Tx C F P → Y) : Sender K C F N P V d :=
  { (R.setup x).val with
    challenge := fun c D => R.challenge x (c,D) (choose (c,D))
    flip := fun c D => R.flip x (c,D) (choose (c,D)) }

def adr (t : Tx C F P) (s : X × Y) := (R.atState s.1 (fun _ => s.2)).address t.1 t.2

lemma adr_inj (t : Tx C F P) (s : X × Y) : Function.Injective (R.adr t s) :=
  Sender.injective _ _ _

/-- Freeze the entire table while making the substitutions for the two
    packet masks and the two polynomial masks. Both dummy arguments in
    observe are ignored. The real response uses the actual oracle at α,β. -/
def frozen (o : H → OutputRows H K N V) (α : H) : Sender K C F N P V d :=
  let x := run o R.pre
  let choose := fun t => run o (R.afterPackets x t)
  { R.atState x choose with
    observe := fun c D r _ a _ =>
      let t := (c,D)
      let y := choose t
      R.test x t y α r o a (Oracle.read (R.adr t (x,y)) (o α (R.beta x t y))) }

lemma correlated (o : H → OutputRows H K N V) (α : H) : (R.frozen o α).Correlated :=
  (R.setup (run o R.pre)).property

variable [Fintype F] [Fintype C] [Fintype N] [DecidableEq N]

def observe (t : Tx C F P) (s : X × Y) (α : H) (o : H → OutputRows H K N V)
    (pairs : N × B → V) :=
  avg fun a => prob fun z : Code F (d+d) =>
    R.test s.1 t s.2 α ((R.atState s.1 (fun _ => s.2)).reconstruct t.1 t.2 z.val) o a pairs

def natural (t : Tx C F P) (s : X × Y) (α : H) (o : H → OutputRows H K N V) :=
  R.observe t s α o (Oracle.read (R.adr t s) (o α (R.beta s.1 t s.2)))

variable [Fintype V]

def program (t : Tx C F P) (s : X × Y) (α : H) (o : H → OutputRows H K N V) :=
  let β := R.beta s.1 t s.2
  avg fun pairs =>
    let cell := Oracle.put (R.adr t s) pairs (o α β)
    R.observe t s α (Function.update o α (Function.update (o α) β cell)) pairs

/-- The natural experiment, without any dummy draws. -/
def play (o : H → OutputRows H K N V) (α : H) (a : N → B) (m : Code F d × Code F d)
    (t : Tx C F P) :=
  let x := run o R.pre
  let A := (R.setup x).val
  let U : Block C F d := (A.encode a,m)
  let msg := (t.1 + A.pad U,packets U (A.streams t.2))
  let y := run o (R.afterPackets x msg)
  let p := R.challenge x msg y
  let r := honestAnswer U (A.source t.1) (A.streams t.2) p
  R.test x msg y α r o (a + R.flip x msg y)
    (Oracle.read (R.adr msg (x,y)) (o α (R.beta x msg y)))

variable [Nonempty V] [Fintype K] [DecidableEq K] [Fintype P]

theorem mask_first [CharP F 2] (o : H → OutputRows H K N V) (α : H) :
    (avg fun a => avg fun m => prob (R.play o α a m)) =
    avg fun t => R.natural t (run o (R.history t)) α o := by
  have h := Sender.security (R.frozen o α) (R.correlated o α)
  unfold Sender.real Sender.actual Sender.simulated Sender.programmed prob at h
  simp only [frozen,avg_const] at h
  simp_rw [history_run]
  exact h

end SenderSession
end RandomOT.Check
end
end

/-! ## SenderSession -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Check.SenderSession
open Sender Oracle Probe

variable {K C F N P V H X Y : Type} [Field F] [AddCommGroup P] {d Q : ℕ}
  (R : SenderSession K C F N P V H X Y d)
  [Fintype F] [Fintype C] [Fintype N] [DecidableEq N]
  [Fintype V] [Nonempty V] [Fintype K] [DecidableEq K]
  [Fintype H] [Nonempty H]

omit [Nonempty H] in
theorem final_cell (t : Tx C F P) (s : X × Y) (α : H) (o : H → OutputRows H K N V) :
    (avg fun row => R.natural t s α (Function.update o α row)) =
      avg fun row => R.program t s α (Function.update o α row) := by
  let β := R.beta s.1 t s.2
  rw [← one_cell β (fun row => R.natural t s α (Function.update o α row)),
    ← one_cell β (fun row => R.program t s α (Function.update o α row))]
  refine avg_congr fun row => ?_
  unfold β
  simp only [natural,program,Function.update_self,Function.update_idem]
  exact (Oracle.program (R.adr_inj t s) (fun cell =>
    R.observe t s α (Function.update o α (Function.update row (R.beta s.1 t s.2) cell)))).symm

theorem fresh (t : Tx C F P) (hq : ∀ o, (queries o (R.history t)).card ≤ Q) :
    |before (R.history t) (R.natural t) - before (R.history t) (R.program t)| ≤
      2*(Q:ℝ) / Fintype.card H := by
  rw [← add_zero (2*(Q:ℝ) / Fintype.card H)]
  refine transfer _ _ _ hq ?_ ?_ ?_
  · exact fun _ _ _ => avg_interval fun _ => prob_interval _
  · exact fun _ _ _ => avg_interval fun _ => avg_interval fun _ => prob_interval _
  · intro s α o
    rw [final_cell,sub_self,abs_zero]

variable [Fintype P]

set_option synthInstance.maxSize 256

def real := avg fun o => avg fun α => avg fun a => avg fun m => prob (R.play o α a m)

def ideal := avg fun t => before (R.history t) (R.program t)

/-- The first nonce is chosen privately, and the adversary chooses the
    second nonce after seeing all packets. The ideal experiment makes
    only the prescribed output assignments at the selected nonce pair. -/
theorem security [CharP F 2] (hq : ∀ t o, (queries o (R.history t)).card ≤ Q) :
    |R.real - R.ideal| ≤ 2*(Q:ℝ)/Fintype.card H := by
  have h : R.real = avg fun t => before (R.history t) (R.natural t) := by
    unfold real before
    simp_rw [R.mask_first]
    rw [avg_comm (fun t o => avg fun α => R.natural t (run o (R.history t)) α o)]
    exact avg_congr fun o => avg_comm _
  rw [h,ideal]
  exact (abs_avg_sub fun t => R.fresh t (hq t)).trans (avg_const _).le

end RandomOT.Check.SenderSession
end
end

/-! ## CostCompose -/
section
/-! Compose games by common experiments. Each constructor gives exact
endpoints, with fresh coins and answers averaged explicitly. The caller
must identify each shared intermediate law in the two representations. -/
noncomputable section
open scoped Classical
namespace RandomOT.Analysis
open Layout Cost Check
variable {k N P Q : ℕ}
abbrev Out (k N : ℕ) := Output (Hidden k) (Fin N) (Payload k)
abbrev Rows (k N : ℕ) := KeySpace k → Out k N
abbrev Table (k N : ℕ) := KeySpace k → Rows k N

def sendModel (hk : 16 ≤ k) (b : Secret (Hidden k) × KnownBits k N × SenderAt k N) :
    {A : SenderAt k N // A.Correlated} :=
  ⟨sender hk b.1 b.2.1 b.2.2,sender_valid hk b.1 b.2.1 b.2.2⟩

def recvModel (b : {A : ReceiverAt k N // (receiver A).Limited Q}) :
    {A : ReceiverAt k N // A.Limited Q} := ⟨receiver b.1,b.2⟩

abbrev SenderRun (k N : ℕ) (X Y : Type) :=
  SenderSession (Hidden k) (Column k N) (FieldAt k) (Fin N) (Corrections k N) (Payload k)
    (KeySpace k) X Y (degree k)

def runModel {X Y : Type} (hk : 16 ≤ k) (R : SenderRun k N X Y)
    (seeds : X → Secret (Hidden k) × KnownBits k N × SenderAt k N) : SenderRun k N X Y :=
  { R with setup := fun x => sendModel hk (seeds x) }

set_option synthInstance.maxSize 256
inductive Hop (hk : 16 ≤ k) (N P Q : ℕ) : ℝ → ℝ → Prop
| same (a : ℝ) : Hop hk N P Q a a
| mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (a b : Ω → ℝ)
    (h : ∀ u, Hop hk N P Q (a u) (b u)) : Hop hk N P Q (avg a) (avg b)
| hide {X H : Type} [Fintype H] [Nonempty H]
    (hc : Fintype.card H = Fintype.card (KeySpace k)) (q : H → Probe (H) (H) X)
    (f : H → X → H → (H → H) → ℝ)
    (hq : ∀ b o, (Probe.queries o (q b)).card ≤ Q)
    (hi : ∀ b x a o, f b x a o ∈ Set.Icc (0:ℝ) 1) :
    Hop hk N P Q (Commit.hashed q f) (Commit.delayed q f)
| opening {X H : Type} [Fintype H] [Nonempty H]
    (hc : Fintype.card H = Fintype.card (KeySpace k)) (p : Probe (H) (H) (H × X))
    (u : X → Probe (H) (H) (H))
    (hq : ∀ o, (Commit.reads p u o).card ≤ Q)
    (f g : (H → H) → ℝ) (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ o, g o ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ o, (o (Commit.opening p u o) = (Probe.run o p).1 →
       Commit.extract p o = some (Commit.opening p u o)) → f o = g o) :
    Hop hk N P Q (avg f) (avg g)
| erase {I J G X L : Type} [Fintype L] [Fintype I] [Fintype J] {E : G → Type} [∀ g, Fintype (E g)]
    (hl : Fintype.card L = 2*level k) (F : Oracle.Forest I J) (slot : Sigma E ↪ I)
    (S : Gate.Stage F slot L X)
    (hp : Fintype.card I ≤ P)
    (hq : ∀ u o, (Probe.queries o (S.view u)).card ≤ P+Q) :
    Hop hk N P Q (Oracle.expandedGame F S.raw) (Oracle.erasedGame F S.view)
| prefixed {I J G L X Y A : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype X] [Fintype A]
    {E : G → Type} [∀ g, Fintype (E g)] (hl : Fintype.card L = 2*level k)
    (slot : Sigma E ↪ I) (q : Probe A (Key L) X) (F : X → Oracle.Forest I J)
    (tags : X → ((I × Key L) ↪ A)) (S : (x : X) → Gate.Stage (F x) slot L Y A)
    (hp : Fintype.card I ≤ P) (hq : ∀ o u, (Gate.Stage.prefixLog q F S o u).card ≤ P+Q) :
    Hop hk N P Q (Gate.Stage.prefixedReal q F tags S) (Gate.Stage.prefixedErased q F S)
| receiverGame {X : Type} (sel : X → KeySpace k → KeySpace k)
    (b : X → KeySpace k → Table k N → {A : ReceiverAt k N // (receiver A).Limited Q})
    (q : Probe (KeySpace k) (Rows k N) X)
    (hq : ∀ o, (Probe.queries o q).card ≤ Q) :
    Hop hk N P Q
      (Oracle.staged sel (fun x h o => recvModel (b x h o)) q
        (fun a => a.val.realSlice (fieldSize k/4)))
      (Oracle.staged sel (fun x h o => recvModel (b x h o)) q
        (fun a => a.val.idealSlice (fieldSize k/4)))
| session {X Y : Type} (R : SenderRun k N X Y)
    (seeds : X → Secret (Hidden k) × KnownBits k N × SenderAt k N)
    (hq : ∀ t o, (Probe.queries o (R.history t)).card ≤ Q) :
    Hop hk N P Q (runModel hk R seeds).real (runModel hk R seeds).ideal
| senderGame {X : Type} (sel : X → KeySpace k → KeySpace k)
    (b : X → KeySpace k → Table k N → Secret (Hidden k) × KnownBits k N × SenderAt k N)
    (q : Probe (KeySpace k) (Rows k N) X)
    (hq : ∀ o, (Probe.queries o q).card ≤ Q) :
    Hop hk N P Q
      (Oracle.staged sel (fun x h o => sendModel hk (b x h o)) q (fun a => a.val.realSlice))
      (Oracle.staged sel (fun x h o => sendModel hk (b x h o)) q (fun a => a.val.idealSlice))

def securityError (k : ℕ) := (12:ℝ) / 2^(6*(level k / 4))

set_option maxHeartbeats 470000 in
lemma bound {a b : ℝ} {hk : 16 ≤ k} (hp : 1 ≤ P)
    (hP : (P:ℝ) ≤ 2^(level k/4)) (hQ : (Q:ℝ) ≤ 2^(level k/4))
    (h : Hop hk N P Q a b) : |a-b| ≤ securityError k := by
  have hb := schedule_error (C:=2) hk (by norm_num) (by positivity) (by positivity) hP hQ
  have hc := (parameters hk).2.2.2.2.2.2.2.2
  have hkey : (Fintype.card (KeySpace k) : ℝ) = 2^(8*(level k/4)) := by
    rw [key_count,show 2*level k = 8*(level k/4) by omega]
    norm_cast
  have hn : (0:ℝ) ≤ (Q:ℝ)/2^secret k + verifyLoss (secret k) (fieldSize k)
      (degree k) (fieldSize k/8) := by unfold verifyLoss pairLoss; positivity
  have hv : 2 * ((P:ℝ)+Q)^2 / (Fintype.card (KeySpace k) : ℝ) +
      ((Q:ℝ)/2^secret k + verifyLoss (secret k) (fieldSize k) (degree k) (fieldSize k/8))
      ≤ securityError k := by
    rw [hkey]
    unfold verifyLoss pairLoss securityError
    unfold loss at hb
    linarith only [hb]
  have hbase := le_trans (le_add_of_nonneg_right hn) hv
  have hs : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : 2*(Q:ℝ) / Fintype.card (KeySpace k) ≤
      2*((P:ℝ)+Q)^2/Fintype.card (KeySpace k) := by
    gcongr
    nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) Q]
  induction h with
  | same a => simp [securityError]; positivity
  | mean a b _ ih => exact (abs_avg_sub ih).trans (avg_const _).le
  | hide hc q f hq hi =>
    have he := Commit.hide_nonce q f hq hi
    rw [hc] at he
    exact he.trans (le_trans (div_le_div_of_nonneg_right
       (by nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) Q]) (by positivity)) hbase)
  | opening hc p u hq f g hf hg h =>
    have he := Commit.extract_change (f:=f) (g:=g) p u hq hf hg h
    rw [hc] at he
    exact he.trans (le_trans (div_le_div_of_nonneg_right
       (by nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) Q]) (by positivity)) hbase)
  | erase hl F slot S hI hq =>
    have he := S.security hq
    rw [hl] at he
    have hv' : (2:ℝ)^(2*level k) = Fintype.card (KeySpace k) := by rw [key_count]; norm_cast
    rw [hv'] at he
    refine he.trans (le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hbase)
    push_cast
    have hi := (Nat.cast_le (α:=ℝ)).mpr hI
    nlinarith only [hi,hs,Nat.cast_nonneg (α:=ℝ) Q]
  | prefixed hl slot q F tags S hI hq =>
    have he := Gate.Stage.prefixed_security q F tags S hq
    rw [hl] at he
    have hv' : (2:ℝ)^(2*level k) = Fintype.card (KeySpace k) := by rw [key_count]; norm_cast
    rw [hv'] at he
    refine he.trans (le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hbase)
    push_cast
    have hi := (Nat.cast_le (α:=ℝ)).mpr hI
    nlinarith only [hi,hs,Nat.cast_nonneg (α:=ℝ) Q]
  | receiverGame sel b q hq =>
    have hd := (parameters hk).2.2.1
    have hu := (parameters hk).2.2.2.1
    have size : degree k + 2 * (fieldSize k/4) ≤ Fintype.card (FieldAt k) := by
      rw [field_count hk]
      omega
    have h0 := Receiver.full_security sel (fun x h o => recvModel (b x h o)) q hq hd
      (show 2 * (fieldSize k / 8) ≤ fieldSize k/4 by omega) size
    rw [hidden_count,field_count hk] at h0
    exact h0.trans ((add_le_add h2 le_rfl).trans hv)
  | session R seeds hq =>
    exact (SenderSession.security (runModel hk R seeds) (Q:=Q) hq).trans (h2.trans hbase)
  | senderGame sel b q hq =>
    exact (Sender.full_security sel (fun x h o => sendModel hk (b x h o)) q hq).trans (h2.trans hbase)

theorem compose {a b c d : ℝ} {hk : 16 ≤ k} (hp : 1 ≤ P)
    (hP : (P:ℝ) ≤ 2^(level k/4)) (hQ : (Q:ℝ) ≤ 2^(level k/4))
    (h₁ : Hop hk N P Q a b) (h₂ : Hop hk N P Q b c) (h₃ : Hop hk N P Q c d) :
    |a-d| ≤ 36 / 2^(6*(level k/4)) ∧
      budget k N ≤ 32 * ((N:ℝ)*level k / (k:ℝ)^exponent) +
        5000 * (level k:ℝ)^2 * (k:ℝ)^(5/2:ℝ) := by
  refine ⟨?_,traffic hk⟩
  have hu := bound hp hP hQ h₁
  have hv := bound hp hP hQ h₂
  have hw := bound hp hP hQ h₃
  unfold securityError at hu hv hw
  calc
    _ ≤ |a-b| + (|b-c| + |c-d|) :=
      (abs_sub_le a b d).trans (add_le_add le_rfl (abs_sub_le b c d))
    _ ≤ _ := (add_le_add hu (add_le_add hv hw)).trans_eq (by ring)
end RandomOT.Analysis
end
end

/-! ## JointSender -/
section
/-! Finite execution semantics against a corrupt sender. The same deterministic
    event has three query-tree presentations, one for each random oracle domain.
    Both coherence conditions below are pointwise on tapes. In particular
    neither condition compares distributions or presupposes indistinguishability. -/
noncomputable section
open scoped Classical
namespace RandomOT.Analysis.Bob
open Cost Layout Check
set_option synthInstance.maxSize 512
set_option maxHeartbeats 170000
variable {k N P Q : ℕ}
variable {I J L G A X Y D U V T : Type} {E : G → Type} [∀ g, Fintype (E g)]
variable [Fintype I] [Fintype J] [Fintype L] [Fintype X] [Fintype A]
local instance (priority := 2400) dec (k : ℕ) : DecidableEq (KeySpace k) :=
  Classical.typeDecidableEq _
abbrev CT (k : ℕ) := KeySpace k → KeySpace k
abbrev SigmaC (k : ℕ) := CT k × KeySpace k
abbrev Masks (k : ℕ) := Code (FieldAt k) (degree k) × Code (FieldAt k) (degree k)
abbrev Coins (k N : ℕ) := Table k N × (Fin N → B) × Masks k
abbrev Randoms (A I L : Type) := (A → Key L) × (I → Key L)
abbrev Packet (k N : ℕ) := Sender.Tx (Column k N) (FieldAt k) (Corrections k N)

structure Wire (I J L A X Y : Type) {G : Type} (E : G → Type) [∀ g, Fintype (E g)]
    (P Q : ℕ) where
  slot : Sigma E ↪ I
  q : Probe A (Key L) X
  F : X → Oracle.Forest I J
  tags : X → ((I × Key L) ↪ A)
  S : (x : X) → Gate.Stage (F x) slot L Y A
  limited : ∀ o u, (Gate.Stage.prefixLog q F S o u).card ≤ P+Q

namespace Wire
variable (W : Wire I J L A X Y E P Q)
def real := Gate.Stage.prefixedReal W.q W.F W.tags W.S
def erase (r : Randoms A I L) := Gate.Stage.prefixCoin W.q W.F W.S r.1 r.2
theorem step {hk : 16 ≤ k} (hl : Fintype.card L = 2 * level k)
    (hp : Fintype.card I ≤ P) :
    Hop hk N P Q W.real (prob W.erase) := by
  unfold prob
  rw [avg_prod]
  exact Hop.prefixed hl W.slot W.q W.F W.tags W.S hp W.limited
end Wire

structure Digest (k Q : ℕ) (D : Type) where
  q : KeySpace k → Probe (KeySpace k) (KeySpace k) D
  finish : KeySpace k → D → KeySpace k → CT k → Prop
  limited : ∀ b o, (Probe.queries o (q b)).card ≤ Q

namespace Digest
variable (d : Digest k Q D)
def view (c : CT k) (b α : KeySpace k) (t : CT k) :=
  d.finish b (Probe.run c (d.q b)) α t
def honest (s : SigmaC k) := d.view s.1 (s.1 s.2) s.2 s.1
def delayed (s : SigmaC k) (α : KeySpace k) :=
  d.view s.1 s.2 α (Function.update s.1 α s.2)
theorem step {hk : 16 ≤ k} :
    Hop hk N P Q (prob d.honest) (avg fun s => prob (d.delayed s)) := by
  unfold prob
  rw [avg_prod,avg_prod (fun s => avg fun a => win (d.delayed s a))]
  exact Hop.hide (H:=KeySpace k) (X:=D) rfl d.q (fun b x a c => win (d.finish b x a c)) d.limited
    (fun _ _ _ _ => ⟨win_nonneg _,win_le _⟩)
end Digest

structure Packets (hk : 16 ≤ k) (N Q : ℕ) (U V : Type) where
  R : SenderRun k N U V
  seeds : U → Secret (Hidden k) × KnownBits k N × SenderAt k N
  limited : ∀ t o, (Probe.queries o (R.history t)).card ≤ Q

lemma avg_compare {W : Type} {a b : Fintype W} {f g : W → ℝ}
    (h : ∀ x, f x = g x) : @avg _ a f = @avg _ b g := by
  rw [Subsingleton.elim a b, funext h]

lemma reorder {K C F N P V H X Y : Type} [Field F] [AddCommGroup P] {d : ℕ}
    (R : SenderSession K C F N P V H X Y d)
    [Fintype F] [Fintype C] [Fintype N] [DecidableEq N]
    [Fintype V] [Fintype K] [DecidableEq K] [Fintype H] [Fintype P]
    [ot : Fintype (H → OutputRows H K N V)] [pt : Fintype (Sender.Tx C F P)]
    [mt : Fintype (Code F d × Code F d)] :
    (avg fun w : (H → OutputRows H K N V) × (N → B) × (Code F d × Code F d) =>
      avg fun α => prob (R.play w.1 α w.2.1 w.2.2)) = R.real := by
  unfold SenderSession.real
  rw [avg_prod]
  unfold prob
  apply avg_compare
  intro o
  rw [avg_comm]
  refine avg_congr fun α => ?_
  rw [avg_prod]
  refine avg_congr fun a => ?_
  apply avg_compare
  intro m
  apply avg_compare
  intro p
  rfl

namespace Packets
variable {hk : 16 ≤ k} (d : Packets hk N Q U V)
def game := runModel hk d.R d.seeds
def play (w : Coins k N) (α : KeySpace k) (t : Packet k N) :=
  d.game.play w.1 α w.2.1 w.2.2 t
theorem step :
    Hop hk N P Q (avg fun w => avg fun α => prob (d.play w α)) d.game.ideal := by
  suffices h : (avg fun w => avg fun α => prob (d.play w α)) = d.game.real by
    rw [h]
    exact Hop.session d.R d.seeds d.limited
  exact reorder d.game
end Packets

variable [Fintype T]
/-- Use actual, disjoint coordinates from the terminal blocks. -/
structure Run (hk : 16 ≤ k) (N P Q : ℕ) (I J L A X Y D U V T : Type) {G : Type}
    (E : G → Type) [∀ g, Fintype (E g)] [Fintype L] [Fintype I] where
  hl : Fintype.card L = 2*level k
  hp : Fintype.card I ≤ P
  idx : T ↪ I × L
  decode : (T → B) ≃ Packet k N
  wire : Coins k N → SigmaC k → Wire I J L A X Y E P Q
  digest : Coins k N → Randoms A I L → Digest k Q D
  packet : Randoms A I L → SigmaC k → Packets hk N Q U V
  first : ∀ w s r, (wire w s).erase r ↔ (digest w r).honest s
  second : ∀ w r s α, (digest w r).delayed s α ↔
    (packet (r.1, Oracle.unused idx r.2) s).play w α (Oracle.streams idx decode r.2)

namespace Run
variable {hk : 16 ≤ k} (B₀ : Run hk N P Q I J L A X Y D U V T E)
def real := avg fun w => avg fun s => (B₀.wire w s).real
def afterSetup := avg fun w => avg fun r => prob (B₀.digest w r).honest
def afterDigest := avg fun w => avg fun r => avg fun s => prob ((B₀.digest w r).delayed s)
def ideal := avg fun o => avg fun t => avg fun s =>
  (B₀.packet (o, Oracle.unused B₀.idx t) s).game.ideal

omit [Fintype T] in
theorem setup_step : Hop hk N P Q B₀.real B₀.afterSetup := by
  unfold real afterSetup
  apply Hop.mean
  intro w
  rw [show (avg fun r => prob (B₀.digest w r).honest) =
      avg fun s => prob (B₀.wire w s).erase from by
    unfold prob
    rw [avg_comm]
    exact avg_congr fun s => avg_congr fun r => congrArg win (propext (B₀.first w s r).symm)]
  exact Hop.mean _ _ fun s => (B₀.wire w s).step B₀.hl B₀.hp

omit [Fintype J] [Fintype X] [Fintype T] in
theorem digest_step : Hop hk N P Q B₀.afterSetup B₀.afterDigest := by
  exact Hop.mean _ _ fun w => Hop.mean _ _ fun r => (B₀.digest w r).step

omit [Fintype J] [Fintype X] [Fintype A] in
theorem split (w : Coins k N) (o : A → Key L) (s : SigmaC k) (α : KeySpace k) :
    (avg fun t => win ((B₀.digest w (o,t)).delayed s α)) =
      avg fun t => prob ((B₀.packet (o,Oracle.unused B₀.idx t) s).play w α) := by
  let test := fun u p => win ((B₀.packet (o,u) s).play w α p)
  apply Eq.trans _ (Eq.trans (Oracle.stream_split B₀.idx B₀.decode test)
    (avg_congr fun t => (avg_prod (test (Oracle.unused B₀.idx t))).symm))
  exact avg_congr fun t => congrArg win (propext (B₀.second w (o,t) s α))

omit [Fintype J] [Fintype X] in
theorem packet_step : Hop hk N P Q B₀.afterDigest B₀.ideal := by
  unfold afterDigest ideal
  simp_rw [avg_prod (Ω := A → Key L) (Y := I → Key L)]
  rw [avg_comm]
  apply Hop.mean
  intro o
  let f := fun w t s α => win ((B₀.digest w (o,t)).delayed s α)
  let g := fun w t s α => prob ((B₀.packet (o, Oracle.unused B₀.idx t) s).play w α)
  have order : (avg fun w => avg fun t => avg fun s => avg (f w t s)) =
      avg fun t => avg fun s => avg fun w => avg (g w t s) := by
    rw [avg_comm,avg_comm (fun t s => avg fun w => avg (g w t s))]
    refine Eq.trans (avg_congr fun t => avg_comm (fun w s => avg (f w t s))) ?_
    rw [avg_comm]
    refine avg_congr fun s => ?_
    rw [avg_comm,avg_comm (fun t w => avg (g w t s))]
    refine avg_congr fun w => ?_
    rw [avg_comm,avg_comm (fun t α => g w t s α)]
    exact avg_congr (B₀.split w o s)
  change Hop hk N P Q (avg fun w => avg fun t => avg fun s => avg (f w t s)) _
  rw [order]
  exact Hop.mean _ _ fun t => Hop.mean _ _ fun s =>
    (B₀.packet (o, Oracle.unused B₀.idx t) s).step

theorem security (hp : 1 ≤ P)
    (hP : (P:ℝ) ≤ 2^(level k/4)) (hQ : (Q:ℝ) ≤ 2^(level k/4)) :
    |B₀.real-B₀.ideal| ≤ 36 / 2^(6*(level k/4)) ∧
      budget k N ≤ 32 * ((N:ℝ)*level k / (k:ℝ)^exponent) +
        5000 * (level k:ℝ)^2 * (k:ℝ)^(5/2:ℝ) :=
  compose hp hP hQ B₀.setup_step B₀.digest_step B₀.packet_step
end Run
end RandomOT.Analysis.Bob
end
end

/-! ## JointProbe -/
section
/-! A single classical observer can interleave commitment and output
    queries. Fixing one table turns its remaining queries into the other
    table's query tree. Each compilation preserves the run pointwise. -/
noncomputable section
open scoped Classical
namespace RandomOT
namespace Probe
variable {A D V W X Y : Type}

def map (f : X → Y) (p : Probe A V X) := bind p (fun x => .ret (f x))

lemma run_map (o : A → V) (f : X → Y) (p : Probe A V X) :
    run o (map f p) = f (run o p) := by rw [map,run_bind,run]

lemma log_map (o : A → V) (f : X → Y) (p : Probe A V X) :
    queries o (map f p) = queries o p := by rw [map,log_bind,queries,Finset.union_empty]

def compile (step : A → Probe D W V) : Probe A V X → Probe D W X
  | .ret x => .ret x
  | .ask a k => bind (step a) fun v => compile step (k v)

lemma run_compile (o : D → W) (step : A → Probe D W V) (p : Probe A V X) :
    run o (compile step p) = run (fun a => run o (step a)) p := by
  induction p with
  | ret => rfl
  | ask a k ih => simp only [compile,run_bind,ih,run]

end Probe

namespace Joint
open Probe
abbrev Addr (H A : Type) := H ⊕ H × H × A
abbrev Word (H V : Type) := H ⊕ V
abbrev Query (H A V X : Type) := Probe (Addr H A) (Word H V) X
abbrev Table (H A V : Type) := H → H → A → V

variable {H A V X : Type}

def combined (h : H → H) (o : Table H A V) : Addr H A → Word H V
  | .inl i => .inl (h i)
  | .inr (b,a,j) => .inr (o b a j)

def hashStep (o : Table H A V) : Addr H A → Probe H H (Word H V)
  | .inl i => .ask i fun v => .ret (.inl v)
  | .inr (b,a,j) => .ret (.inr (o b a j))

def rowStep (h : H → H) : Addr H A → Probe H (H → A → V) (Word H V)
  | .inl i => .ret (.inl (h i))
  | .inr (b,a,j) => .ask b fun row => .ret (.inr (row a j))

def cellStep (h : H → H) (o : Table H A V) (β α : H) :
    Addr H A → Probe A V (Word H V)
  | .inl i => .ret (.inl (h i))
  | .inr (b,a,j) =>
      if b = β ∧ a = α then .ask j fun v => .ret (.inr v)
      else .ret (.inr (o b a j))

def blind (o : Table H A V) (β α : H) (dummy : A → V) :=
  Function.update o β (Function.update (o β) α dummy)

variable (h : H → H) (o : Table H A V) (p : Query H A V X)

lemma hash_run : run h (compile (hashStep o) p) = run (combined h o) p := by
  rw [run_compile]
  refine congrArg (fun u => run u p) (funext fun a => ?_)
  rcases a with i|⟨b,a,j⟩ <;> rfl

lemma row_run : run o (compile (rowStep h) p) = run (combined h o) p := by
  rw [run_compile]
  refine congrArg (fun u => run u p) (funext fun a => ?_)
  rcases a with i|⟨b,a,j⟩ <;> rfl

lemma cell_run (β α : H) (dummy : A → V) :
    run (o β α) (compile (cellStep h (blind o β α dummy) β α) p) = run (combined h o) p := by
  rw [run_compile]
  refine congrArg (fun u => run u p) (funext fun a => ?_)
  rcases a with i|⟨b,a,j⟩
  · rfl
  · by_cases hb : b = β
    · subst b
      by_cases ha : a = α
      · subst a; simp [cellStep,run,combined]
      · simp [cellStep,run,combined,blind,ha]
    · simp [cellStep,run,combined,blind,hb]

def logged : Query H A V X → Query H A V (X × Finset H)
  | .ret x => .ret (x,∅)
  | .ask (.inl a) k => .ask (.inl a) fun v =>
      Probe.map (fun z => (z.1,insert a z.2)) (logged (k v))
  | .ask (.inr a) k => .ask (.inr a) fun v => logged (k v)

/-- The row-query compilation records precisely the commitment queries
    made in the same prefix in the commitment-query compilation. -/
lemma same_prefix : run o (compile (rowStep h) (logged p)) =
    (run h (compile (hashStep o) p),queries h (compile (hashStep o) p)) := by
  rw [row_run]
  induction p with
  | ret => rfl
  | ask a k ih =>
    rcases a with i|⟨b,a,j⟩
    · simp only [logged,run,run_map,combined,ih,compile,hashStep,run_bind,
        log_bind,queries,Finset.insert_union,Finset.empty_union]
    · simp only [logged,run,combined,ih,compile,hashStep,run_bind,log_bind,queries,
        Finset.empty_union]

end Joint
end RandomOT
end
end

/-! ## Interleaved -/
section
/-! A single malicious strategy making adaptive queries in any order.
An output query may even read an entire row. -/
noncomputable section
open scoped Classical
namespace RandomOT.Analysis.Bob
open Cost Layout Check Probe
set_option synthInstance.maxSize 512
variable {k N P Q : ℕ}
variable {I J L G A X Y D U V T Z : Type} {E : G → Type} [∀ g, Fintype (E g)]

abbrev Loc (k : ℕ) (A : Type) := A ⊕ KeySpace k ⊕ KeySpace k
abbrev Value (k N : ℕ) (L : Type) := Key L ⊕ KeySpace k ⊕ Rows k N
abbrev Tree (k N : ℕ) (A L X : Type) := Probe (Loc k A) (Value k N L) X
abbrev Mem (k N : ℕ) (A L : Type) := Loc k A → Value k N L

def env (a : A → Key L) (c : CT k) (o : Table k N) : Mem k N A L
  | .inl i => .inl (a i)
  | .inr (.inl i) => .inr (.inl (c i))
  | .inr (.inr i) => .inr (.inr (o i))

def atSetup (c : CT k) (o : Table k N) : Loc k A → Probe A (Key L) (Value k N L)
  | .inl i => .ask i (fun z => .ret (.inl z))
  | .inr (.inl i) => .ret (.inr (.inl (c i)))
  | .inr (.inr i) => .ret (.inr (.inr (o i)))

def atDigest (a : A → Key L) (o : Table k N) :
    Loc k A → Probe (KeySpace k) (KeySpace k) (Value k N L)
  | .inl i => .ret (.inl (a i))
  | .inr (.inl i) => .ask i (fun z => .ret (.inr (.inl z)))
  | .inr (.inr i) => .ret (.inr (.inr (o i)))

def atOutput (a : A → Key L) (c : CT k) : Loc k A → Probe (KeySpace k) (Rows k N) (Value k N L)
  | .inl i => .ret (.inl (a i))
  | .inr (.inl i) => .ret (.inr (.inl (c i)))
  | .inr (.inr i) => .ask i (fun z => .ret (.inr (.inr z)))

variable (a : A → Key L) (c : CT k) (o : Table k N) (q : Tree k N A L X)

lemma setup_run : run a (compile (atSetup c o) q) = run (env a c o) q := by
  rw [run_compile]
  refine congrArg (fun t => run t q) (funext ?_)
  rintro (i|i|i) <;> rfl

lemma digest_run : run c (compile (atDigest a o) q) = run (env a c o) q := by
  rw [run_compile]
  refine congrArg (fun t => run t q) (funext ?_)
  rintro (i|i|i) <;> rfl

lemma output_run : run o (compile (atOutput a c) q) = run (env a c o) q := by
  rw [run_compile]
  refine congrArg (fun t => run t q) (funext ?_)
  rintro (i|i|i) <;> rfl

abbrev State (k N : ℕ) := Secret (Hidden k) × KnownBits k N × SenderAt k N
abbrev Verifier (k N : ℕ) := Data (Column k N) (FieldAt k) (degree k)
abbrev Choice (N : ℕ) := Fin N → B
abbrev Pair (k N : ℕ) := Fin N × B → Payload k
abbrev AnswerAt (k : ℕ) := Answer (Hidden k) (FieldAt k)
abbrev History (X Y : Type) {G : Type} (E : G → Type) (L : Type) := X × Y × Gate.GateMail E L

structure Strategy (k N : ℕ) (A L X D Z : Type) where
  start : Tree k N A L X
  respond : D → KeySpace k → Packet k N → Tree k N A L Z
  challenge : Z → Verifier k N
  flip : Z → Choice N
  beta : Z → KeySpace k
  test : Z → KeySpace k → AnswerAt k → Choice N → Pair k N → Tree k N A L Prop

structure Plan (k N : ℕ) (I J L A X Y T : Type) {G : Type} (E : G → Type) [∀ g, Fintype (E g)] where
  slot : Sigma E ↪ I
  F : X → Oracle.Forest I J
  tags : X → ((I × Key L) ↪ A)
  idx : T ↪ I × L
  decode : (T → B) ≃ Packet k N
  terminal : ∀ x a, (F x).Leaf (slot a)
  loc : ∀ x b, ∃ i : Gate.Public (F x) slot, i.val = (idx b).1
  select : X → (g : G) → E g → B
  visible : (x : X) → (Gate.Public (F x) slot → Key L) → Probe A (Key L) Y
  known : X → Y → (g : G) → E g → Key L
  chosen : X → Y → G → Key L
  unseen : X → (J → Key L) → (I → Key L) → Y → G → Key L
  seeds : X → Y → State k N

def senderMessage (hk : 16 ≤ k) (st : State k N) (a : Choice N) (m : Masks k)
    (t : Packet k N) : Packet k N :=
  let S := (sendModel hk st).val
  let U := (S.encode a, m)
  (t.1 + S.pad U, packets U (S.streams t.2))

def senderAnswer (hk : 16 ≤ k) (st : State k N) (a : Choice N) (m : Masks k)
    (t : Packet k N) (p : Verifier k N) : AnswerAt k :=
  let S := (sendModel hk st).val
  honestAnswer (S.encode a, m) (S.source t.1) (S.streams t.2) p

def finalRead (hk : 16 ≤ k) (st : State k N) (t : Packet k N) (f : Choice N)
    (o' : Out k N) : Pair k N :=
  let S := (sendModel hk st).val
  Oracle.read (branch S.x (fun j g => S.bit j (S.completed t.1 g).1) f) o'

end RandomOT.Analysis.Bob
end
end

/-! ## JointRun -/
section
/-! A receiver strategy with a single response and a final adaptive test.
    The same source tree gives both projections needed in the proof. -/
noncomputable section
open scoped Classical
namespace RandomOT.Joint
open Probe Check

abbrev Cell (K N : Type) := RandomOT.Addr K N
abbrev Whole (H K N V : Type) := Table H (Cell K N) V
abbrev Response (K F N V H : Type) [Field F] :=
  H × Answer K F × (Option (Delivery N V) → Query H (Cell K N) V Prop)
abbrev State (H X : Type) := (H × X) × Finset H

structure Session (K C F N V H X : Type) [Field F] (d : ℕ) where
  start : Query H (Cell K N) V (H × X)
  setup : X → Setup K C F d
  next : X → H → (N → B) → Data C F d →
    Query H (Cell K N) V (Response K F N V H)

variable {K C F N V H X : Type} [Field F] {d : ℕ}
  (R : Session K C F N V H X d) (bit : N → Data C F d →+ B)
  (h : H → H) (o : Whole H K N V) (β : H) (f : N → B) (p : Data C F d)
  (ζ : F → B) (x : Secret K)

def hashPrefix := compile (hashStep o) R.start
def hashOpening (u : X) :=
  Probe.map Prod.fst (compile (hashStep o) (R.next u β f p))

def outputPrefix := compile (rowStep h) (logged R.start)

def pick (fallback : H) (s : State H X) (_β : H) :=
  let D := s.2.filter fun b => h b = s.1.1
  if hh : D.Nonempty then hh.choose else fallback

def verified (digest : H) (ans : Response K F N V H) : Answer K F :=
  { ans.2.1 with permit := ans.2.1.permit ∧ h ans.1 = digest }

def build (fallback : H) (s : State H X) (β : H) (t : Whole H K N V) :
    Receiver K C F N V d where
  setup := R.setup s.1.2
  bit := bit
  pre p f :=
    let act := cellStep h t β (pick h fallback s β)
    Probe.map (fun ans : Response K F N V H =>
      (verified h s.1.1 ans,fun out => compile act (ans.2.2 out)))
      (compile act (R.next s.1.2 β f p))

theorem opening_eq : Commit.opening (hashPrefix R o) (hashOpening R o β f p) h =
    (run (combined h o) (R.next (run (combined h o) R.start).2 β f p)).1 := by
  rw [Commit.opening,hashOpening,run_map,hashPrefix,hash_run,hash_run]

theorem select_eq (fallback : H) :
    pick h fallback (run o (outputPrefix R h)) β =
      (Commit.extract (hashPrefix R o) h).getD fallback := by
  rw [outputPrefix,same_prefix]
  unfold hashPrefix Commit.extract Commit.preimages pick
  dsimp only
  split <;> rfl

variable [Fintype F] [Fintype C]

def output (e : ℕ) (S : Setup K C F d) (f : N → B) (x : Secret K)
    (v : Output K N V) : Delivery N V :=
  let a := f + fun j => bit j (S.decoded e)
  let pairs := Oracle.read (branch x (fun j k => bit j (S.W x k).1) f) v
  (a,(pairEquiv a).symm pairs)

omit [Fintype C] in
lemma delivery_eq (e : ℕ) (A : Receiver K C F N V d) (v : Output K N V) :
    A.delivery e f x v (Oracle.read (A.other e f x) v) = output A.bit e A.setup f x v := by
  unfold output
  dsimp only
  have he := A.read_pairs e f x v
  unfold Receiver.unpack at he
  rw [← he,Equiv.symm_apply_apply]
  rfl

def dispatch (e : ℕ) (st : H × X) (ans : Response K F N V H) (α : H) :=
  let S := R.setup st.2
  let out := if S.Accept p (verified h st.1 ans) ζ x then
      some (output bit e S f x (o β α)) else none
  run (combined h o) (ans.2.2 out)

/-- The actual observer uses the received nonce. It has no extractor. -/
def observed (e : ℕ) :=
  let st := run (combined h o) R.start
  let ans := run (combined h o) (R.next st.2 β f p)
  dispatch R bit h o β f p ζ x e st ans ans.1

def restricted (fallback : H) (e : ℕ) (dummy : Output K N V) :=
  let s := run o (outputPrefix R h)
  let α := pick h fallback s β
  let A := build R bit h fallback s β (blind o β α dummy)
  A.natural e p f (o β α) ζ x

theorem compiled_run (fallback : H) (e : ℕ) (dummy : Output K N V) (s : State H X) :
    let α := pick h fallback s β
    let A := build R bit h fallback s β (blind o β α dummy)
    A.natural e p f (o β α) ζ x =
    dispatch R bit h o β f p ζ x e s.1 (run (combined h o) (R.next s.1.2 β f p)) α := by
  intro α A
  rw [Receiver.natural,delivery_eq,Receiver.outcome,Receiver.result,Receiver.finish,
    Receiver.accepts,Receiver.answer]
  unfold A build
  simp only [α,run_map,cell_run]
  rfl

/-- The two tests agree on each complete set of coins, unless a successful
    opening escapes the commitment recorded in this very prefix. -/
theorem agree (fallback : H) (e : ℕ) (dummy : Output K N V)
    (good : h (Commit.opening (hashPrefix R o) (hashOpening R o β f p) h) =
      (run h (hashPrefix R o)).1 →
      Commit.extract (hashPrefix R o) h =
        some (Commit.opening (hashPrefix R o) (hashOpening R o β f p) h)) :
    observed R bit h o β f p ζ x e = restricted R bit h o β f p ζ x fallback e dummy := by
  have hp : (run o (outputPrefix R h)).1 = run (combined h o) R.start := by
    rw [outputPrefix,same_prefix,hash_run]
  unfold restricted
  dsimp only
  rw [compiled_run,hp]
  let st := run (combined h o) R.start
  let ans := run (combined h o) (R.next st.2 β f p)
  by_cases hc : h ans.1 = st.1
  · have hx : h (Commit.opening (hashPrefix R o) (hashOpening R o β f p) h) =
        (run h (hashPrefix R o)).1 := by rw [opening_eq,hashPrefix,hash_run]; exact hc
    rw [select_eq,good hx,opening_eq]
    rfl
  · have hn : ¬(R.setup st.2).Accept p (verified h st.1 ans) ζ x :=
      fun ha => hc ha.1.2
    change dispatch R bit h o β f p ζ x e st ans ans.1 =
      dispatch R bit h o β f p ζ x e st ans _
    simp only [dispatch,hn,ite_false]

end RandomOT.Joint
end
end

/-! ## JointReceiver -/
section
/-! For one joint adaptive receiver strategy, compare the actual
    commitment and branch hashes to the programmed ideal execution. -/
noncomputable section
open scoped Classical
namespace RandomOT.Analysis
open Probe Check Layout Cost
set_option synthInstance.maxSize 512

abbrev ReceiverSession (k N : ℕ) (X : Type) :=
  Joint.Session (Hidden k) (Column k N) (FieldAt k) (Fin N) (Payload k) (KeySpace k) X (degree k)

namespace ReceiverSession
variable {k N P Q : ℕ} {X : Type}
  (R : ReceiverSession k N X)

/-- Query limits apply also to the final test. The two restricted
    programs are compiled from the same joint source strategy. -/
structure Limited (Q : ℕ) : Prop where
  digest : ∀ o β f p h, (Commit.reads (Joint.hashPrefix R o)
    (Joint.hashOpening R o β f p) h).card ≤ Q
  rows : ∀ h o, (queries o (Joint.outputPrefix R h)).card ≤ Q
  finalCell : ∀ h s β t,
    (Joint.build R (bit k N) h 0 s β t).Limited Q

def hashMean {H : Type} [Fintype H] (f : (H → H) → ℝ) := avg f

def actual :=
  avg fun o => avg fun β => avg fun f => avg fun p => avg fun ζ => avg fun x =>
    hashMean fun h => win <| Joint.observed R (bit k N) h o β f p ζ x (fieldSize k/4)

def extracted :=
  avg fun o => avg fun β => avg fun f => avg fun p => avg fun ζ => avg fun x =>
    hashMean fun h => win <| Joint.restricted R (bit k N) h o β f p ζ x 0 (fieldSize k/4)
      (Classical.arbitrary (Out k N))

variable (limit : Limited R Q)

def continuation (h : KeySpace k → KeySpace k) (s : Joint.State (KeySpace k) X)
    (β : KeySpace k) (t : Table k N) : {A : ReceiverAt k N // (receiver A).Limited Q} :=
  ⟨Joint.build R (bit k N) h 0 s β t,limit.finalCell h s β t⟩

def compiled (h : KeySpace k → KeySpace k) :=
  fun s β t => recvModel (continuation R limit h s β t)

def intermediate := hashMean fun h =>
  Oracle.staged (Joint.pick h 0) (compiled R limit h) (Joint.outputPrefix R h)
    (fun a => a.val.realSlice (fieldSize k/4))

def ideal := hashMean fun h =>
  Oracle.staged (Joint.pick h 0) (compiled R limit h) (Joint.outputPrefix R h)
    (fun a => a.val.idealSlice (fieldSize k/4))

include limit in
theorem extraction (hk : 16 ≤ k) : Hop hk N P Q (actual R) (extracted R) := by
  unfold actual extracted
  refine Hop.mean _ _ fun o => Hop.mean _ _ fun β => Hop.mean _ _ fun f =>
    Hop.mean _ _ fun p => Hop.mean _ _ fun ζ => Hop.mean _ _ fun x => ?_
  unfold hashMean
  refine Hop.opening rfl (Joint.hashPrefix R o) (Joint.hashOpening R o β f p)
    (limit.digest o β f p) _ _ (fun _ => ⟨win_nonneg _,win_le _⟩)
    (fun _ => ⟨win_nonneg _,win_le _⟩) ?_
  exact fun h good => congrArg win
    (Joint.agree R (bit k N) h o β f p ζ x 0 (fieldSize k/4) (Classical.arbitrary _) good)

private theorem reorder {O H D E F G J : Type}
    [Fintype O] [Fintype H] [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype J]
    (u : (H → H) → O → D → E → F → G → J → ℝ) :
    (avg fun o => avg fun b => avg fun f => avg fun p => avg fun z => avg fun x =>
      hashMean fun h => u h o b f p z x) =
    hashMean fun h => avg fun o => avg fun b => avg fun f => avg fun p => avg fun z => avg fun x =>
      u h o b f p z x := by
  unfold hashMean
  symm
  rw [avg_comm]
  refine avg_congr fun _ => ?_
  rw [avg_comm]
  refine avg_congr fun _ => ?_
  rw [avg_comm]
  refine avg_congr fun _ => ?_
  rw [avg_comm]
  refine avg_congr fun _ => ?_
  rw [avg_comm]
  exact avg_congr fun _ => avg_comm _

private theorem avg_same {T : Type} {i j : Fintype T} {f g : T → ℝ}
    (he : ∀ t, f t = g t) : @avg T i f = @avg T j g := by
  cases Subsingleton.elim i j
  exact congrArg (@avg T i) (funext he)

theorem same_table : extracted R = intermediate R limit := by
  unfold extracted
  refine Eq.trans (reorder (fun h o β f p ζ x =>
    win (Joint.restricted R (bit k N) h o β f p ζ x 0 (fieldSize k/4) (Classical.arbitrary _)))) ?_
  unfold intermediate hashMean Oracle.staged Oracle.before
  refine avg_same fun h => avg_same fun o => avg_same fun β => ?_
  unfold Oracle.slice Receiver.realSlice prob
  refine avg_same fun f => avg_same fun p => avg_same fun ζ => avg_same fun x => ?_
  rfl

private theorem hash_hop {H : Type} [Fintype H] [Nonempty H] {hk : 16 ≤ k}
    {f g : (H → H) → ℝ} (hh : ∀ h, Hop hk N P Q (f h) (g h)) :
    Hop hk N P Q (hashMean f) (hashMean g) := Hop.mean _ _ hh

theorem output_change (hk : 16 ≤ k) : Hop hk N P Q (extracted R) (ideal R limit) := by
  rw [same_table R limit]
  unfold intermediate ideal
  exact hash_hop fun h => Hop.receiverGame (Joint.pick h 0)
    (continuation R limit h) (Joint.outputPrefix R h) (limit.rows h)

/-- No equality of intermediate probabilities or transcript equivalence
    is a premise. The sole behavioral restrictions are finite query bounds. -/
theorem security (hk : 16 ≤ k) (hp : 1 ≤ P)
    (hP : (P:ℝ) ≤ 2^(level k/4)) (hQ : (Q:ℝ) ≤ 2^(level k/4)) :
    |actual R - ideal R limit| ≤ 36 / 2^(6*(level k/4)) ∧
      budget k N ≤ 32 * ((N:ℝ)*level k / (k:ℝ)^exponent) +
        5000 * (level k:ℝ)^2 * (k:ℝ)^(5/2:ℝ) :=
  compose hp hP hQ (extraction R limit hk) (output_change R limit hk) (Hop.same _)

end ReceiverSession
end RandomOT.Analysis
end
end

/-! ## SenderTable -/
section
noncomputable section
open scoped Classical
namespace RandomOT.Analysis.Bob
open Cost Layout Check Probe
set_option synthInstance.maxSize 512
set_option maxHeartbeats 440000
attribute [local instance 2400] dec
variable {k N P Q : ℕ}
variable {I J L G A X Y T Z : Type} {E : G → Type} [∀ g, Fintype (E g)]
variable (hk : 16 ≤ k) (M : Plan k N I J L A X Y T E)
    (S : Strategy k N A L X (History X Y E L) Z)

namespace Plan
def visibleAt (a : A → Key L) (t : I → Key L) (x : X) :=
  run a (M.visible x (fun i => t i.val))

def dataAt (a : A → Key L) (t : I → Key L) (x : X) :=
  M.seeds x (M.visibleAt a t x)

def simulate (x : X) (y : Y) (d : Sigma E → Key L) : Gate.GateMail E L :=
  fun g =>
    let w := fun j => d ⟨g,j⟩
    (w, Gate.decode (M.select x g) (M.known x y g) w (M.chosen x y g))

def context (a : A → Key L) (t : I → Key L) (x : X) : History X Y E L :=
  let y := M.visibleAt a t x
  (x,y,M.simulate x y (fun j => t (M.slot j)))

def clean (r : Randoms A I L) := Oracle.unused M.idx r.2
def coins (r : Randoms A I L) := Oracle.streams M.idx M.decode r.2
end Plan

def answerTree (h : History X Y E L) (t : Packet k N) (w : Coins k N)
    (b : KeySpace k) :=
  let st := M.seeds h.1 h.2.1
  S.respond h b (senderMessage hk st w.2.1 w.2.2 t)

def endTree (h : History X Y E L) (t : Packet k N) (w : Coins k N)
    (z : Z) (α : KeySpace k) :=
  let st := M.seeds h.1 h.2.1
  let r := senderAnswer hk st w.2.1 w.2.2 t (S.challenge z)
  let msg := senderMessage hk st w.2.1 w.2.2 t
  S.test z α r (w.2.1 + S.flip z) (finalRead hk st msg (S.flip z) (w.1 α (S.beta z)))

def beforeOpen (w : Coins k N) (r : Randoms A I L) (b : KeySpace k) :=
  bind S.start fun x =>
    let h := M.context r.1 (M.clean r) x
    Probe.map (fun z => (h,z)) (answerTree hk M S h (M.coins r) w b)

def hq (w : Coins k N) (r : Randoms A I L) (b : KeySpace k) :=
  compile (atDigest r.1 w.1) (beforeOpen hk M S w r b)

def continuation (w : Coins k N) (r : Randoms A I L) (_b : KeySpace k)
    (v : History X Y E L × Z) (α : KeySpace k) (c : CT k) :=
  run (env r.1 c w.1) (endTree hk M S v.1 (M.coins r) w v.2 α)

def rows (r : Randoms A I L) (s : SigmaC k) : SenderRun k N X Z where
  pre := compile (atOutput r.1 s.1) S.start
  setup x := sendModel hk (M.dataAt r.1 r.2 x)
  afterPackets x msg := compile (atOutput r.1 s.1) (S.respond (M.context r.1 r.2 x) s.2 msg)
  challenge _ _ z := S.challenge z
  flip _ _ z := S.flip z
  beta _ _ z := S.beta z
  test _ _ z α ans o a pairs :=
    run (env r.1 (Function.update s.1 α s.2) o) (S.test z α ans a pairs)

theorem linked_output (w : Coins k N) (r : Randoms A I L) (s : SigmaC k) (α : KeySpace k) :
    let r' : Randoms A I L := (r.1,M.clean r)
    let game := runModel hk (rows hk M S r' s) (M.dataAt r'.1 r'.2)
    continuation hk M S w r s.2 (run s.1 (hq hk M S w r s.2)) α (Function.update s.1 α s.2) ↔
    game.play w.1 α w.2.1 w.2.2 (M.coins r) := by
  dsimp only
  unfold hq
  rw [digest_run,beforeOpen,run_bind,run_map]
  simp only [SenderSession.play,runModel,rows,output_run]
  rfl
end RandomOT.Analysis.Bob
end
end

/-! ## VisibleSplit -/
section
/-! Read the private packet masks from nongate terminal coordinates.
    Scrubbing precisely these coordinates preserves all gate pads. -/
noncomputable section
open scoped Classical
namespace RandomOT.Gate

variable {I L J A T Z V : Type} (F : Oracle.Forest I J) (slot : A ↪ I)
  (idx : T ↪ I × L) (dec : (T → B) ≃ Z × V)
  (loc : ∀ a, ∃ i : Public F slot, i.val = (idx a).1)

def publicPart (t : I → Key L) : Public F slot → Key L := fun i => t i.val

def scrub (u : Public F slot → Key L) : Public F slot → Key L :=
  fun i l => if ∃ a, idx a = (i.val,l) then 0 else u i l

def payload (u : Public F slot → Key L) : Z × V :=
  dec (fun a => u (loc a).choose (idx a).2)

theorem scrub_public (t : I → Key L) :
    scrub F slot idx (publicPart F slot t) = publicPart F slot (Oracle.unused idx t) := by
  funext i l
  change (if ∃ a, idx a = (i.val,l) then 0 else t i.val l) =
    Oracle.put idx 0 ((Equiv.curry I L B).symm t) (i.val,l)
  unfold Oracle.put
  split <;> rfl

theorem payload_public (t : I → Key L) :
    payload F slot idx dec loc (publicPart F slot t) = Oracle.streams idx dec t := by
  refine congrArg dec (funext fun a => ?_)
  change t (loc a).choose.val (idx a).2 = t (idx a).1 (idx a).2
  rw [(loc a).choose_spec]

include loc in
theorem gate_public (t : I → Key L) (a : A) : Oracle.unused idx t (slot a) = t (slot a) := by
  funext l
  have hn (u : T) : idx u ≠ (slot a,l) := by
    intro h
    exact (loc u).choose.property.2 a
      ((congrArg Prod.fst h).symm.trans (loc u).choose_spec.symm)
  exact Oracle.put_away (a := idx) (x := (slot a,l)) hn 0 ((Equiv.curry I L B).symm t)

end RandomOT.Gate
end
end

/-! ## SenderJoint -/
section
/-! The full sender experiment is built from one strategy and a tagged
setup. No equality of traces or experiments is required as a premise. -/
noncomputable section
open scoped Classical
namespace RandomOT.Analysis.Bob
open Cost Layout Check Probe
set_option synthInstance.maxSize 512
set_option maxHeartbeats 165000
attribute [local instance 2400] dec
variable {k N P Q : ℕ}
variable {I J L G A X Y T Z : Type} {E : G → Type} [∀ g, Fintype (E g)]
variable (hk : 16 ≤ k) (M : Plan k N I J L A X Y T E)
    (S : Strategy k N A L X (History X Y E L) Z)

def startAt (w : Coins k N) (s : SigmaC k) := compile (atSetup s.1 w.1) S.start

def endAt (w : Coins k N) (s : SigmaC k) (h : History X Y E L) (t : Packet k N) :=
  let digest := s.1 s.2
  bind (answerTree hk M S h t w digest) fun z => endTree hk M S h t w z s.2

def stage (w : Coins k N) (s : SigmaC k) (x : X) :
    Gate.Stage (M.F x) M.slot L (Y × Packet k N) A where
  terminal := M.terminal x
  choice := M.select x
  visible u :=
    Probe.map (fun y => (y,Gate.payload (M.F x) M.slot M.idx M.decode (M.loc x) u))
      (M.visible x (Gate.scrub (M.F x) M.slot M.idx u))
  known z := M.known x z.1
  chosen z := M.chosen x z.1
  unseen r t z := M.unseen x r t z.1
  post z mail := compile (atSetup s.1 w.1) (endAt hk M S w s (x,z.1,mail) z.2)

theorem erased (w : Coins k N) (s : SigmaC k) (x : X) (r : Randoms A I L) :
    let t := M.clean r
    let v := (M.F x).reveal r.2
    run r.1 ((stage hk M S w s x).view v) =
    run (env r.1 s.1 w.1) (endAt hk M S w s (M.context r.1 t x) (M.coins r)) := by
  dsimp only
  have ep : (fun i : Gate.Public (M.F x) M.slot =>
        (M.F x).reveal r.2 ⟨i.val,i.property.1⟩) = Gate.publicPart (M.F x) M.slot r.2 := rfl
  have eg : (fun j => (M.F x).reveal r.2 ⟨M.slot j,M.terminal x j⟩) =
      fun j => M.clean r (M.slot j) :=
    funext fun j => (Gate.gate_public (M.F x) M.slot M.idx (M.loc x) r.2 j).symm
  rw [Gate.Stage.view,run_bind,ep]
  simp only [stage,eg,Gate.payload_public,Gate.scrub_public,run_map,setup_run]
  rfl

theorem linked_setup (w : Coins k N) (s : SigmaC k) (r : Randoms A I L) :
    Gate.Stage.prefixCoin (startAt S w s) M.F (stage hk M S w s) r.1 r.2 ↔
    continuation hk M S w r (s.1 s.2) (run s.1 (hq hk M S w r (s.1 s.2))) s.2 s.1 := by
  unfold Gate.Stage.prefixCoin startAt hq
  rw [setup_run,erased hk M S w s _ r,digest_run,beforeOpen,run_bind,run_map,endAt,run_bind]
  rfl

structure Limited (P Q : ℕ) : Prop where
  setup : ∀ w s a u, (Gate.Stage.prefixLog (startAt S w s) M.F (stage hk M S w s) a u).card ≤ P+Q
  hash : ∀ w r b c, (queries c (hq hk M S w r b)).card ≤ Q
  output : ∀ r s t o, (queries o ((rows hk M S r s).history t)).card ≤ Q

variable [Fintype I] [Fintype L] [Fintype A] [Fintype J] [Fintype X] [Fintype T]
  (hl : Fintype.card L = 2*level k) (hi : Fintype.card I ≤ P)
  (lim : Limited hk M S P Q)

def buildRun : Run hk N P Q I J L A X (Y × Packet k N) (History X Y E L × Z) X Z T E where
  hl := hl
  hp := hi
  idx := M.idx
  decode := M.decode
  wire w s := ⟨M.slot, startAt S w s, M.F, M.tags, stage hk M S w s, lim.setup w s⟩
  digest w r := ⟨hq hk M S w r,continuation hk M S w r,lim.hash w r⟩
  packet r s := ⟨rows hk M S r s, M.dataAt r.1 r.2, lim.output r s⟩
  first := linked_setup hk M S
  second := linked_output hk M S

def actual := avg fun w => avg fun s =>
  Gate.Stage.prefixedReal (startAt S w s) M.F M.tags (stage hk M S w s)
def simulated := avg fun a => avg fun t => avg fun s =>
  let r := (a,Oracle.unused M.idx t)
  (runModel hk (rows hk M S r s) (M.dataAt r.1 r.2)).ideal

include hi hl lim in
theorem security (hp : 1 ≤ P)
    (hP : (P:ℝ) ≤ 2^(level k/4)) (hQ : (Q:ℝ) ≤ 2^(level k/4)) :
    |actual hk M S-simulated hk M S| ≤ 36 / 2^(6*(level k/4)) ∧
      budget k N ≤ 32 * ((N:ℝ)*level k / (k:ℝ)^exponent) +
        5000 * (level k:ℝ)^2 * (k:ℝ)^(5/2:ℝ) :=
  (buildRun hk M S hl hi lim).security hp hP hQ

end RandomOT.Analysis.Bob
end
end

/-! ## Scheduled -/
section
/-! Attach the scheduled terminal blocks to the two readouts. -/
noncomputable section
open scoped Classical
namespace RandomOT.Layout
open Cost
variable {R A : Type} {k N : ℕ}
abbrev treeSlot (k N : ℕ) (A : Type) : A ↪ Calls k N A :=
  Tags.slot (7^depth k) (Chunks k × Slots k) (Leaves k N) A (Tests k N)
abbrev wired (owner : A ⊕ Tests k N → R) :
    Oracle.Forest (Calls k N A) ((Chunks k × Slots k) ⊕ R) :=
  Tags.forest owner (7^depth k) (Chunks k × Slots k) (Leaves k N)

theorem stream_ports (owner : A ⊕ Tests k N → R) (a : Addresses k N) :
    ∃ i : Gate.Public (wired owner) (treeSlot k N A), i.val = (streamIndex k N A a).1 := by
  have h : ∀ b, (wired owner).Leaf (ports k N A b) ∧
      ∀ j, treeSlot k N A j ≠ ports k N A b := by
    intro b
    cases b with
    | inl p =>
      refine ⟨Tags.exposed owner (.inr (.inl p)), ?_⟩
      intro j eq
      cases eq
    | inr p =>
      refine ⟨Tags.exposed owner (.inr (.inr (.inr p))), ?_⟩
      intro j eq
      cases eq
  let b := ((Equiv.sumProdDistrib _ _ _).symm (((leafIndex k N).sumMap (checkIndex k N)) a)).1
  exact ⟨⟨ports k N A b,h b⟩,rfl⟩

theorem base_count (hk : 16 ≤ k) : secret k + fieldSize k ≤ 131 * level k := by
  have hh := (parameters hk).2.1
  unfold fieldSize
  omega

end RandomOT.Layout
end
end

#print axioms RandomOT.Base.gadget_valid
#print axioms RandomOT.Base.tensor_packing
#print axioms RandomOT.Frame.correlation
#print axioms RandomOT.Oracle.program
#print axioms RandomOT.Check.mask_uniform
#print axioms RandomOT.Check.projection_bound
#print axioms RandomOT.Check.locator_recovers
#print axioms RandomOT.Check.decode_correct
#print axioms RandomOT.Check.subset_union
#print axioms RandomOT.Check.false_bound
#print axioms RandomOT.Check.Setup.verify_bound
#print axioms RandomOT.Check.Setup.common
#print axioms RandomOT.Check.honest_accept
#print axioms RandomOT.Check.honest_outputs
#print axioms RandomOT.Check.Sender.transcript
#print axioms RandomOT.Check.Sender.security
#print axioms RandomOT.Batch.sender_correlated
#print axioms RandomOT.Layout.pack
#print axioms RandomOT.Layout.bit_encode
#print axioms RandomOT.Base.run_labels
#print axioms RandomOT.Base.setup_bound
#print axioms RandomOT.Oracle.transfer
#print axioms RandomOT.Oracle.slice_transfer
#print axioms RandomOT.Check.Receiver.hit_bound
#print axioms RandomOT.Check.Receiver.coupling
#print axioms RandomOT.Check.Receiver.security
#print axioms RandomOT.Check.Receiver.full_security
#print axioms RandomOT.Check.Sender.full_security
#print axioms RandomOT.Layout.packet_count
#print axioms RandomOT.Layout.sender_security
#print axioms RandomOT.Layout.receiver_security
#print axioms RandomOT.Oracle.adaptive_program
#print axioms RandomOT.Oracle.Forest.unique
#print axioms RandomOT.Oracle.hidden_security
#print axioms RandomOT.Gate.correct
#print axioms RandomOT.Gate.simulate
#print axioms RandomOT.Oracle.terminal
#print axioms RandomOT.Gate.batch
#print axioms RandomOT.Tree.recover_all
#print axioms RandomOT.Tree.total_omits
#print axioms RandomOT.Gate.Stage.security
#print axioms RandomOT.Commit.hide_nonce
#print axioms RandomOT.Commit.extract_change
#print axioms RandomOT.Cost.improvement
#print axioms RandomOT.Tags.gate_terminal
#print axioms RandomOT.Tags.opposite
#print axioms RandomOT.Tags.missing
#print axioms RandomOT.Layout.uniform_streams
#print axioms RandomOT.uniform_pairs
#print axioms RandomOT.Check.Receiver.read_pairs
#print axioms RandomOT.Layout.always_accepts
#print axioms RandomOT.Layout.random_OT
#print axioms RandomOT.Gate.Stage.prefix_identity
#print axioms RandomOT.Gate.Stage.prefixed_security
#print axioms RandomOT.Check.SenderSession.mask_first
#print axioms RandomOT.Check.SenderSession.security
#print axioms RandomOT.Analysis.compose
#print axioms RandomOT.Analysis.Bob.Run.security
#print axioms RandomOT.Joint.same_prefix
#print axioms RandomOT.Joint.agree
#print axioms RandomOT.Analysis.ReceiverSession.security
#print axioms RandomOT.Gate.scrub_public
#print axioms RandomOT.Gate.payload_public
#print axioms RandomOT.Gate.gate_public
#print axioms RandomOT.Analysis.Bob.security
#print axioms RandomOT.Layout.stream_ports
#print axioms RandomOT.Layout.base_count
#print axioms RandomOT.Base.dimensions
#print axioms RandomOT.Check.locator_exists
#print axioms RandomOT.Check.honest_address
#print axioms RandomOT.Check.Receiver.chosen_raw
#print axioms RandomOT.Check.Receiver.other_raw
#print axioms RandomOT.Batch.correlation
#print axioms RandomOT.Cost.parameters
#print axioms RandomOT.Cost.padding
#print axioms RandomOT.Cost.schedule_error
#print axioms RandomOT.Cost.traffic
