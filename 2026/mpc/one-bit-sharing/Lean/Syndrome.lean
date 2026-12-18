import OneBitSharing

namespace Syndrome

/-- Extension along coordinate retractions preserves a zero sum and is a right
inverse to restriction. Each index represents one table scope. -/
theorem lift_zero {X Y I : Type} [Fintype I] (U V : I → Type)
    {K : Type} [AddCommMonoid K] (pr : ∀ i, X → U i) (ps : ∀ i, Y → V i)
    (retract : X → Y) (inc : ∀ i, V i → U i) (r : ∀ i, U i → V i)
    (sect : ∀ i v, r i (inc i v) = v)
    (comm : ∀ i x, r i (pr i x) = ps i (retract x))
    (f : ∀ i, V i → K) (zero : ∀ y, ∑ i, f i (ps i y) = 0) :
    ∃ g : ∀ i, U i → K,
      (∀ x, ∑ i, g i (pr i x) = 0) ∧ ∀ i v, g i (inc i v) = f i v := by
  refine ⟨fun i u => f i (r i u), ?_, ?_⟩
  · intro x
    simpa only [comm] using zero (retract x)
  · intro i v
    simp only [sect]

/-- The same missing support is recovered at every visible row. -/
theorem common {I J : Type} (H : Set I → J) (T : J → Set I → Set I)
    (valid : Set I → Prop)
    (uniq : ∀ X, valid X → Set.InjOn H {D | Disjoint X D})
    (solve : ∀ X D, valid X → Disjoint X D →
      Disjoint X (T (H D) X) ∧ H (T (H D) X) = H D)
    (F X : Set I) (ok : valid X) (vis : X ⊆ F) : T (H Fᶜ) X = Fᶜ := by
  have dis : Disjoint X Fᶜ := Set.disjoint_left.mpr fun _ hx hn => hn (vis hx)
  obtain ⟨h₁,h₂⟩ := solve X Fᶜ ok dis
  exact uniq X ok h₁ dis h₂

def active {I : Type} (A : Set I → Prop) (D : Set I) :=
  ∀ X, A X → ¬ Disjoint X D

theorem suppress {I : Type} (A : Set I → Prop) (X D : Set I)
    (pos : A X) (dis : Disjoint X D) : ¬ active A D :=
  fun h => h X pos dis

theorem missing {I : Type} (A : Set I → Prop) (F : Set I)
    (forbid : ∀ X, A X → ¬ X ⊆ F) : active A Fᶜ := by
  intro X pos dis
  apply forbid X pos
  intro i hx
  by_contra hn
  exact Set.disjoint_left.mp dis hx hn

/-- The test can inspect the whole view, with the same masked bit reused. -/
theorem privacy {Z V : Type} [Fintype Z] (p : Z → Bool → ℝ)
    (fair : ∀ z, p z false = p z true) (view : Z → Bool → V)
    (test : V → ℝ) (s t : Bool) :
    ∑ z, ∑ b : Bool, p z b * test (view z (xor s b)) =
    ∑ z, ∑ b : Bool, p z b * test (view z (xor t b)) := by
  apply Finset.sum_congr rfl
  intro z _
  cases s <;> cases t <;> simp [fair z, add_comm]

def entropyTest (d a w : ℕ) : Prop := 2^w * a^a * (d-a)^(d-a) < d^d
def endTest (d a w r s : ℕ) : Prop :=
  (7*(s+r))^d * (7*s-2*r)^w * s^a < (9*s)^(d+w) * r^a

theorem prices :
    (entropyTest 22 4 15 ∧ endTest 22 4 15 2 7 ∧ endTest 22 4 15 11 25) ∧
    (entropyTest 53 11 39 ∧ endTest 53 11 39 11 25 ∧ endTest 53 11 39 1 2) ∧
    (entropyTest 29 7 23 ∧ endTest 29 7 23 1 2 ∧ endTest 29 7 23 1 1) := by
  norm_num [entropyTest, endTest]

end Syndrome

#print axioms Syndrome.lift_zero
#print axioms Syndrome.common
#print axioms Syndrome.suppress
#print axioms Syndrome.missing
#print axioms Syndrome.privacy
#print axioms Syndrome.prices

noncomputable section
open scoped Classical
open Finset
namespace Syndrome

open BitShare
structure Source (C Ω M : Type) [Fintype Ω] where
  law : Law Ω
  Z : C → Ω → M
  key : C → Ω → Bit
  hit : C → C → Prop
  diag : ∀ i, hit i i
  get : C → M → Bit
  cross : ∀ i j, i ≠ j → hit i j → ∀ ω, get j (Z i ω) = key j ω
  hidden : ∀ i (s t : Bit) (g : M → Bit → ℝ),
    law.avg (fun ω => g (Z i ω) (s + key i ω)) =
    law.avg (fun ω => g (Z i ω) (t + key i ω))

def tilted {C F D L : Type} [Field F] [Fintype F] [Fintype C] [Fintype D] [Fintype L]
    [DecidableEq D] (T : Tilt C F D L)
    (bits : C → F → Bit) (hit : C → C → Prop) (diag : ∀ i, hit i i)
    (cross : ∀ i j, i ≠ j → hit i j → T.q i j = 0)
    (balanced : ∀ i (s t : Bit) (g : Bit → ℝ),
      (∑ x, (1+T.err i x)*g (s+bits i x)) = ∑ x, (1+T.err i x)*g (t+bits i x)) :
    Source C (Tilt.Tape D L F) (Tilt.RSpace D L F) where
  law := T.law
  Z := T.Z
  key i ω := bits i (T.arg i ω.2)
  hit := hit
  diag := diag
  get i z := bits i (T.arg i z)
  cross i j h hij ω := by simp only [Tilt.Z,T.arg_shear,cross i j h hij,zero_mul,add_zero]
  hidden i s t g := T.conditional i (fun z x => g z (s+bits i x))
    (fun z x => g z (t+bits i x)) (fun z => balanced i s t (g z))

namespace Source
variable {C Ω M J R B : Type} [Fintype Ω] [Fintype C] [Fintype J]
variable (Q : Source C Ω M) (T : J → R → C) (A : B → C → Prop)
def term (ω : J → Ω) (x : R) (v : B) (i : J × C) :=
  if Q.hit (T i.1 x) i.2 ∧ A v i.2 then Q.key i.2 (ω i.1) else 0
def header (ω : J → Ω) (s : Bit) (x : R) (v : B) :=
  s + ∑ i, Q.term T A ω x v i
def recover (x : R) (v : B) (seen : J → M) (w : Bit) :=
  w - ∑ i : J × C, if Q.hit (T i.1 x) i.2 ∧ A v i.2 then Q.get i.2 (seen i.1) else 0
theorem read (x : R) (v : B) (diag : ∀ j, ¬ A v (T j x)) (ω : J → Ω) (s : Bit) :
    Q.recover T A x v (fun j => Q.Z (T j x) (ω j)) (Q.header T A ω s x v) = s := by
  unfold recover header
  apply sub_eq_iff_eq_add.mpr
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold term
  split
  next h =>
    exact (Q.cross (T i.1 x) i.2 (fun e => diag i.1 (by rw [e];exact h.2)) h.1 _).symm
  · rfl
def view (ω : J → Ω) (s : Bit) :=
  ((fun j x => Q.Z (T j x) (ω j)),(fun x v => Q.header T A ω s x v))
def feature (j : J) (d : C) (s : Bit) (i : J) (ω : Ω) : Ω ⊕ (M × Bit) :=
  if i = j then .inr (Q.Z d ω,s + Q.key d ω) else .inl ω
def signal (j : J) (d : C) (a : Bit × (J → Ω)) := fun i => Q.feature j d a.1 i (a.2 i)
theorem sufficient (j : J) (d : C) (same : ∀ x, T j x = d) (act : ∀ v, A v d)
    {a b : Bit × (J → Ω)} (he : Q.signal j d a = Q.signal j d b) :
    Q.view T A a.2 a.1 = Q.view T A b.2 b.1 := by
  have other (i : J) (hi : i ≠ j) : a.2 i = b.2 i := by
    simpa [signal,feature,hi] using congrFun he i
  have key : Q.Z d (a.2 j) = Q.Z d (b.2 j) ∧
      a.1 + Q.key d (a.2 j) = b.1 + Q.key d (b.2 j) := by
    simpa [signal,feature] using congrFun he j
  refine Prod.ext ?_ ?_
  · funext i x
    change Q.Z (T i x) (a.2 i) = Q.Z (T i x) (b.2 i)
    by_cases hi : i = j
    · subst i; rw [same,key.1]
    · rw [other i hi]
  · funext x v
    change Q.header T A a.2 a.1 x v = Q.header T A b.2 b.1 x v
    unfold header
    rw [← add_sum_erase _ _ (mem_univ (j,d)),← add_assoc,
      ← add_sum_erase _ (Q.term T A b.2 x v) (mem_univ (j,d)),← add_assoc]
    congr 1
    · simpa only [term,same, Q.diag,act,and_self,ite_true] using key.2
    · apply sum_congr rfl
      rintro ⟨i,c⟩ h
      by_cases hi : i = j
      · subst i
        have hc : d ≠ c := by
          intro e
          subst c
          simp at h
        simp only [term,same]
        split
        next hx => rw [← Q.cross _ _ hc hx.1,← Q.cross d _ hc hx.1 (b.2 j),key.1]
        · rfl
      · simp only [term,other i hi]
variable [Fintype M]
theorem joint (j : J) (d : C) (same : ∀ x, T j x = d) (act : ∀ v, A v d)
    (s t : Bit) (g : ((J → R → M) × (R → B → Bit)) → ℝ) :
    (Law.pi (fun _ : J => Q.law)).avg (fun ω => g (Q.view T A ω s)) =
    (Law.pi (fun _ : J => Q.law)).avg (fun ω => g (Q.view T A ω t)) := by
  let f (a : Bit × (J → Ω)) := g (Q.view T A a.2 a.1)
  let r := Function.extend (Q.signal j d) f (fun _ => (0:ℝ))
  have hr (a : Bit × (J → Ω)) : r (Q.signal j d a) = f a := by
    unfold r Function.extend
    split
    next h => exact congrArg g (Q.sufficient T A j d same act (Classical.choose_spec h))
    next h => exact False.elim (h ⟨a,rfl⟩)
  have ht (i : J) (k : Ω ⊕ (M × Bit) → ℝ) :
      Q.law.avg (fun ω => k (Q.feature j d s i ω)) = Q.law.avg (fun ω => k (Q.feature j d t i ω)) := by
    by_cases h : i=j
    · simpa only [feature,h,ite_true] using Q.hidden d s t (fun z y => k (.inr (z,y)))
    · simp only [feature,h,ite_false]
  have h := Law.pi_avg (fun _ : J => Q.law) (Q.feature j d s) (Q.feature j d t) ht r
  exact (Law.avg_congr _ (fun ω => (hr (s,ω)).symm)).trans
    (h.trans (Law.avg_congr _ (fun ω => hr (t,ω))))
end Source

section
variable {I J Ω M B : Type} [Fintype I] [Fintype J] [Fintype Ω]
variable (Q : Source (Set I) Ω M) (T : J → Set I → Set I) (A : B → Set I → Prop)
theorem authorized (x : Set I) (v : B) (hx : A v x) (dis : ∀ j, Disjoint x (T j x))
    (ω : J → Ω) (s : Bit) :
    Q.recover T (fun i => active (A i)) x v (fun j => Q.Z (T j x) (ω j))
      (Q.header T (fun i => active (A i)) ω s x v) = s :=
  Q.read T _ x v (fun j => suppress (A v) x _ hx (dis j)) ω s
variable [Fintype M]
theorem forbidden (H : Set I → J) (valid : Set I → Prop)
    (uniq : ∀ X, valid X → Set.InjOn H {D | Disjoint X D})
    (solve : ∀ X D, valid X → Disjoint X D →
      Disjoint X (T (H D) X) ∧ H (T (H D) X) = H D)
    (F : Set I) (neg : ∀ v X, A v X → ¬ X ⊆ F) (s t : Bit)
    (g : ((J → {x // valid x ∧ x ⊆ F} → M) × ({x // valid x ∧ x ⊆ F} → B → Bit)) → ℝ) :
    let U := fun i (x : {x // valid x ∧ x ⊆ F}) => T i x.val
    (Law.pi (fun _ : J => Q.law)).avg (fun ω => g (Q.view U (fun v => active (A v)) ω s)) =
    (Law.pi (fun _ : J => Q.law)).avg (fun ω => g (Q.view U (fun v => active (A v)) ω t)) := by
  dsimp only
  exact Q.joint _ _ (H Fᶜ) Fᶜ
    (fun x => common H T valid uniq solve F x.val x.property.1 x.property.2)
    (fun v => missing (A v) F (neg v)) s t g
end

end Syndrome
end
#print axioms Syndrome.tilted
#print axioms Syndrome.authorized
#print axioms Syndrome.forbidden
#print axioms Syndrome.Source.read
#print axioms Syndrome.Source.sufficient
#print axioms Syndrome.Source.joint

noncomputable section
open scoped Classical
open Finset
namespace Syndrome

open BitShare
section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
theorem uniform_image (f : G →+ H) (sur : Function.Surjective f) (test : H → ℝ) :
    (Law.unif G).avg (fun g => test (f g)) = (Law.unif H).avg test := by
  have h (h : H) :
      (Law.unif G).avg (fun g => test (f g + h)) = (Law.unif G).avg (fun g => test (f g)) := by
    obtain ⟨x,rfl⟩ := sur h
    simpa using Law.unif_perm (Equiv.addRight x) (fun g => test (f g))
  have r (g : G) : (Law.unif H).avg (fun h => test (f g+h)) = (Law.unif H).avg test :=
    Law.unif_perm (Equiv.addLeft (f g)) test
  have e := Law.avg_comm (Law.unif G) (Law.unif H) (fun g h => test (f g+h))
  simpa only [r,h,Law.avg_const] using e.symm

theorem restrict_uniform {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (Λ : G →+ U) (smallSum : H →+ V) (res : G →+ H)
    (onto : ∀ y, smallSum y = 0 → ∃ x, Λ x = 0 ∧ res x = y)
    (comm : ∀ x, Λ x = 0 → smallSum (res x) = 0)
    (a : G) (b : H) (same : smallSum (res a) = smallSum b) (test : H → ℝ) :
    (Law.unif Λ.ker).avg (fun k => test (res (a+k.val))) =
    (Law.unif smallSum.ker).avg (fun k => test (b+k.val)) := by
  let f : Λ.ker →+ smallSum.ker :=
    { toFun := fun x => ⟨res x.val,comm _ x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val) }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hy⟩ := onto y.val y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hy⟩
  let d : smallSum.ker := ⟨res a - b, by change smallSum _ = 0; rw [map_sub,same,sub_self]⟩
  have hu := uniform_image f hf (fun k => test (res a + k.val))
  simp only [map_add]
  refine hu.trans ?_
  have he := Law.unif_perm (Equiv.addLeft d) (fun k : smallSum.ker => test (b + k.val))
  refine Eq.trans (Law.avg_congr _ ?_) he
  intro k
  change test (res a+k.val) = test (b+(res a-b+k.val))
  congr 1
  abel
end
/-- A proper subset of the additive shares is independent of the sum.
Translation of the unobserved slot gives the coupling. -/
theorem failed_and {I K : Type} [Fintype I] [DecidableEq I] [AddCommGroup K] [Fintype K]
    (seen : Set I) (i : I) (hi : i ∉ seen)
    (a b : I → K) (test : (seen → K) → ℝ) :
    let total : (I → K) →+ K := { toFun := fun f => ∑ j, f j,
                                    map_zero' := by simp,
                                    map_add' := by intros; simp [sum_add_distrib] }
    (Law.unif total.ker).avg (fun k => test (fun j => a j.val + k.val j.val)) =
    (Law.unif total.ker).avg (fun k => test (fun j => b j.val + k.val j.val)) := by
  intro total
  let c (j : I) := a j - b j
  let d : total.ker := ⟨c - Pi.single i (∑ j, c j), by
    change (∑ j, (c - (Pi.single i (∑ k, c k) : I → K)) j) = 0
    simp [sum_sub_distrib,Pi.single_apply]⟩
  refine Eq.trans (Law.avg_congr _ ?_) (Law.unif_perm (Equiv.addLeft d)
    (fun k => test (fun j => b j.val + k.val j.val)))
  intro k
  congr 1
  funext j
  have h : j.val ≠ i := by rintro e;exact hi (e ▸ j.property)
  change a j.val + k.val j.val = b j.val + ((c j.val - (Pi.single i (∑ k, c k) : I → K) j.val)+k.val j.val)
  rw [Pi.single_eq_of_ne h]
  unfold c
  abel

end Syndrome
end
#print axioms Syndrome.uniform_image
#print axioms Syndrome.restrict_uniform
#print axioms Syndrome.failed_and

noncomputable section
open scoped Classical
open Finset
namespace Syndrome

open BitShare
variable {Ω I : Type} [Fintype Ω] [Fintype I]
def chance (μ : Law Ω) (E : Ω → Prop) := μ.avg (fun ω => if E ω then 1 else 0)
theorem union_cost (μ : Law Ω) (E : I → Ω → Prop) :
    chance μ (fun ω => ∃ i, E i ω) ≤ ∑ i, chance μ (E i) := by
  unfold chance Law.avg
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.pos _).le
  have nn (i : I) : (0:ℝ) ≤ if E i ω then 1 else 0 := by split <;> norm_num
  dsimp only
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [hi,ite_true] using single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
  · exact sum_nonneg (fun i _ => nn i)
theorem rank_union {K : Type} [AddCommGroup K] [Fintype K] (cols : I → Finset Ω)
    (nonempty : ∀ i, (cols i).Nonempty) :
    chance (Law.unif (Ω → K)) (fun M => ∃ i, ∑ j ∈ cols i, M j = 0) ≤
      Fintype.card I * (Fintype.card K : ℝ)⁻¹ := by
  have h (i : I) : chance (Law.unif (Ω → K)) (fun M => ∑ j ∈ cols i, M j = 0) =
      (Fintype.card K : ℝ)⁻¹ := by
    let f : (Ω → K) →+ K :=
      { toFun := fun M => ∑ j ∈ cols i, M j
        map_zero' := by simp
        map_add' := by intros; simp [sum_add_distrib] }
    obtain ⟨j,hj⟩ := nonempty i
    have hs : Function.Surjective f := by
      intro x
      exact ⟨fun k => if k=j then x else 0, by simp [f,hj]⟩
    refine Eq.trans (uniform_image f hs (fun x => if x=0 then 1 else 0)) ?_
    simp [Law.unif_avg]
  refine (union_cost (Law.unif (Ω → K)) (fun i M => ∑ j ∈ cols i, M j = 0)).trans ?_
  simp [h]
theorem full_rank (cols : Finset Ω) (r : ℕ) :
    chance (Law.unif (Ω → Fin r → Bit))
      (fun M => ∃ s : ↥(cols.powerset.erase ∅), ∑ j ∈ s.val, M j = 0) ≤
        ((2:ℝ)^cols.card - 1) * ((2:ℝ)^r)⁻¹ := by
  have h := rank_union (K:=Fin r → Bit) (fun s : ↥(cols.powerset.erase ∅) => s.val)
    (fun s => nonempty_iff_ne_empty.mpr (mem_erase.mp s.property).1)
  rw [Fintype.card_coe,card_erase_of_mem (show (∅ : Finset Ω) ∈ cols.powerset by simp),card_powerset] at h
  simpa [card_erase_of_mem (show (∅ : Finset Ω) ∈ cols.powerset by simp),Bit,ZMod.card,
    Nat.cast_sub (show 1 ≤ 2^cols.card by exact Nat.one_le_pow _ _ (by norm_num))] using h
theorem covering (μ : Law Ω) (miss : I → Ω → Prop) (r : ℕ) {p : ℝ}
    (h : ∀ i, chance μ (miss i) ≤ p) (small : Fintype.card I * p^r < 1) :
    ∃ draws : Fin r → Ω, ∀ i, ∃ j, ¬ miss i (draws j) := by
  let ν := Law.pi (fun _ : Fin r => μ)
  let E (i : I) (f : Fin r → Ω) := ∀ j, miss i (f j)
  have hE (i : I) : chance ν (E i) ≤ p^r := by
    have he : chance ν (E i) = chance μ (miss i) ^ r := by
      have e := Law.pi_mass (fun _ : Fin r => μ)
        (fun _ ω => decide (miss i ω)) (fun _ => true)
      simp [funext_iff] at e
      refine Eq.trans (Law.avg_congr _ ?_) e
      intro ω
      by_cases hw : E i ω
      · simp [hw,show ∀ j, miss i (ω j) from hw]
      · simp [hw,show ¬ ∀ j, miss i (ω j) from hw]
    rw [he]
    apply pow_le_pow_left₀ _ (h i)
    exact sum_nonneg fun ω _ => mul_nonneg (μ.pos _).le (by dsimp only; split <;> norm_num)
  have H := (union_cost ν E).trans (sum_le_sum (fun i _ => hE i))
  by_contra! hn
  have hf (f : Fin r → Ω) : ∃ i, E i f := hn f
  simp only [chance,hf,ite_true,Law.avg_const,sum_const,card_univ,nsmul_eq_mul] at H
  linarith

end Syndrome
end
#print axioms Syndrome.rank_union
#print axioms Syndrome.full_rank
#print axioms Syndrome.covering

noncomputable section
open scoped Classical
open Finset
namespace Syndrome.Price

open Real Set
def P (z : ℝ) := 7*(1+z)/9
def R (z : ℝ) := (7-2*z)/9
def phi (d a w z : ℝ) := d*log (P z) + w*log (R z) - a*log z
def num (d a w z : ℝ) := d*z*(7-2*z)-2*w*z*(1+z)-a*(1+z)*(7-2*z)
lemma deriv_phi (d a w : ℝ) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (phi d a w) (num d a w z/(z*(1+z)*(7-2*z))) z := by
  have hp : 0 < P z := by unfold P; linarith [hz.1]
  have hr : 0 < R z := by unfold R; linarith [hz.2]
  have h : HasDerivAt P (7*1/9) z :=
    (((hasDerivAt_id' z).const_add 1).const_mul 7).div_const 9
  have g : HasDerivAt R (-(2*1)/9) z :=
    (((hasDerivAt_id' z).const_mul 2).const_sub 7).div_const 9
  have h1 : 1+z ≠ 0 := by linarith [hz.1]
  have h2 : 7-2*z ≠ 0 := by linarith [hz.2]
  have h2' : 7-z*2 ≠ 0 := by linarith [hz.2]
  have h3 : z ≠ 0 := hz.1.ne'
  convert ((((h.log hp.ne').const_mul d).add ((g.log hr.ne').const_mul w)).sub
    (((hasDerivAt_id' z).log h3).const_mul a)) using 1
  · rfl
  unfold num P R
  field_simp
  ring
theorem envelope (d a w : ℝ) {l r : ℝ} (hl : 0 < l) (hr : r ≤ 1)
    (h₁ : phi d a w l ≤ 0) (h₂ : phi d a w r ≤ 0)
    (noPeak : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≤ y →
      0 < num d a w x → 0 < num d a w y)
    {z : ℝ} (hz : z ∈ Icc l r) : phi d a w z ≤ 0 := by
  have H {x : ℝ} (hx : x ∈ Icc l r) := deriv_phi d a w
    (show x ∈ Ioc (0:ℝ) 1 from ⟨hl.trans_le hx.1,hx.2.trans hr⟩)
  have pos {x : ℝ} (hx : x ∈ Icc l r) : 0 < x*(1+x)*(7-2*x) :=
    mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.2])
  by_cases hs : 0 < num d a w z
  · have sub : Icc z r ⊆ Icc l r := Icc_subset_Icc hz.1 le_rfl
    apply le_trans _ h₂
    refine monotoneOn_of_deriv_nonneg (convex_Icc z r)
      (fun x hx => (H (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (H (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_ (left_mem_Icc.mpr hz.2) (right_mem_Icc.mpr hz.2) hz.2
    intro x hx
    have ht := interior_subset hx
    rw [(H (sub ht)).deriv]
    exact div_nonneg (noPeak _ hz _ (sub ht) ht.1 hs).le (pos (sub ht)).le
  · have sub : Icc l z ⊆ Icc l r := Icc_subset_Icc le_rfl hz.2
    apply le_trans _ h₁
    refine antitoneOn_of_deriv_nonpos (convex_Icc l z)
      (fun x hx => (H (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (H (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_ (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1
    intro x hx
    have ht := interior_subset hx
    rw [(H (sub ht)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt (fun h =>
      hs (noPeak _ (sub ht) _ hz ht.2 h))) (pos (sub ht)).le
lemma endpoint (d a w : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (h : P z ^ d * R z ^ w ≤ z ^ a) : phi d a w z ≤ 0 := by
  have p : 0 < P z := by unfold P;linarith
  have r : 0 < R z := by unfold R;linarith
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at he
  exact sub_nonpos.mpr he
lemma entropy (d a w : ℕ) (ha : 0 < (a:ℝ)) (hd : (a:ℝ) < d)
    (h : 2^w * (a:ℝ)^a * ((d:ℝ)-a)^(d-a) ≤ (d:ℝ)^d) :
    w*log 2 ≤ d*binEntropy ((a:ℝ)/d) := by
  have hd' : 0 < (d:ℝ) := by linarith
  have hda : 0 < (d:ℝ)-a := by linarith
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,Nat.cast_sub (by exact_mod_cast hd.le : a ≤ d)] at he
  rw [binEntropy,show 1-(a:ℝ)/d = ((d:ℝ)-a)/d by field_simp, log_inv, log_inv,
    log_div ha.ne' hd'.ne',log_div hda.ne' hd'.ne']
  field_simp
  nlinarith
def cert (z : ℝ) := ∃ d a w : ℝ, 0 < d ∧ 0 < a ∧ a < d ∧ 0 < w ∧
  w * log 2 ≤ d*binEntropy (a/d) ∧ phi d a w z ≤ 0
set_option maxHeartbeats 2400000 in
theorem continuous_prices {z : ℝ} (hl : 2/7 ≤ z) (hr : z ≤ 1) : cert z := by
  by_cases h : z ≤ 11/25
  · refine ⟨22,4,15,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · simpa using entropy 22 4 15 (by norm_num) (by norm_num) (by norm_num)
    refine envelope _ _ _ (by norm_num : (0:ℝ)<2/7) (by norm_num : (11:ℝ)/25 ≤ 1)
      ?_ ?_ ?_ ⟨hl,h⟩
    · simpa using endpoint 22 4 15 (z:=2/7) (by norm_num) (by norm_num) (by norm_num [P,R])
    · simpa using endpoint 22 4 15 (z:=11/25) (by norm_num) (by norm_num) (by norm_num [P,R])
    intro x hx y hy hxy hn
    unfold num at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 104-66*(x+y) by linarith [hx.2,hy.2])]
  by_cases k : z ≤ 1/2
  · refine ⟨53,11,39,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · simpa using entropy 53 11 39 (by norm_num) (by norm_num) (by norm_num)
    refine envelope _ _ _ (by norm_num : (0:ℝ)<11/25) (by norm_num : (1:ℝ)/2 ≤ 1)
      ?_ ?_ ?_ ⟨by linarith,k⟩
    · simpa using endpoint 53 11 39 (z:=11/25) (by norm_num) (by norm_num) (by norm_num [P,R])
    · simpa using endpoint 53 11 39 (z:=1/2) (by norm_num) (by norm_num) (by norm_num [P,R])
    intro x hx y hy hxy hn
    unfold num at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 238-162*(x+y) by linarith [hx.2,hy.2])]
  refine ⟨29,7,23,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · simpa using entropy 29 7 23 (by norm_num) (by norm_num) (by norm_num)
  refine envelope _ _ _ (by norm_num : (0:ℝ)<1/2) le_rfl ?_ ?_ ?_ ⟨by linarith,hr⟩
  · simpa using endpoint 29 7 23 (z:=1/2) (by norm_num) (by norm_num) (by norm_num [P,R])
  · simpa using endpoint 29 7 23 (z:=1) (by norm_num) (by norm_num) (by norm_num [P,R])
  intro x _ _ _ _ hn
  unfold num at hn
  nlinarith [sq_nonneg (90*x-61)]

end Syndrome.Price
end
#print axioms Syndrome.Price.envelope
#print axioms Syndrome.Price.continuous_prices

noncomputable section
open scoped Classical
open Finset
namespace Syndrome.Price

open Real Set
abbrev dom := Icc (0:ℝ) 1
def gain (v : ℝ) := binEntropy v - (1-v)*log 2
def bound (x : ℝ) := binEntropy x - log (9/7)
lemma tangent {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) : a*(log x-log a) ≤ x-a := by
  rcases ha.eq_or_lt with h|h
  · subst a; linarith
  have hl := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div hx.ne' h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl ha
  rwa [mul_sub a (x/a),mul_div_cancel₀ _ h.ne',mul_one] at hh
lemma upper {z x : ℝ} (hz : 0 < z) (hx : x ∈ dom) :
    log z*x + bound x ≤ log (P z) := by
  have h := tangent (div_pos hz (show 0 < 1+z by positivity)) hx.1
  have g := tangent (div_pos (by norm_num : (0:ℝ)<1) (show 0 < 1+z by positivity))
    (sub_nonneg.mpr hx.2)
  rw [log_div hz.ne' (by positivity)] at h
  rw [log_div one_ne_zero (by positivity), log_one] at g
  have he : z/(1+z) + 1/(1+z) = 1 := by field_simp; ring
  have hp : P z = (1+z)/(9/7) := by unfold P; ring
  rw [hp,log_div (by positivity) (by norm_num),bound,binEntropy,log_inv,log_inv]
  linarith
def alt (z c : ℝ) : Prop := P z ≤ z + exp (-c*log 2) ∨
    ∃ u ∈ dom, log (P z) ≤ log z*u + c*binEntropy u
lemma small {z c : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (hc : 0 ≤ c) : alt z c := by
  by_cases h : P z ≤ z + exp (-c*log 2)
  · exact Or.inl h
  right
  have hp : 0 < P z := by unfold P;linarith
  by_cases h0 : z ≤ 2/7
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by
      simpa using log_nonpos hp.le (show P z ≤ 1 by unfold P;linarith)⟩
  obtain ⟨d,a,w,hd,ha,had,hw,ent,he⟩ := continuous_prices (le_of_not_ge h0) hz'
  refine ⟨a/d,⟨(div_pos ha hd).le,(div_le_one hd).mpr had.le⟩,?_⟩
  have h1 : exp (-c*log 2) ≤ R z := by unfold P at h; unfold R; linarith
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp] at h2
  unfold phi at he
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_left_comm d (log z),mul_div_cancel₀ _ hd.ne']
  linarith only [he,mul_le_mul_of_nonneg_left ent hc,mul_le_mul_of_nonneg_left h2 hw.le]
lemma all_prices {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) : alt z c := by
  by_cases h : z ≤ 1
  · exact small hz h hc
  have h1 : 1 ≤ z := le_of_not_ge h
  rcases small (inv_pos.mpr hz) (inv_le_one_of_one_le₀ h1) hc with hl|⟨u,hu,hp⟩
  · left
    have he := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (log_nonneg (by norm_num : (1:ℝ)≤2)))
    have h2 := mul_le_mul_of_nonneg_left hl hz.le
    rw [mul_add,mul_inv_cancel₀ hz.ne'] at h2
    have h3 : z*P z⁻¹ = P z := by unfold P;field_simp;ring
    rw [h3] at h2
    nlinarith
  · right
    refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
    have h3 : P z⁻¹ = P z/z := by unfold P;field_simp;ring
    rw [h3, log_div (by unfold P;positivity) hz.ne',log_inv] at hp
    rw [binEntropy_one_sub]
    linarith
theorem support (s c : ℝ) (hc : 0 ≤ c) {x : ℝ} (hx : x ∈ dom) :
    (∃ v ∈ dom, s*x + bound x ≤ s*v + c*gain v + (1-c)*binEntropy v) ∨
    ∃ u ∈ dom, s*x + bound x ≤ s*u + c*binEntropy u := by
  let z := exp s
  have hz : 0 < z := exp_pos s
  have he : log z = s := log_exp s
  have h := upper hz hx
  rw [he] at h
  rcases all_prices hz hc with hl|⟨u,hu,hr⟩
  · left
    let p := exp (-c*log 2)
    have hp : 0 < p := exp_pos _
    have hs : 0 < z+p := by positivity
    have h' : log (P z) ≤ log (z+p) := log_le_log (by unfold P;positivity) hl
    refine ⟨z/(z+p),⟨(div_pos hz hs).le,(div_le_one hs).mpr (by linarith)⟩,
      (h.trans h').trans ?_⟩
    have hv : 1-z/(z+p) = p/(z+p) := by field_simp;ring
    have hw : log p = -c*log 2 := log_exp _
    unfold gain
    rw [binEntropy,hv,log_inv,log_inv,log_div hz.ne' hs.ne',log_div hp.ne' hs.ne',hw,he,← hv]
    exact le_of_eq (by ring)
  · rw [he] at hr
    exact Or.inr ⟨u,hu,h.trans hr⟩

end Syndrome.Price
end
#print axioms Syndrome.Price.upper
#print axioms Syndrome.Price.all_prices
#print axioms Syndrome.Price.support

noncomputable section
open scoped Classical
open Finset
namespace Syndrome.Price

open Real Set
abbrev Pt := ℝ × ℝ × ℝ
def side (f g : ℝ → ℝ) : Set Pt :=
  {p | p.1 ∈ dom ∧ p.2.1 ∈ Icc (-1) (f p.1) ∧ p.2.2 ∈ Icc (-1) (g p.1)}
def L := side gain binEntropy
def B := side binEntropy (fun _ => 0)
def mix := convexJoin ℝ L B
def goal (x : ℝ) : Set Pt := {x} ×ˢ (Ici (bound x) ×ˢ Ici (bound x))
lemma shape {f g : ℝ → ℝ} (hf : ConcaveOn ℝ dom f) (hg : ConcaveOn ℝ dom g) :
    Convex ℝ (side f g) := by
  intro x hx y hy a b ha hb h
  have aux (u v : ℝ) (hu : -1 ≤ u) (hv : -1 ≤ v) : -1 ≤ a*u+b*v := by
    nlinarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]
  refine ⟨hf.1 hx.1 hy.1 ha hb h, ⟨aux _ _ hx.2.1.1 hy.2.1.1,?_⟩,
    ⟨aux _ _ hx.2.2.1 hy.2.2.1,?_⟩⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.1.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.1.2 hb)).trans (hf.2 hx.1 hy.1 ha hb h)
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2.2 hb)).trans (hg.2 hx.1 hy.1 ha hb h)
lemma compact_side {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (uf : ∀ x ∈ dom, f x ≤ 1) (ug : ∀ x ∈ dom, g x ≤ 1) : IsCompact (side f g) := by
  refine (isCompact_Icc (a := ((0,-1,-1) : Pt)) (b := ((1,1,1) : Pt))).of_isClosed_subset ?_ ?_
  · have h1 : Continuous (fun x : Pt => x.2.1) := by fun_prop
    have h2 : Continuous (fun x : Pt => x.2.2) := by fun_prop
    have h0 : Continuous (fun x : Pt => x.1) := by fun_prop
    exact (isClosed_Icc.preimage h0).inter
      (((isClosed_le continuous_const h1).inter (isClosed_le h1 (hf.comp h0))).inter
      ((isClosed_le continuous_const h2).inter (isClosed_le h2 (hg.comp h0))))
  · intro x hx
    exact ⟨⟨hx.1.1,hx.2.1.1,hx.2.2.1⟩,hx.1.2,hx.2.1.2.trans (uf _ hx.1),
      hx.2.2.2.trans (ug _ hx.1)⟩
lemma bounds {v : ℝ} (hv : v ∈ dom) :
    -1 ≤ gain v ∧ gain v ≤ 1 ∧ 0 ≤ binEntropy v ∧ binEntropy v ≤ 1 := by
  have h1 := binEntropy_nonneg hv.1 hv.2
  have h2 : binEntropy v ≤ log 2 := binEntropy_le_log_two
  have h3 : 0 ≤ (1-v)*log 2 := mul_nonneg (sub_nonneg.mpr hv.2) (by linarith [log_two_gt_d9])
  have h4 := mul_nonneg hv.1 (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  unfold gain
  exact ⟨by linarith [log_two_lt_d9],by linarith [log_two_lt_d9],h1,by linarith [log_two_lt_d9]⟩
lemma left_mem {x : ℝ} (hx : x ∈ dom) : (x,gain x,binEntropy x) ∈ L :=
  ⟨hx,⟨(bounds hx).1,le_rfl⟩,⟨by linarith [(bounds hx).2.2.1],le_rfl⟩⟩
lemma right_mem {x : ℝ} (hx : x ∈ dom) : (x,binEntropy x,0) ∈ B :=
  ⟨hx,⟨by linarith [(bounds hx).2.2.1],le_rfl⟩,⟨by norm_num,le_rfl⟩⟩
theorem mix_convex : Convex ℝ mix := by
  have he := strictConcave_binEntropy.concaveOn
  have hg : ConcaveOn ℝ dom gain := by
    refine ⟨he.1,?_⟩
    intro x hx y hy a b ha hb h
    have he' := he.2 hx hy ha hb h
    simp only [smul_eq_mul,gain] at he' ⊢
    linarith [congrArg (fun w => w*log 2) h]
  exact (shape hg he).convexJoin (shape he (concaveOn_const 0 he.1))
theorem mix_compact : IsCompact mix := by
  have hL : IsCompact L := compact_side (by unfold gain;fun_prop) binEntropy_continuous
    (fun _ h => (bounds h).2.1) (fun _ h => (bounds h).2.2.2)
  have hB : IsCompact B := compact_side binEntropy_continuous continuous_const
    (fun _ h => (bounds h).2.2.2) (fun _ _ => zero_le_one)
  let p (a : ℝ × Pt × Pt) := a.1 • a.2.1 + (1-a.1) • a.2.2
  have he : mix = p '' (dom ×ˢ (L ×ˢ B)) := by
    ext y
    constructor
    · intro h
      obtain ⟨l,hl,r,hr,a,b,ha,hb,hs,he⟩ := mem_convexJoin.mp h
      refine ⟨(a,l,r),⟨⟨ha,by linarith⟩,hl,hr⟩,?_⟩
      change a • l + (1-a) • r = y
      rw [show 1-a=b by linarith,he]
    · rintro ⟨⟨a,l,r⟩,⟨ha,hl,hr⟩,rfl⟩
      exact mem_convexJoin.mpr ⟨l,hl,r,hr,a,1-a,ha.1,sub_nonneg.mpr ha.2,by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hL.prod hB)).image (by unfold p;fun_prop)

end Syndrome.Price
end
#print axioms Syndrome.Price.mix_convex
#print axioms Syndrome.Price.mix_compact

noncomputable section
open scoped Classical
open Finset
namespace Syndrome.Price

open Real Set
lemma nonnegative {a b r : ℝ} (h : ∀ t, 0 ≤ t → r < b+t*a) : 0 ≤ a := by
  by_contra! hn
  have h1 := h 0 le_rfl
  have h2 := h ((r-b)/a) (div_nonneg_of_nonpos (by linarith) hn.le)
  rw [div_mul_cancel₀ _ hn.ne] at h2
  linarith
theorem intersection {x : ℝ} (hx : x ∈ dom) : ∃ p ∈ mix, p ∈ goal x := by
  by_contra h
  have hd : Disjoint mix (goal x) := Set.disjoint_left.mpr (fun _ a b => h ⟨_,a,b⟩)
  obtain ⟨f,l,r,hl,hlr,hr⟩ := geometric_hahn_banach_compact_closed mix_convex mix_compact
    ((convex_singleton x).prod ((convex_Ici _).prod (convex_Ici _)))
    (isClosed_singleton.prod (isClosed_Ici.prod isClosed_Ici)) hd
  let s := f (1,0,0)
  let a := f (0,1,0)
  let b := f (0,0,1)
  have e (u v w : ℝ) : f (u,v,w) = u*s+v*a+w*b := by
    rw [show ((u,v,w) : Pt) = u • ((1,0,0) : Pt) + v • ((0,1,0) : Pt) +
        w • ((0,0,1) : Pt) by simp]
    simp only [map_add,map_smul,smul_eq_mul,s,a,b]
  have low (v w : ℝ) (hv : bound x ≤ v) (hw : bound x ≤ w) : r < x*s+v*a+w*b := by
    rw [← e]
    exact hr _ ⟨rfl,hv,hw⟩
  have A : 0 ≤ a := by
    refine nonnegative (b:=x*s+bound x*a+bound x*b) (r:=r) ?_
    intro t ht
    linarith [low (bound x+t) (bound x) (by linarith) le_rfl]
  have B' : 0 ≤ b := by
    refine nonnegative (b:=x*s+bound x*a+bound x*b) (r:=r) ?_
    intro t ht
    linarith [low (bound x) (bound x+t) le_rfl (by linarith)]
  have highL (v : ℝ) (hv : v ∈ dom) : v*s+gain v*a+binEntropy v*b < l := by
    rw [← e]
    exact hl _ (subset_convexJoin_left (show B.Nonempty from ⟨_,right_mem hx⟩) (left_mem hv))
  have highR (v : ℝ) (hv : v ∈ dom) : v*s+binEntropy v*a < l := by
    simpa only [e,zero_mul,add_zero] using hl _
      (subset_convexJoin_right (show L.Nonempty from ⟨_,left_mem hx⟩) (right_mem hv))
  have h0 := low _ _ le_rfl le_rfl
  have hab : 0 < a+b := by
    by_contra! hn
    have he : a=0 := by linarith
    have he' : b=0 := by linarith
    have h1 := highL x hx
    rw [he,he'] at h0 h1
    linarith
  have hw (u : ℝ) : (s/(a+b)*u)*(a+b) = s*u := by field_simp
  have ha : a/(a+b)*(a+b) = a := div_mul_cancel₀ _ hab.ne'
  rcases support (s/(a+b)) (a/(a+b)) (div_nonneg A hab.le) hx with ⟨v,hv,hv'⟩ | ⟨u,hu,hu'⟩
  · have hh := mul_le_mul_of_nonneg_right hv' hab.le
    rw [add_mul,hw,add_mul,add_mul,hw,mul_right_comm (a/(a+b)),ha,
        mul_right_comm (1-a/(a+b)),sub_mul,ha] at hh
    linarith only [hh,h0,highL v hv,hlr]
  · have hh := mul_le_mul_of_nonneg_right hu' hab.le
    rw [add_mul,hw,add_mul,hw,mul_right_comm (a/(a+b)),ha] at hh
    linarith only [hh,h0,highR u hu,hlr]
/-- Both charges in nats, including the entropy cost of covering. -/
theorem optimal_split {x : ℝ} (hx : x ∈ dom) :
    ∃ p ∈ dom, ∃ v ∈ dom, ∃ u ∈ dom, x = p*v + (1-p)*u ∧
      binEntropy x - p*binEntropy v - (1-p)*binEntropy u + p*(1-v)*log 2 ≤ log (9/7) ∧
      binEntropy x - p*binEntropy v ≤ log (9/7) := by
  obtain ⟨y,hy,ht⟩ := intersection hx
  obtain ⟨a,ha,b,hb,p,q,hp,hq,hs,rfl⟩ := mem_convexJoin.mp hy
  have e : 1-p = q := by linarith
  refine ⟨p,⟨hp,by linarith⟩,a.1,ha.1,b.1,hb.1,?_,?_,?_⟩
  · rw [e]; exact (show p*a.1+q*b.1=x from ht.1).symm
  · have h : bound x ≤ p*a.2.1+q*b.2.1 := ht.2.1
    have u := mul_le_mul_of_nonneg_left ha.2.1.2 hp
    unfold gain at u
    rw [e]
    unfold bound at h
    linarith only [h,u,mul_le_mul_of_nonneg_left hb.2.1.2 hq]
  · have h : bound x ≤ p*a.2.2+q*b.2.2 := ht.2.2
    have hh : b.2.2 ≤ 0 := hb.2.2.2
    unfold bound at h
    linarith only [h,mul_le_mul_of_nonneg_left ha.2.2.2 hp,mul_nonpos_of_nonneg_of_nonpos hq hh]
lemma log_cover (n k : ℕ) (hn : (9:ℕ)^n < 7^n * 2^k) :
    (n:ℝ)*log 9 < n*log 7 + k*log 2 := by
  have h : (9:ℝ)^n < 7^n * 2^k := by exact_mod_cast hn
  have hs := log_lt_log (pow_pos (by norm_num : (0:ℝ)<9) n) h
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hs
theorem exponent : logb 2 (9/7) < 0.362571 := by
  have hs := log_cover 1961 711 (by decide +kernel)
  rw [logb,log_div (by norm_num) (by norm_num),div_lt_iff₀ (by linarith [log_two_gt_d9])]
  norm_num at hs
  linarith [log_two_gt_d9]

end Syndrome.Price
end
#print axioms Syndrome.Price.intersection
#print axioms Syndrome.Price.optimal_split
#print axioms Syndrome.Price.exponent
