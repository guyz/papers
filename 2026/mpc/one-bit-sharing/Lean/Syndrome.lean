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

noncomputable section
open scoped Classical
open BitShare BitShare.Scheme BitShare.Rate Finset
namespace Syndrome

/-- A family of table sums. Visibility is a predicate on entire rows. -/
structure Layout (I Z R D Y : Type) where
  proj : D → R → Y
  see : Set I → Z → R → Prop
  gate : Z → D → Y → Scheme I
  works : ∀ A : Set I, A.Nonempty → ∀ z d y,
    (gate z d y).Works A (∃ r, see A z r ∧ proj d r = y)
  extend : ∀ A z, (∃ r, see A z r) →
    ∃ (u : R → R) (v : D → Y → Y), (∀ r, see A z (u r)) ∧
    (∀ r, see A z r → u r = r) ∧ (∀ d r, v d (proj d r) = proj d (u r))

abbrev Tables (Z D Y G : Type) := Z → D → Y → G

namespace Layout
variable {I Z R D Y G Ω : Type} (L : Layout I Z R D Y)
    [Fintype D] [AddCommGroup G]

def val (a : D → Y → G) (r : R) := ∑ d, a d (L.proj d r)
def add : Tables Z D Y G →+ (Z → R → G) where
  toFun a z := L.val (a z)
  map_zero' := by ext; simp [val]
  map_add' a b := by ext; simp [val,sum_add_distrib]

def agree (A : Set I) (f g : Z → R → G) := ∀ z r, L.see A z r → f z r = g z r

theorem shift (A : Set I) (a b : Tables Z D Y G) (h : L.agree A (L.add a) (L.add b)) :
    ∃ k : (L.add (G:=G)).ker, ∀ z d r, L.see A z r → b z d (L.proj d r) + k.val z d (L.proj d r) =
      a z d (L.proj d r) := by
  have hk (z : Z) : ∃ k : D → Y → G, (∀ r, L.val k r = 0) ∧
      ∀ d r, L.see A z r → b z d (L.proj d r) + k d (L.proj d r) = a z d (L.proj d r) := by
    by_cases he : ∃ r, L.see A z r
    · obtain ⟨u,v,hu,hv,hp⟩ := L.extend A z he
      refine ⟨fun d y => a z d (v d y) - b z d (v d y),fun r => ?_,fun d r hr => ?_⟩
      · simp only [val,hp,sum_sub_distrib]
        exact sub_eq_zero.mpr (h z (u r) (hu r))
      · simp only [hp,hv r hr]; abel
    · exact ⟨0,fun r => by simp [val],fun _ r hr => (he ⟨r,hr⟩).elim⟩
  choose k hz hv using hk
  exact ⟨⟨k,show L.add k = 0 from funext fun z => funext (hz z)⟩,hv⟩

variable [Fintype Z] [Fintype Y] [Fintype G] [Fintype Ω]
    (μ : Law Ω) (a : Bit → Ω → Tables Z D Y G) {w : ℕ} (enc : G ↪ (Fin w → Bit))

abbrev Slot (Z D Y : Type) (w : ℕ) := Z × D × Y × Fin w
def wire (i : Slot Z D Y w) := L.gate i.1 i.2.1 i.2.2.1
def paint (f : Tables Z D Y G) (i : Slot Z D Y w) := enc (f i.1 i.2.1 i.2.2.1) i.2.2.2

def build : Scheme I :=
  deliver (L.wire (w:=w)) (μ.prod (Law.unif (L.add (G:=G)).ker))
    (fun s p => paint enc (a s p.1 + p.2.val))

theorem read {A : Set I} (ha : A.Nonempty)
    (h : ∀ s t x y, L.agree A (L.add (a s x)) (L.add (a t y)) → s = t) :
    (L.build μ a enc).Reads A := by
  apply deliver_reads
  rintro s t ⟨x,k⟩ ⟨y,l⟩ ht
  apply h s t x y
  intro z r hr
  have he : L.add (a s x + k.val) z r = L.add (a t y + l.val) z r := by
    apply sum_congr rfl
    intro d _
    apply enc.injective
    funext j
    exact ht (z,d,L.proj d r,j) ((L.works A ha z d _).1 ⟨r,hr,rfl⟩)
  simpa only [map_add,show L.add k.val = 0 from k.property,
    show L.add l.val = 0 from l.property,add_zero] using he

variable [Fintype I]
theorem hide {A : Set I}
    (h : ∀ s t (g : Tables Z D Y G → ℝ),
      (∀ f f', L.agree A (L.add f) (L.add f') → g f = g f') →
      μ.avg (fun x => g (a s x)) = μ.avg (fun x => g (a t x))) :
    (L.build μ a enc).Hides A := by
  by_cases ha : A.Nonempty
  · apply deliver_hides
    intro s t g hg
    rw [Law.avg_prod,Law.avg_prod]
    apply h s t (fun f => (Law.unif (L.add (G:=G)).ker).avg fun k => g (paint enc (f+k.val)))
    intro f f' hf
    obtain ⟨k,hk⟩ := L.shift A f f' hf
    refine Eq.trans ?_ (Law.unif_perm (Equiv.addLeft k)
      (fun t : (L.add (G:=G)).ker => g (paint enc (f'+t.val))))
    apply Law.avg_congr
    intro t
    apply hg
    rintro ⟨z,d,y,j⟩
    by_cases hy : ∃ r, L.see A z r ∧ L.proj d r = y
    · obtain ⟨r,hr,rfl⟩ := hy
      left
      change enc (f z d _ + t.val z d _) j = enc (f' z d _ + (k.val z d _ + t.val z d _)) j
      rw [←add_assoc,hk _ _ _ hr]
    · exact Or.inr ((L.works A ha z d y).2 hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp ha]
    exact hides_empty _

end Layout
end Syndrome
end

noncomputable section
open scoped Classical
open BitShare BitShare.Scheme BitShare.Rate Finset
namespace Syndrome

structure Grid (I Z U X : Type) where
  need : Z → Set I
  row : U → X → Set I
  good : U → X → Prop

namespace Grid
variable {I Z U X : Type} (P : Grid I Z U X) {d : ℕ}
def visible (A : Set I) (x : U → X) := ∀ i, P.good i (x i) ∧ P.row i (x i) ⊆ A
def allowed (p : Fin d → U) (v : Fin d → X) (i : U) :=
  {x : X | P.good i x ∧ ∀ k, p k = i → x = v k}

variable [Fintype I] [Fintype X] [Fintype U]
def localGate (p : Fin d → U) (v : Fin d → X) (i : U) :=
  anyOf fun x : P.allowed p v i => Task.column (P.row i x.val)
def slot (z : Z) (p : Fin d → U) (v : Fin d → X) :=
  meet (Task.column (P.need z)) (allOf (P.localGate p v))

theorem column (H A : Set I) (h : A.Nonempty) : (Task.column H).Works A (H ⊆ A) :=
  ⟨fun e => Task.column_reads e h, Task.column_hides⟩

theorem slot_ok (z : Z) (p : Fin d → U) (v : Fin d → X) (A : Set I) (h : A.Nonempty) :
    (P.slot z p v).Works A (∃ r, (P.visible A r ∧ P.need z ⊆ A) ∧ r ∘ p = v) := by
  have h1 (i : U) : (P.localGate p v i).Works A (∃ x : P.allowed p v i, P.row i x.val ⊆ A) :=
    works_any (fun _ => column _ _ h)
  apply (works_meet h (column (P.need z) A h) (works_all h h1)).congr
  constructor
  · rintro ⟨hz,hr⟩
    choose x hx using hr
    exact ⟨fun i => (x i).val,⟨fun i => ⟨(x i).property.1,hx i⟩,hz⟩,
      funext fun j => (x (p j)).property.2 j rfl⟩
  · rintro ⟨r,⟨hr,hz⟩,rfl⟩
    refine ⟨hz,fun i => ⟨⟨r i,(hr i).1,?_⟩,(hr i).2⟩⟩
    intro k hk
    exact congrArg r hk.symm

def layout (d : ℕ) : Layout I Z (U → X) (Fin d → U) (Fin d → X) where
  proj p r := r ∘ p
  see A z r := P.visible A r ∧ P.need z ⊆ A
  gate := P.slot
  works A h := fun z p v => P.slot_ok z p v A h
  extend A z := by
    rintro ⟨r,hr,hz⟩
    let f (i : U) (x : X) := if P.good i x ∧ P.row i x ⊆ A then x else r i
    refine ⟨fun x i => f i (x i),fun p v j => f (p j) (v j),fun x => ⟨?_,hz⟩,?_,fun _ _ => rfl⟩
    · intro i
      dsimp only [f]
      split
      · assumption
      · exact hr i
    · intro x hx
      exact funext fun i => ite_eq_left (hx.1 i)

def budget (n u x : ℕ) : ℝ :=
  let z := ((n:ℝ)+2)^2
  1 + n + 2 + (z + (1 + n + u + u * (1+x*z)))

theorem fits (z : Z) (p : Fin d → U) (v : Fin d → X) :
    Fits (P.slot z p v) (budget (Fintype.card I) (Fintype.card U) (Fintype.card X)) := by
  let k := ((Fintype.card I:ℝ)+2)^2
  have h (i : U) : Fits (P.localGate p v i) (1+(Fintype.card X:ℝ)*k) := by
    apply (fits_any (fun x : P.allowed p v i => Task.column (P.row i x.val))
      (fun _ => fits_column _)).mono
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)) (sq_nonneg _))
  let B (b : Bool) := if b then k else
    1 + (Fintype.card I:ℝ) + Fintype.card U + Fintype.card U * (1+Fintype.card X*k)
  have hb (b : Bool) : Fits (if b then Task.column (P.need z) else allOf (P.localGate p v)) (B b) := by
    cases b
    · simpa [B,mul_add] using fits_all _ h
    · exact fits_column _
  apply (fits_all _ hb).mono
  simp [B,k,budget]

end Grid

def volume {I : Type} [Fintype I] (S : Scheme I) := ∑ i, lg (Fintype.card (S.Share i))

variable {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
theorem volume_deliver [DecidableEq J] (S : J → Scheme I) (μ : Law Ω) (x : Bit → Ω → J → Bit) :
    volume (deliver S μ x) = ∑ j, volume (S j) := by
  unfold volume
  rw [sum_comm (f:=fun j i => lg (Fintype.card ((S j).Share i)))]
  apply sum_congr rfl
  intro i _
  change lg (Fintype.card ((j : J) → (S j).Share i)) = _
  rw [Fintype.card_pi]
  exact lg_prod _ (fun j => share_pos (S j) i)
theorem vol_fits {S : Scheme I} {c : ℝ} (h : Fits S c) : volume S ≤ c := by
  let a := (seed_nonempty S).some
  have ha : S.law.w a ≤ 1 :=
    (single_le_sum (f:=S.law.w) (fun i _ => (S.law.pos i).le) (mem_univ a)).trans_eq S.law.sum
  unfold volume
  linarith only [h a,lg_mono (S.law.pos a) ha,lg_one]
theorem padded_vol (S : Scheme I) : (padded S:ℝ) ≤ volume S + Fintype.card I := by
  have hu := sum_le_sum (s:=univ)
    (fun i _ => (Nat.ceil_lt_add_one (lg_nat (share_pos S i))).le)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  rw [padded,Nat.cast_sum]
  exact hu
end Syndrome
end

noncomputable section
open scoped Classical
open BitShare BitShare.Scheme BitShare.Rate Finset
namespace Syndrome

variable {U X G : Type} [Fintype U] [AddCommGroup G] {d : ℕ}
def Low (d : ℕ) (f : (U → X) → G) :=
  ∃ a : (Fin d → U) → (Fin d → X) → G, ∀ r, ∑ p, a p (r ∘ p) = f r

theorem Low.one {f : (U → X) → G} (p : Fin d → U)
    (h : ∀ r s : U → X, r ∘ p = s ∘ p → f r = f s) : Low d f := by
  let t := Function.extend (fun r : U → X => r ∘ p) f (fun _ => (0:G))
  refine ⟨fun j => if j = p then t else 0,fun r => ?_⟩
  simp only [ite_apply,Pi.zero_apply,sum_ite_eq',mem_univ,ite_true]
  unfold t Function.extend
  split
  next he => exact h _ _ (Classical.choose_spec he)
  next he => exact (he ⟨r,rfl⟩).elim

theorem Low.const [Nonempty U] (g : G) : Low d (fun _ : U → X => g) :=
  Low.one (fun _ => Classical.arbitrary U) fun _ _ _ => rfl

theorem Low.plus {f g : (U → X) → G} (hf : Low d f) (hg : Low d g) :
    Low d (fun r => f r + g r) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun r => by simp only [Pi.add_apply,sum_add_distrib,ha,hb]⟩

theorem Low.sum {K : Type} [Fintype K] {f : (U → X) → K → G}
    (h : ∀ k, Low d (fun r => f r k)) : Low d (fun r => ∑ k, f r k) := by
  unfold Low at h
  choose a ha using h
  refine ⟨fun p v => ∑ k, a k p v,fun r => ?_⟩
  simp only
  rw [sum_comm]
  exact sum_congr rfl fun k _ => ha k r

theorem Low.map {H : Type} [AddCommGroup H] {f : (U → X) → G}
    (h : Low d f) (l : G →+ H) : Low d (fun r => l (f r)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨fun p v => l (a p v),fun r => by simp only [←ha r,map_sum]⟩

theorem Low.pair {H : Type} [AddCommGroup H] {f : (U → X) → G} {g : (U → X) → H}
    (hf : Low d f) (hg : Low d g) : Low d (fun r => (f r,g r)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun p v => (a p v,b p v),fun r => by apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,ha,hb]⟩

theorem Layout.vol {I Z R D Y G Ω : Type} [Fintype I] [Fintype Z] [Fintype D]
    [Fintype Y] [AddCommGroup G] [Fintype G] [Fintype Ω] (L : Layout I Z R D Y)
    (μ : Law Ω) (a : Bit → Ω → Tables Z D Y G) {w : ℕ} (enc : G ↪ (Fin w → Bit)) :
    volume (L.build μ a enc) = ∑ i : Layout.Slot Z D Y w, volume (L.wire i) := by
  unfold Layout.build
  exact volume_deliver _ _ _

namespace Source
variable {C M Ω I J B : Type} [Fintype C] [Fintype Ω] [Fintype M] [Fintype J]
    [Fintype I] [Fintype X] [Fintype B] [AddCommGroup M]
    (Q : Source C Ω M) (T : J → (U → X) → C) (A : B → C → Prop)

def data (s : Bit) (ω : J → Ω) : J ⊕ B → (U → X) → M × Bit
  | .inl j => fun r => (Q.Z (T j r) (ω j),0)
  | .inr b => fun r => (0,Q.header T A ω s r b)

def price (n u x j b d w : ℕ) : ℝ :=
  (j + (b:ℝ)) * (u^d * ((x:ℝ)^d * w)) * Grid.budget n u x

set_option maxHeartbeats 1600000 in
theorem realize (P : Grid I (J ⊕ B) U X) (plain : ∀ j, P.need (.inl j) = ∅)
    {w : ℕ} (enc : M × Bit ↪ (Fin w → Bit))
    (low : ∀ s ω z, Low d (Q.data T A s ω z)) :
    ∃ S : Scheme I,
      (∀ F : Set I, F.Nonempty → ∀ r, P.visible F r → ∀ b, P.need (.inr b) ⊆ F →
        (∀ j, ¬ A b (T j r)) → S.Reads F) ∧
      (∀ F : Set I, (∃ j c, (∀ r, P.visible F r → T j r = c) ∧
        ∀ b, P.need (.inr b) ⊆ F → A b c) → S.Hides F) ∧
      volume S ≤ price (Fintype.card I) (Fintype.card U) (Fintype.card X)
        (Fintype.card J) (Fintype.card B) d w := by
  unfold Low at low
  choose a ha using low
  let L := P.layout d
  let μ := Law.pi fun _ : J => Q.law
  have hex (s ω) : L.add (a s ω) = Q.data T A s ω := funext fun z => funext (ha s ω z)
  refine ⟨L.build μ a enc,?_,?_,?_⟩
  · intro F hn r hr b hb hd
    apply L.read μ a enc hn
    intro s t x y he
    rw [hex,hex] at he
    have hud (j) : Q.Z (T j r) (x j) = Q.Z (T j r) (y j) :=
      congrArg Prod.fst (he (.inl j) r ⟨hr,by rw [plain];exact Set.empty_subset _⟩)
    have hhd : Q.header T A x s r b = Q.header T A y t r b :=
      congrArg Prod.snd (he (.inr b) r ⟨hr,hb⟩)
    exact (Q.read T A r b hd x s).symm.trans (by rw [funext hud,hhd,Q.read _ _ _ _ hd])
  · rintro F ⟨j,c,hj,hc⟩
    apply L.hide
    intro s t g hg
    let R := {r // P.visible F r}
    let V := {b // P.need (.inr b) ⊆ F}
    let k : J → R → C := fun i r => T i r.val
    let e : V → C → Prop := fun b => A b.val
    let f (u : Bit × (J → Ω)) := Q.view k e u.2 u.1
    let l (u : Bit × (J → Ω)) := g (a u.1 u.2)
    let h := Function.extend f l (fun _ => (0:ℝ))
    have hh (u : Bit × (J → Ω)) : h (f u) = l u := by
      unfold h Function.extend
      split
      next he =>
        have eq := Classical.choose_spec he
        apply hg
        rw [hex,hex]
        rintro (i|b) r hr
        · exact Prod.ext (congrFun (congrFun (congrArg Prod.fst eq) i) (⟨r,hr.1⟩ : R)) rfl
        · exact Prod.ext rfl (congrFun (congrFun (congrArg Prod.snd eq) (⟨r,hr.1⟩ : R)) (⟨b,hr.2⟩ : V))
      next he => exact (he ⟨u,rfl⟩).elim
    exact (Law.avg_congr μ (fun ω => (hh (s,ω)).symm)).trans
      ((Q.joint k e j c (fun r => hj r.val r.property) (fun b => hc b.val b.property) s t h).trans
        (Law.avg_congr μ (fun ω => hh (t,ω))))
  · rw [Layout.vol]
    apply le_trans (sum_le_sum (fun i _ => vol_fits (P.fits i.1 i.2.1 i.2.2.1)))
    simp [Layout.Slot,price,nsmul_eq_mul]
end Source
end Syndrome
end

noncomputable section
open scoped Classical
open BitShare BitShare.Scheme BitShare.Rate Finset
namespace Syndrome
variable {a b : ℕ}
structure Tile (b : ℕ) where
  j : ℕ
  c : ℕ
  col : Fin c → Cube b
  ok : Cube b → Prop
  hash : Cube b → Fin j
  miss : Cube b → Cube b
  out : Fin j → Cube b → Cube b
  agree : ∀ x F, ok x → x ⊆ F → out (hash F) x = miss F
  safe : ∀ z x F, ok x → out z x = miss F → x ⊆ F

def Tile.hits (t : Tile b) (F : Cube b) :=
  ∃ x, t.ok x ∧ ∃ c, x ∪ t.col c = F
def Tile.size (t : Tile b) := t.j + t.c

def Pack (b N : ℕ) := ∃ (r : ℕ) (t : Fin r → Tile b),
  (∀ F, ∃ i, (t i).hits F) ∧ ∑ i, (t i).size ≤ N

namespace Tile
variable {I : Type} (e : I ↪ (Fin a × Fin b)) (t : Fin a → Tile b)
def cut (F : Set I) (i : Fin a) : Cube b := univ.filter fun k => ∀ p, e p = (i,k) → p ∈ F
def atRow (i : Fin a) (x : Cube b) : Set I := {p | (e p).1 = i ∧ (e p).2 ∈ x}
theorem within (F : Set I) (i : Fin a) (x : Cube b) :
    atRow e i x ⊆ F ↔ x ⊆ cut e F i := by
  constructor
  · intro h k hk
    exact mem_filter.mpr ⟨mem_univ _,fun p hp => h (by simp [atRow,hp,hk])⟩
  · rintro h p ⟨hp,hk⟩
    exact (mem_filter.mp (h hk)).2 p (Prod.ext hp rfl)

abbrev J := (i : Fin a) → Fin (t i).j
abbrev B := (i : Fin a) → Fin (t i).c
def grid : Grid I (J t ⊕ B t) (Fin a) (Cube b) where
  need := Sum.elim (fun _ => ∅) (fun c => ⋃ i, atRow e i ((t i).col (c i)))
  good i := (t i).ok
  row := atRow e

def wordIndex (a b : ℕ) : (Fin a × Fin b) × Bool ≃ Fin (2*(a*b)) :=
  Fintype.equivFinOfCardEq (by simp [mul_comm])
def bitPair (r : Fin a → Cube b) (i : Fin a × Fin b) :=
  wordIndex a b (i,decide (i.2 ∈ r i.1))
def code (r : Fin a → Cube b) : Word (2*(a*b)) (a*b) :=
  ⟨univ.image (bitPair r),mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_image_of_injective _ (show Function.Injective (bitPair r) from fun _ _ h =>
      congrArg Prod.fst ((wordIndex _ _).injective h))]
    simp⟩⟩
theorem in_code (r : Fin a → Cube b) (i : Fin a × Fin b) (d : Bool) :
    wordIndex a b (i,d) ∈ (code r).val ↔ decide (i.2 ∈ r i.1) = d := by
  simp [code,bitPair]
theorem code_inj : Function.Injective (code (a:=a) (b:=b)) := by
  intro r s h
  funext i
  ext k
  simpa only [in_code,decide_eq_true_eq] using
    (show wordIndex a b ((i,k),true) ∈ (code r).val ↔ wordIndex a b ((i,k),true) ∈ (code s).val by rw [h])
def label (z : J t) (r : Fin a → Cube b) :=
  code fun i => (t i).out (z i) (r i)
def covers (F : Set I) := ∀ i, (t i).hits (cut e F i)
def pos (T : Scheme.Task I) (c : B t) (r : Fin a → Cube b) :=
  (∀ i, (t i).ok (r i)) ∧ ∃ H ∈ T.P, ∀ i, cut e H i ⊆ r i ∪ (t i).col (c i)
def on (T : Scheme.Task I) (c : B t) (w : Word (2*(a*b)) (a*b)) :=
  ∀ r, pos e t T c r → ∀ z, label t z r ≠ w
theorem secure (T : Scheme.Task I) (F : Set I) (hF : F ∈ T.F) :
    ∃ z w, (∀ r, (grid e t).visible F r → label t z r = w) ∧
      ∀ c, (grid e t).need (.inr c) ⊆ F → on e t T c w := by
  refine ⟨fun i => (t i).hash (cut e F i),code (fun i => (t i).miss (cut e F i)),?_,?_⟩
  · intro r hr
    exact congrArg code (funext fun i => (t i).agree _ _ (hr i).1 ((within e F i _).mp (hr i).2))
  · rintro c hc r ⟨hr,H,hH,h⟩ z hz
    apply T.sep H hH F hF
    intro p hp
    let i := (e p).1
    have hh : (e p).2 ∈ cut e H i :=
      mem_filter.mpr ⟨mem_univ _,fun q hq => (e.injective (show e q = e p from hq)).symm ▸ hp⟩
    rcases mem_union.mp (h i hh) with h₁|h₂
    · have eq := congrFun (code_inj hz) i
      exact (mem_filter.mp ((t i).safe _ _ _ (hr i) eq h₁)).2 p rfl
    · exact hc (Set.mem_iUnion.mpr ⟨i,rfl,h₂⟩)

theorem open_row (T : Scheme.Task I) (F : Set I) (hF : F ∈ T.P) (h : covers e t F) :
    ∃ r, (grid e t).visible F r ∧ ∃ c, (grid e t).need (.inr c) ⊆ F ∧
      ∀ z, ¬ on e t T c (label t z r) := by
  unfold covers Tile.hits at h
  choose r hr c hc using h
  refine ⟨r,fun i => ⟨hr i,(within e F i _).mpr ((subset_union_left).trans (hc i).le)⟩,c,
    Set.iUnion_subset (fun i => (within e F i _).mpr (subset_union_right.trans (hc i).le)),?_⟩
  exact fun z h => h r ⟨hr,F,hF,fun i => (hc i).ge⟩ z rfl
end Tile
end Syndrome
end

noncomputable section
open scoped Classical
open BitShare BitShare.Input Finset
namespace Syndrome
variable {U X G I J B : Type} [Fintype U] [Nonempty U] [Fintype I] [Fintype X] [Fintype J] [Fintype B]
  {n m d : ℕ}

def Local (T : J → (U → X) → Word n m) : Prop :=
  ∀ i, ∃ u : U, ∀ j (r s : U → X), r u = s u → (i ∈ (T j r).val ↔ i ∈ (T j s).val)

omit [Fintype X] [Fintype J] in
theorem Local.eval {T : J → (U → X) → Word n m} (ht : Local T) (j : J)
    {F : Type} [Field F] {k : ℕ} (hk : k ≤ d) (i : Coord n k)
    [AddCommGroup G] (g : F → G) : Low d (fun r => g (evalV F k (T j r).val i)) := by
  choose u hu using ht
  have hc : Fintype.card ↥i.2.val ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp i.2.property).2]
    exact le_trans (Nat.le_of_lt_succ i.1.isLt) hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let p := Function.extend e (fun a => u a.val) (fun _ => Classical.arbitrary U)
  apply Low.one p
  intro r s hrs
  have h (a) (ha : a ∈ i.2.val) : r (u a) = s (u a) := by
    simpa only [Function.comp_apply,p,e.injective.extend_apply] using congrFun hrs (e ⟨a,ha⟩)
  have eq : i.2.val ⊆ (T j r).val ↔ i.2.val ⊆ (T j s).val :=
    ⟨fun a b hb => (hu b j r s (h b hb)).mp (a hb),fun a b hb => (hu b j r s (h b hb)).mpr (a hb)⟩
  simp only [evalV,eq]

omit [Fintype X] [Nonempty U] in
theorem Low.pi {D : Type} [AddCommGroup G] {f : (U → X) → D → G}
    (h : ∀ i, Low d (fun r => f r i)) : Low d f := by
  unfold Low at h
  choose a ha using h
  exact ⟨fun p v i => a i p v,fun r => funext fun i => by rw [Finset.sum_apply];exact ha i r⟩

def width (n d : ℕ) := 2*(5+n)*((n+2)^d+1)*(n+2)^d+1

omit [Fintype X] [Fintype B] in
theorem low_header {Ω M : Type} [Fintype Ω] (Q : Source (Word n m) Ω M) (j : ℕ)
    (T : J → (U → X) → Word n m) (ht : Local T) (A : B → Word n m → Prop)
    (h2 : 2^j-1 ≤ d) (hh : ∀ c e, Q.hit c e ↔ coeffU Bit (2^j-1) e.val ⬝ᵥ evalV Bit (2^j-1) c.val = 1)
    (ω : J → Ω) (s : Bit) (b : B) : Low d (fun r => Q.header T A ω s r b) := by
  refine Low.plus (Low.const s) ?_
  refine Low.sum (f:=fun r => Q.term T A ω r b) ?_
  intro i
  let f := if A b i.2 then Q.key i.2 (ω i.1) else 0
  have eq (r) : Q.term T A ω r b i =
      ∑ e, coeffU Bit (2^j-1) i.2.val e * evalV Bit (2^j-1) (T i.1 r).val e * f := by
    rw [←sum_mul,←dotProduct]
    simp only [Source.term,hh]
    have bin : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases bin (coeffU Bit (2^j-1) i.2.val ⬝ᵥ evalV Bit (2^j-1) (T i.1 r).val) with h|h <;>
      simp [h,f]
  simp only [eq]
  exact Low.sum (f:=fun r e => coeffU Bit (2^j-1) i.2.val e * evalV Bit (2^j-1) (T i.1 r).val e * f) fun e => ht.eval i.1 h2 e (fun x : Bit => coeffU Bit (2^j-1) i.2.val e * x * f)

set_option maxHeartbeats 225000 in
theorem field_data {F : Type} [Field F] [Fintype F] [CharP F 3]
    (hf : Fintype.card F = 3^(5+n+0)) (P : Grid I (J ⊕ B) U X) (plain : ∀ j, P.need (.inl j) = ∅)
    (T : J → (U → X) → Word n m) (ht : Local T) (hm : m ≤ n) (A : B → Word n m → Prop)
    (v : ℕ) (hv : n ≤ v^2) :
    ∃ S : Scheme I,
      (∀ F : Set I, F.Nonempty → ∀ r, P.visible F r → ∀ b, P.need (.inr b) ⊆ F →
        (∀ j, ¬ A b (T j r)) → S.Reads F) ∧
      (∀ F : Set I, (∃ j c, (∀ r, P.visible F r → T j r = c) ∧
        ∀ b, P.need (.inr b) ⊆ F → A b c) → S.Hides F) ∧
      volume S ≤ Source.price (Fintype.card I) (Fintype.card U) (Fintype.card X)
        (Fintype.card J) (Fintype.card B) (3*(v+1)) (width n (3*(v+1))) := by
  let := word_nonempty hm
  let j := Nat.clog 2 (v+1)
  let k := Nat.clog 3 (v+1)
  let d := 3*(v+1)
  have hk : n < 2^j * 3^k := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (v+1))
      (Nat.le_pow_clog (by decide : 1 < 3) (v+1)))
    nlinarith
  have h3 : 3^k-1 ≤ d := by have h := clog_bound (b:=3) (by decide) v; unfold k d; omega
  have h2 : 2^j-1 ≤ d := by have h := clog_bound (b:=2) (by decide) v; unfold j d; omega
  let D := Coord n (3^k-1)
  let L := Fin (Fintype.card D+1)
  obtain ⟨hc,hp,hb⟩ := Input.weight (m:=m) hf
  obtain ⟨bits,err,h₀,h₁,h₂,-⟩ := Input.round (F:=F) (fun _ : Word n m => fun _ : Bit => (1/2 : ℝ))
    (fun _ _ => by norm_num) (fun _ => by norm_num [Bit,ZMod.card])
    (fun _ _ _ => by simpa only [pow_zero] using hp)
  obtain ⟨a,ha⟩ := Input.seed hc (Fintype.card D+1)
  let Y : Tilt (Word n m) F D L :=
    { u := fun c => coeffU F (3^k-1) c.val
      v := fun c => evalV F (3^k-1) c.val
      diag := fun c => Input.diagonal _ _ _
      A := a
      onto := ha
      err := err
      zero := h₀
      small := h₁ }
  let hit (c e : Word n m) := coeffU Bit (2^j-1) e.val ⬝ᵥ evalV Bit (2^j-1) c.val = 1
  have cross (c e) (h : c ≠ e) (he : hit c e) : Y.q c e = 0 :=
    (Input.matching F j k hk c.val e.val ((word_card c).trans (word_card e).symm)
      (fun ht => h (Subtype.ext ht))).resolve_right (by rw [show _ = (1:Bit) from he];exact one_ne_zero)
  have bal (c) (s t : Bit) (g : Bit → ℝ) :
      (∑ x, (1+Y.err c x)*g (s+bits c x)) = ∑ x, (1+Y.err c x)*g (t+bits c x) := by
    have H (b : Bit) : (∑ x, (1+Y.err c x)*g (b+bits c x)) =
        Fintype.card F * ∑ y, (1/2 : ℝ)*g y :=
      (h₂ c (fun y => g (b+y))).trans (congrArg (fun z : ℝ => Fintype.card F*z)
        (Equiv.sum_comp (Equiv.addLeft b) (fun y => (1/2 : ℝ)*g y)))
    exact (H s).trans (H t).symm
  let Q := tilted Y bits hit (fun c => Input.diagonal _ _ _) cross bal
  have hD : Fintype.card D ≤ (n+2)^d :=
    (coord_bound _ _).trans (Nat.pow_le_pow_right (by omega) h3)
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Tilt.RSpace D L F × Bit) ≤ Fintype.card (Fin (width n d) → Bit) by
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]
      unfold width
      conv_rhs => rw [pow_succ, pow_mul 2 _ ((n+2)^d),pow_mul 2 (2*(5+n))]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left ((Nat.pow_le_pow_left hb _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ hD))) _).trans
        (Nat.pow_le_pow_right (by positivity) hD)))
  let : DecidableEq L := fun a b => Classical.propDecidable (a=b)
  refine Source.realize (d:=d) Q T A P plain enc ?_
  rintro s ω (z|b)
  · change Low d (fun r => (Y.Z (T z r) (ω z), (0 : Bit)))
    refine Low.pair ?_ (Low.const _)
    refine Low.plus (Low.const (ω z).2) ?_
    exact Low.pi (f:=fun r => Y.shear (T z r) (ω z).1) fun i => ht.eval z h3 i (fun x : F => x • (ω z).1)
  · change Low d (fun r => ((0 : Tilt.RSpace D L F), Q.header T A ω s r b))
    exact Low.pair (Low.const _) (low_header Q j T ht A h2 (fun _ _ => Iff.rfl) ω s b)
end Syndrome
end

noncomputable section
open scoped Classical
open BitShare BitShare.Rate Finset
namespace Syndrome
namespace MatrixCover
variable {l s w u b : ℕ}
abbrev Mat (l w : ℕ) := Fin l → Fin w → Bit
def fail (x : Cube l) (M : Mat l w) := ∃ t : ↥(xᶜ.powerset.erase ∅), ∑ i ∈ t.val, M i = 0

theorem generic {Ω A : Type} [Fintype Ω] [Fintype A] (C : A → Finset Ω)
    (r : ℕ) (h : ∀ i, (C i).card = r) (hc : Fintype.card A ≤ 2^l) :
    ∃ f : Fin (l+1) → Ω → Fin (r+1) → Bit, ∀ x, ∃ i, ∀ t : Finset Ω,
      t ≠ ∅ → t ⊆ C x → ∑ j ∈ t, f i j ≠ 0 := by
  have sm : (Fintype.card A:ℝ) * ((2:ℝ)⁻¹)^(l+1) < 1 := by
    rw [inv_pow,←div_eq_mul_inv,div_lt_one (by positivity)]
    exact_mod_cast hc.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self l))
  have hp (x : A) : chance (Law.unif (Ω → Fin (r+1) → Bit))
      (fun M => ∃ t : ↥((C x).powerset.erase ∅), ∑ i ∈ t.val, M i = 0) ≤ (2:ℝ)⁻¹ := by
    refine (full_rank (C x) (r+1)).trans ?_
    rw [h,pow_succ,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨f,hf⟩ := covering _ _ _ hp sm
  refine ⟨f,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hf x
  exact ⟨i,fun t ht ht' h0 => hi ⟨⟨t,mem_erase.mpr ⟨ht,mem_powerset.mpr ht'⟩⟩,h0⟩⟩

theorem enough (l s : ℕ) :
    ∃ f : Fin (l+1) → Mat l (l-s+1), ∀ x : Cube l, x.card = s → ∃ i, ¬fail x (f i) := by
  obtain ⟨f,h⟩ := generic (l:=l) (fun x : Slice l s => x.valᶜ) (l-s)
    (fun x => by rw [card_compl,Fintype.card_fin,x.property]) (by rw [slice_card];exact Nat.choose_le_two_pow _ _)
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h ⟨x,hx⟩
  refine ⟨i,?_⟩
  rintro ⟨⟨t,ht⟩,he⟩
  exact hi t (mem_erase.mp ht).1 (mem_powerset.mp (mem_erase.mp ht).2) he

theorem inj (M : Mat l w) (x : Cube l) (h : ¬fail x M) (u v : Cube l)
    (hu : u ⊆ xᶜ) (hv : v ⊆ xᶜ) (he : ∑ i ∈ u, M i = ∑ i ∈ v, M i) : u = v := by
  by_contra hne
  let S := (u \ v) ∪ (v \ u)
  have hn : S ≠ ∅ := by
    intro hz
    apply hne
    ext i
    have hi : i ∉ S := by rw [hz];simp
    simp [S] at hi
    tauto
  have hs : S ⊆ xᶜ := union_subset (sdiff_subset.trans hu) (sdiff_subset.trans hv)
  apply h
  refine ⟨⟨S,mem_erase.mpr ⟨hn,mem_powerset.mpr hs⟩⟩,?_⟩
  have hh : ∑ i ∈ u \ v, M i = ∑ i ∈ v \ u, M i := by
    have hu' := sum_sdiff (f:=M) (inter_subset_left (s₁:=u) (s₂:=v))
    have hv' := sum_sdiff (f:=M) (inter_subset_right (s₁:=u) (s₂:=v))
    rw [show u \ (u ∩ v) = u \ v by ext; simp] at hu'
    rw [show v \ (u ∩ v) = v \ u by ext; simp] at hv'
    exact add_right_cancel (hu'.trans (he.trans hv'.symm))
  have hdis : Disjoint (u \ v) (v \ u) := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  change ∑ i ∈ (u \ v) ∪ (v \ u), M i = 0
  rw [sum_union hdis,hh]
  funext j
  exact (show ∀ x : Bit, x+x = 0 by decide) _

def flatten (w : ℕ) : (Fin w → Bit) ≃ Fin (2^w) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,ZMod.card])
def solve (M : Mat l w) (z : Fin (2^w)) (x : Cube l) : Cube l :=
  if h : ∃ y ⊆ xᶜ, flatten w (∑ i ∈ y, M i) = z then h.choose else ∅
theorem outside (M : Mat l w) (z x) : solve M z x ⊆ xᶜ := by
  unfold solve
  split
  next h => exact h.choose_spec.1
  next => exact empty_subset _
theorem found (M : Mat l w) (x F : Cube l) (hx : ¬fail x M) (h : x ⊆ F) :
    solve M (flatten w (∑ i ∈ Fᶜ, M i)) x = Fᶜ := by
  have hd : Fᶜ ⊆ xᶜ := compl_le_compl h
  have he : ∃ y ⊆ xᶜ, flatten w (∑ i ∈ y, M i) = flatten w (∑ i ∈ Fᶜ, M i) := ⟨_,hd,rfl⟩
  rw [solve,dite_eq_left he]
  exact inj M x hx _ _ he.choose_spec.1 hd ((flatten w).injective he.choose_spec.2)

def cols (u d : ℕ) : Slice u d ≃ Fin (u.choose d) := Fintype.equivFinOfCardEq (slice_card _ _)
def tile (e : Cube b ≃o Cube l × Cube u) (M : Mat l w) (s d : ℕ) : Tile b where
  j := 2^w
  c := u.choose d
  col i := e.symm (∅,((cols u d).symm i).val)
  ok x := (e x).1.card = s ∧ (e x).2 = ∅ ∧ ¬fail (e x).1 M
  hash F := flatten w (∑ i ∈ (e F).1ᶜ, M i)
  miss F := e.symm ((e F).1ᶜ,∅)
  out z x := e.symm (solve M z (e x).1,∅)
  agree x F hx h := by rw [found M _ _ hx.2.2 (e.monotone h).1]
  safe z x F hx he := by
    have he' := congrArg Prod.fst (e.symm.injective he)
    have hd := outside M z (e x).1
    rw [show solve M z (e x).1 = (e F).1ᶜ from he'] at hd
    exact e.le_iff_le.mp ⟨compl_le_compl_iff_le.mp hd,by rw [hx.2.1]; exact empty_subset _⟩

theorem layer (ht : b = l+u) (hs : s ≤ l) {d : ℕ} (hd : d ≤ u) :
    ∃ (r : ℕ) (t : Fin r → Tile b),
      (∀ F : Cube b, F.card = s+d → ∃ i, (t i).hits F) ∧
      ∑ i, (t i).size * (l.choose s * u.choose d) ≤
        ((b+2)*b.choose (s+d)) * ((l+1)*(2^(l-s+1)+u.choose d)) := by
  obtain ⟨m,_,hm,g,hg⟩ := partition_cover ht hs hd
  obtain ⟨f,hf⟩ := enough l s
  let E := finProdFinEquiv (m:=m) (n:=l+1)
  refine ⟨m*(l+1),fun p => tile (g (E.symm p).1) (f (E.symm p).2) s d,?_,?_⟩
  · intro F h
    obtain ⟨i,hi,hi'⟩ := hg F h
    obtain ⟨j,hj⟩ := hf _ hi
    refine ⟨E (i,j),?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨(g i).symm (((g i) F).1,∅),?_,cols u d ⟨_,hi'⟩,?_⟩
    · simpa [tile,hi] using hj
    · apply (g i).injective
      rw [show ∀ x y, g i (x ∪ y) = (g i x) ⊔ (g i y) from fun x y => (g i).map_sup x y]
      simp [tile,Prod.sup_def]
  · simp only [Tile.size,tile,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply le_trans _ (Nat.mul_le_mul_right _ hm)
    exact le_of_eq (by ring)
end MatrixCover
end Syndrome
end

noncomputable section
open Real Finset BitShare.Rate Filter
namespace Syndrome.Cost
def W (x y : ℝ) := negMulLog x + negMulLog y - negMulLog (x+y)
theorem smul (c x y : ℝ) : W (c*x) (c*y) = c*W x y := by
  unfold W
  rw [←mul_add,negMulLog_mul,negMulLog_mul,negMulLog_mul]; ring
theorem bin (p v : ℝ) : W (p*v) (p*(1-v)) = p*binEntropy v := by
  rw [smul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [W]
theorem sandwich {k b : ℕ} (h : k ≤ b) :
    log (b.choose k) ≤ W k ((b:ℝ)-k) ∧ W k ((b:ℝ)-k) ≤ log (b.choose k) + log (b+1) := by
  have hh : 0 ≤ log ((b:ℝ)+1) := log_nonneg (by simp)
  rcases eq_or_ne k 0 with rfl|hk
  · simpa [W] using hh
  rcases h.eq_or_lt with rfl|hl
  · simpa [W] using hh
  have hb : 0 < b := by omega
  have hk0 : 0 < k := by omega
  let v := (k:ℝ)/b
  have hp : 0 < v := by unfold v; positivity
  have hq : 0 < 1-v := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < b)).mpr (by exact_mod_cast hl))
  have he : b*v = (k:ℝ) := mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)
  have hW : W k ((b:ℝ)-k) = (k * (-lg v) + ((b:ℝ)-k) * (-lg (1-v))) * log 2 := by
    have hz := bin (b:ℝ) v
    rw [mul_sub,mul_one,he] at hz
    rw [hz,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog,lg,logb]
    field_simp
    linear_combination ( -log v + log (1-v)) * he
  have p : 0 < log 2 := log_pos (by norm_num)
  rw [hW]
  constructor
  · simpa [lg,logb,ne_of_gt p] using mul_le_mul_of_nonneg_right (tangent h hp hq (by linarith)) p.le
  · have hu := mul_le_mul_of_nonneg_right (lower_choose h hp hq (by linarith) he) p.le
    rw [add_mul (lg (b.choose k))] at hu
    simpa only [lg,logb,div_mul_cancel₀ _ p.ne'] using hu

theorem close {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∀ x y s t : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
      0 ≤ s → 0 ≤ t → s+t ≤ b → |s-b*x| ≤ 1 → |t-b*y| ≤ 1 →
      (b:ℝ)*W x y ≤ W s t + η*b := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.uniformContinuousOn_of_continuous
      continuous_negMulLog.continuousOn) (η/3) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/δ)),
    eventually_gt_atTop 0] with b hb hb'
  have h0 : (0:ℝ) < b := by exact_mod_cast hb'
  have H (x s : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ b)
      (he : |s-b*x| ≤ 2) : |negMulLog (s/b) - negMulLog x| < η/3 := by
    rw [←Real.dist_eq]
    apply hu _ (show s / b ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg hs h0.le,(div_le_one h0).mpr hs'⟩) _ ⟨hx,hx'⟩
    rw [Real.dist_eq,div_sub' h0.ne',abs_div,abs_of_pos h0,div_lt_iff₀ h0]
    linarith [(div_lt_iff₀ hδ).mp hb]
  intro x y s t hx hy hxy hs ht hst h₁ h₂
  have X := H x s hx (by linarith) hs (by linarith) (by linarith)
  have Y := H y t hy (by linarith) ht (by linarith) (by linarith)
  have Z := H (x+y) (s+t) (by linarith) hxy (by linarith) hst (by
    rw [mul_add];exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]))
  rw [add_div] at Z
  have hz : W x y ≤ W (s/b) (t/b) + η := by
    unfold W
    linarith only [(abs_lt.mp X).1,(abs_lt.mp Y).1,(abs_lt.mp Z).2]
  have h := mul_le_mul_of_nonneg_left hz h0.le
  rwa [mul_add,←smul _ (s/b),mul_div_cancel₀ _ h0.ne',mul_div_cancel₀ _ h0.ne',mul_comm _ η] at h
end Syndrome.Cost
end

noncomputable section
open Real Finset BitShare.Rate Filter
namespace Syndrome.Cost

theorem tiny {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, log ((b:ℝ)+2) ≤ η*b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((η-log (η/2))/(η/2)))] with b hb
  have t := Real.log_le_sub_one_of_pos (show 0 < (η/2)*((b:ℝ)+2) by positivity)
  rw [log_mul (by positivity) (by positivity)] at t
  linarith [(div_lt_iff₀ (by positivity : 0 < η/2)).mp hb]

set_option maxHeartbeats 1000000 in
theorem prices {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∀ k ≤ b, ∃ l s u d : ℕ, b = l+u ∧ k = s+d ∧ s ≤ l ∧ d ≤ u ∧
      log (b.choose k) - log (l.choose s) - log (u.choose d) + ((l:ℝ)-s)*log 2 ≤
        (log (9/7)+4*η)*b ∧
      log (b.choose k) - log (l.choose s) ≤ (log (9/7)+4*η)*b := by
  filter_upwards [close hη,tiny hη,eventually_gt_atTop 0] with b hc ht hb
  intro k hk
  let x := (k:ℝ)/b
  have hb' : (0:ℝ) < b := by positivity
  have hx : x ∈ Price.dom := ⟨by unfold x;positivity,(div_le_one hb').mpr (by exact_mod_cast hk)⟩
  have hx' : (b:ℝ)*x = k := mul_div_cancel₀ _ hb'.ne'
  obtain ⟨p,hp,v,hv,w,hw,eq,h1,h2⟩ := Price.optimal_split hx
  let y := p*v
  let z := p*(1-v)
  let q := (1-p)*w
  let r := (1-p)*(1-w)
  have hy : 0 ≤ y := mul_nonneg hp.1 hv.1
  have hz : 0 ≤ z := mul_nonneg hp.1 (sub_nonneg.mpr hv.2)
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hp.2) hw.1
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hw.2)
  have e1 : (b:ℝ)*y+b*q = k := by rw [←mul_add,show y+q=x from eq.symm,hx']
  have e2 : (b:ℝ)*z+b*r = (b:ℝ)-k := by
    rw [←mul_add,show z+r=1-x by rw [eq];unfold z r;ring,mul_sub,mul_one,hx']
  let s := ⌊(b:ℝ)*y⌋₊
  let t := ⌊(b:ℝ)*z⌋₊
  have es : (s:ℝ) ≤ b*y := Nat.floor_le (by positivity)
  have et : (t:ℝ) ≤ b*z := Nat.floor_le (by positivity)
  have hs : (s:ℝ) ≤ k := by linarith [mul_nonneg hb'.le hq]
  have ht' : (t:ℝ) ≤ (b:ℝ)-k := by linarith [mul_nonneg hb'.le hr]
  have hsk : s ≤ k := by exact_mod_cast hs
  have htk : t ≤ b-k := by exact_mod_cast (show (t:ℝ) ≤ (↑(b-k:ℕ):ℝ) by rwa [Nat.cast_sub hk])
  let d := k-s
  let e := b-k-t
  let l := s+t
  let u := d+e
  have hd : (d:ℝ) = (k:ℝ)-s := Nat.cast_sub hsk
  have he : (e:ℝ) = (b:ℝ)-k-t := by unfold e;rw [Nat.cast_sub htk,Nat.cast_sub hk]
  have hl : (l:ℝ) = (s:ℝ)+t := by simp [l]
  have hu : (u:ℝ) = (d:ℝ)+e := by simp [u]
  have hst : y+z ≤ 1 := by unfold y z;linarith [hp.2]
  have hqr : q+r ≤ 1 := by unfold q r;linarith [hp.1]
  have rs : (b:ℝ)*y < s+1 := Nat.lt_floor_add_one _
  have rt : (b:ℝ)*z < t+1 := Nat.lt_floor_add_one _
  have L := hc y z s t hy hz hst (by positivity) (by positivity)
    (by linarith) (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  have R := hc q r d e hq hr hqr (by positivity) (by positivity)
    (by linarith) (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  have K := (sandwich hk).1
  rw [show (b:ℝ)-k=b*(1-x) by rw [mul_sub,mul_one,hx'],←hx',bin] at K
  rw [show W y z = _ from bin p v] at L
  rw [show W q r = _ from bin (1-p) w] at R
  have L' := (sandwich (show s ≤ l by omega)).2
  have R' := (sandwich (show d ≤ u by omega)).2
  rw [show (l:ℝ)-s=t by linarith] at L'
  rw [show (u:ℝ)-d=e by linarith] at R'
  have err (a : ℕ) (ha : a ≤ b) : log ((a:ℝ)+1) ≤ η*b :=
    (Real.log_le_log (by positivity) (by linarith [show (a:ℝ) ≤ b by exact_mod_cast ha])).trans ht
  refine ⟨l,s,u,d,by omega,by omega,by omega,by omega,?_,?_⟩
  · change (b:ℝ) * z ≥ t at et
    have hh : (l:ℝ)-s ≤ b*(p*(1-v)) := by change _ ≤ b*z;linarith
    linarith only [mul_le_mul_of_nonneg_left h1 hb'.le,K,L,R,L',R',err l (by omega),err u (by omega),
      mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · linarith only [mul_le_mul_of_nonneg_left h2 hb'.le,K,L,L',err l (by omega),mul_nonneg hη.le hb'.le]
end Syndrome.Cost
end

noncomputable section
open Real Finset BitShare.Rate Filter
namespace Syndrome.Cost
theorem charge {V a c L N e : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (h2 : log 2 ≤ e)
    (h1 : log V-log a-log c+L*log 2 ≤ N) (h : log V-log a ≤ N) :
    V*(2*exp (L*log 2)+c) ≤ exp (N+2*e)*(a*c) := by
  have h3 := Real.exp_le_exp.mpr (show log V+L*log 2 ≤ N+(log a+log c) by linarith)
  rw [exp_add,exp_add N,exp_add,exp_log ha,exp_log hc,exp_log hV] at h3
  have h4 := Real.exp_le_exp.mpr (show log V ≤ N+log a by linarith)
  rw [exp_add,exp_log ha,exp_log hV] at h4
  have h5 : (3:ℝ) ≤ exp (2*e) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show log 2+log 2 ≤ 2*e by linarith))
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [exp_add]
  nlinarith only [h3, mul_le_mul_of_nonneg_right h4 hc.le,
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ exp N*(a*c) by positivity)]

theorem packs {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∃ N, Pack b N ∧ (N:ℝ) ≤ exp ((log (9/7)+9*η)*b) := by
  filter_upwards [prices hη,tiny hη] with b hp ht
  let z := η*b
  have he : (b:ℝ)+2 ≤ exp z := (log_le_iff_le_exp (by positivity)).mp ht
  have h (k : Fin (b+1)) : ∃ r : ℕ, ∃ t : Fin r → Tile b,
      (∀ F : Cube b, F.card = k.val → ∃ i, (t i).hits F) ∧
        (↑(∑ i, (t i).size):ℝ) ≤ exp ((log (9/7)+8*η)*b) := by
    have hk := Nat.le_of_lt_succ k.isLt
    obtain ⟨l,s,u,d,hl,hs,hsl,hdu,h₁,h₂⟩ := hp _ hk
    obtain ⟨r,t,hc,ht'⟩ := MatrixCover.layer hl hsl hdu
    rw [←hs] at hc ht'
    refine ⟨r,t,hc,?_⟩
    have ha : 0 < (l.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hsl
    have hv : 0 < (b.choose k.val:ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hd : 0 < (u.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hdu
    have hw := charge ha hd hv
      ((Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ b+2 by simp)).trans ht) h₁ h₂
    rw [←Nat.cast_sub hsl, exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),←pow_succ'] at hw
    rw [←sum_mul] at ht'
    have ht'' := (Nat.cast_le (α:=ℝ)).mpr ht'
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow] at ht''
    apply le_of_mul_le_mul_right _ (mul_pos ha hd)
    refine ht''.trans ?_
    have hl' : (l:ℝ)+1 ≤ exp z := by linarith [show (l:ℝ) ≤ b by exact_mod_cast (show l ≤ b by omega)]
    have hh := mul_le_mul (mul_le_mul he hl' (by positivity) (by positivity)) hw (by positivity) (by positivity)
    rw [←exp_add,←mul_assoc (exp _),←exp_add,show z+z+((log (9/7)+4*η)*b+2*z) =
      (log (9/7)+8*η)*b by unfold z; ring] at hh
    exact le_trans (le_of_eq (by ring)) hh
  choose r t hc ht' using h
  let A := Σ k, Fin (r k)
  let f (p : A) := t p.1 p.2
  let E := Fintype.equivFin A
  refine ⟨∑ p, (f p).size,⟨Fintype.card A,fun i => f (E.symm i),?_,(Equiv.sum_comp E.symm
    (fun i => (f i).size)).le⟩,?_⟩
  · intro F
    let k : Fin (b+1) := ⟨F.card,Nat.lt_succ_of_le (by simpa using card_le_univ F)⟩
    obtain ⟨i,hi⟩ := hc k F rfl
    exact ⟨E ⟨k,i⟩,by simpa only [Equiv.symm_apply_apply] using hi⟩
  · rw [Fintype.sum_sigma,Nat.cast_sum]
    apply le_trans (sum_le_sum (fun i _ => ht' i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (show (b:ℝ)+1 ≤ exp z by linarith) (exp_pos _).le).trans ?_
    rw [←exp_add]
    exact le_of_eq (by unfold z; ring_nf)
end Syndrome.Cost
end

noncomputable section
open scoped Classical
open BitShare BitShare.Rate BitShare.Scheme Finset
namespace Syndrome
variable {I : Type} [Fintype I] {a b v N : ℕ}
def extra (n a b v : ℕ) : ℝ :=
  let d := 3*(v+1)
  (a:ℝ)^d * ((↑(2^b:ℕ):ℝ)^d * width (2*(a*b)) d) * Grid.budget n a (2^b)

theorem row_cost (e : I ↪ (Fin a × Fin b)) (t : Fin a → Tile b) (T : Scheme.Task I)
    (ha : 0 < a) (hv : 2*(a*b) ≤ v^2) :
    ∃ S : Scheme I, (∀ F ∈ T.P, Tile.covers e t F → S.Reads F) ∧
      (∀ F ∈ T.F, S.Hides F) ∧
      volume S ≤ ((∏ i, ((t i).j:ℝ)) + ∏ i, ((t i).c:ℝ)) * extra (Fintype.card I) a b v := by
  let F := GaloisField 3 (5+2*(a*b)+0)
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = 3^(5+2*(a*b)+0) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (by omega)
  have ht : Local (Tile.label t) := by
    intro i
    obtain ⟨⟨p,d⟩,rfl⟩ := (Tile.wordIndex a b).surjective i
    exact ⟨p.1,fun _ _ _ h => by simp only [Tile.label,Tile.in_code,h]⟩
  let : NeZero a := ⟨ha.ne'⟩
  obtain ⟨S,hr,hs,hc⟩ := field_data hf (Tile.grid e t) (fun _ => rfl) (Tile.label t) ht
    (by omega) (Tile.on e t T) v hv
  refine ⟨S,?_,fun F hF => hs F (Tile.secure e t T F hF),?_⟩
  · intro A hA he
    obtain ⟨r,h,c,hc,hd⟩ := Tile.open_row e t T A hA he
    exact hr A (T.nonempty _ hA) r h c hc hd
  · simpa [Tile.B,Tile.J,Source.price,extra,Fintype.card_pi,Cube,mul_assoc] using hc

theorem finite_scheme (T : Scheme.Task I) (h : Pack b N) (ha : 0 < a)
    (hn : Fintype.card I ≤ a*b) (hv : 2*(a*b) ≤ v^2) :
    ∃ M, Binary T M ∧ (M:ℝ) ≤ 2*N^a*extra (Fintype.card I) a b v + Fintype.card I := by
  obtain ⟨r,t,ht,hm⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin a × Fin b) by simpa using hn)
  choose S h1 h2 h3 using fun f : Fin a → Fin r => row_cost e (t ∘ f) T ha hv
  have hs : (anyOf S).Solves T := by
    refine ⟨?_,fun A hA => any_hides _ fun i => h2 i _ hA⟩
    intro A hA
    choose f hf using fun i => ht (Tile.cut e A i)
    exact any_reads _ ⟨f,h1 f A hA hf⟩
  refine ⟨_,hs.binary,(padded_vol _).trans (add_le_add_left ?_ _)⟩
  have hv' : volume (anyOf S) = ∑ i, volume (S i) := volume_deliver _ _ _
  rw [hv']
  refine (sum_le_sum (fun i _ => h3 i)).trans ?_
  rw [←sum_mul,sum_add_distrib, two_mul]
  have hx : 0 ≤ extra (Fintype.card I) a b v := by unfold extra Grid.budget;dsimp; positivity
  apply mul_le_mul_of_nonneg_right _ hx
  have bound (g : Fin r → ℕ) (hg : ∀ i, g i ≤ (t i).size) :
      (∑ f : Fin a → Fin r, ∏ i, (g (f i):ℝ)) ≤ (N:ℝ)^a := by
    rw [←Fintype.prod_sum (fun _ : Fin a => fun j => (g j:ℝ)),prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sum_le_sum (fun i _ => hg i)).trans hm) _
  exact add_le_add (bound (fun i => (t i).j) (fun _ => Nat.le_add_right _ _))
    (bound (fun i => (t i).c) (fun _ => Nat.le_add_left _ _))
end Syndrome
end

noncomputable section
open Real
namespace Syndrome.Cost

def Slim (p : ℕ) (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → 0 ≤ f k ∧ f k ≤ exp (C*k^p)
namespace Slim
variable {p : ℕ} {f g : ℕ → ℝ}
theorem const {x : ℝ} (h : 0 ≤ x) : Slim p (fun _ => x) := by
  refine ⟨x,h,fun k hk => ⟨h,?_⟩⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact (le_mul_of_one_le_right h (one_le_pow₀ h1)).trans
    (by linarith [add_one_le_exp (x*k^p)])
theorem id : Slim 1 (fun k => k) :=
  ⟨1,le_rfl.trans zero_le_one,fun k _ => ⟨by positivity,by simpa using
    (le_trans (show (k:ℝ) ≤ k+1 by linarith) (add_one_le_exp (k:ℝ)))⟩⟩
theorem mul (a : Slim p f) (b : Slim p g) : Slim p (fun k => f k * g k) := by
  obtain ⟨C,hc,h⟩ := a
  obtain ⟨D,hd,j⟩ := b
  refine ⟨C+D,by positivity,fun k hk => ⟨mul_nonneg (h k hk).1 (j k hk).1,?_⟩⟩
  rw [add_mul,exp_add]
  exact mul_le_mul (h k hk).2 (j k hk).2 (j k hk).1 (exp_pos _).le
theorem add (a : Slim p f) (b : Slim p g) : Slim p (fun k => f k + g k) := by
  obtain ⟨C,hc,h⟩ := a
  obtain ⟨D,hd,j⟩ := b
  refine ⟨C+D+1,by positivity,fun k hk => ⟨add_nonneg (h k hk).1 (j k hk).1,?_⟩⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (2:ℝ) ≤ exp ((k:ℝ)^p) := by
    linarith [one_le_pow₀ (n:=p) h1,add_one_le_exp ((k:ℝ)^p)]
  rw [add_mul,one_mul,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [mul_two]
  apply add_le_add
  · exact (h k hk).2.trans (exp_le_exp.mpr (by gcongr;linarith))
  · exact (j k hk).2.trans (exp_le_exp.mpr (by gcongr;linarith))
theorem pow (a : Slim p f) (t : ℕ) : Slim p (fun k => f k ^ t) := by
  obtain ⟨C,hc,h⟩ := a
  exact ⟨t*C,by positivity,fun k hk => ⟨pow_nonneg (h k hk).1 _,by
    rw [mul_assoc,exp_nat_mul];exact pow_le_pow_left₀ (h k hk).1 (h k hk).2 _⟩⟩
theorem lift (a : Slim 1 f) : Slim 3 f := by
  obtain ⟨C,hc,h⟩ := a
  exact ⟨C,hc,fun k hk => ⟨(h k hk).1,(h k hk).2.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)) hc))⟩⟩

def v (b k : ℕ) := (2*b+1)*k^2
def d (b k : ℕ) := 3*(v b k+1)
theorem raise (a : Slim 1 f) (b : ℕ) : Slim 3 (fun k => f k ^ d b k) := by
  obtain ⟨C,hc,h⟩ := a
  refine ⟨(3*(2*(b:ℝ)+2))*C,by positivity,fun k hk => ⟨pow_nonneg (h k hk).1 _,?_⟩⟩
  apply (pow_le_pow_left₀ (h k hk).1 (h k hk).2 _).trans
  rw [←exp_nat_mul,exp_le_exp]
  have he : (d b k:ℝ) ≤ 3*(2*b+2)*(k:ℝ)^2 := by
    simp only [d,v,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (le_of_eq (by ring))

theorem budget (b : ℕ) : Slim 3 (fun k => 2*extra (k^4*b) (k^4) b (v b k) + ↑(k^4*b:ℕ)) := by
  have K := id.pow 4
  have n := K.mul (const (x:=b) (by positivity))
  have t := const (p:=1) (x:=2) (by norm_num)
  have u := const (p:=1) (x:=1) (by norm_num)
  have a := t.mul n
  have D := (a.add t).raise b
  have w := (((t.mul ((const (x:=5) (by norm_num)).add a)).lift.mul
    (D.add u.lift)).mul D).add u.lift
  have x := const (p:=1) (x:=(2:ℝ)^b) (by positivity)
  have z := (n.add t).pow 2
  have G := (((u.add n).add t).add
    (z.add (((u.add n).add K).add (K.mul (u.add (x.mul z)))))).lift
  have H := (t.lift.mul (((K.raise b).mul ((x.raise b).mul w)).mul G)).add n.lift
  simpa only [extra,Grid.budget,width,d,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using H
end Slim
end Syndrome.Cost
end

noncomputable section
open scoped Classical
open BitShare BitShare.Rate Filter Real
namespace Syndrome.Cost
open Slim

theorem pad {b : ℕ} (hb : 0 < b) {r η C : ℝ} (hr : 0 ≤ r) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ n ≤ k^4*b ∧
      r*b*k^4+C*k^3 ≤ (r+η)*n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (16*(4*r*b+C)/η)
  filter_upwards [eventually_gt_atTop ((m+1)^4*b)] with n hn
  have hex : ∃ k : ℕ, n ≤ k^4*b :=
    ⟨n,(Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ hb)⟩
  let k := Nat.find hex
  have hk : m+1 < k := by
    by_contra! h
    exact hn.not_ge ((Nat.find_spec hex).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)))
  refine ⟨k,by omega,Nat.find_spec hex,?_⟩
  let j := k-1
  have hl : (j:ℝ)^4*b ≤ n := by
    exact_mod_cast (lt_of_not_ge (Nat.find_min hex (show j < k by unfold j;omega))).le
  have ha : (k:ℝ) = j+1 := by exact_mod_cast (show k=j+1 by unfold j;omega)
  have hx : (k:ℝ)^4 ≤ (j:ℝ)^4 + 4*(k:ℝ)^3 := by
    rw [ha,←sub_nonneg]
    ring_nf
    positivity
  have hy : (k:ℝ)^4 ≤ 16*n := by
    have hu := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k)
      (show (k:ℝ) ≤ 2*j by exact_mod_cast (show k ≤ 2*j by unfold j;omega)) 4
    linarith [le_mul_of_one_le_right (show (0:ℝ) ≤ (j:ℝ)^4 by positivity)
      (show (1:ℝ) ≤ b by exact_mod_cast hb)]
  have he : 16*(4*r*b+C) ≤ η*k := by
    linarith [(div_lt_iff₀ hη).mp hm,mul_le_mul_of_nonneg_left
      (show (m:ℝ) ≤ k by exact_mod_cast (show m ≤ k by omega)) hη.le]
  linarith only [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (k:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ r*b by positivity),
    mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_left hy hη.le]

theorem end_to_end {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ T : Scheme.Task I, ∃ M, Binary T M ∧ (M:ℝ) ≤ exp ((log (9/7) + 10*η)*n) := by
  obtain ⟨b,⟨N,hN,hc⟩,hb⟩ := ((packs hη).and (eventually_gt_atTop 0)).exists
  let r := log (9/7)+9*η
  have hr : 0 ≤ r := add_nonneg (log_nonneg (by norm_num)) (by positivity)
  obtain ⟨C,_,hC⟩ := Slim.budget b
  filter_upwards [pad (C:=C) hb hr hη] with n hn
  obtain ⟨k,hk,hs,he⟩ := hn
  intro I _ hI T
  have hv : 2*(k^4*b) ≤ (v b k)^2 := by
    have hw : 2*b ≤ (2*b+1)^2 := by nlinarith
    unfold v
    rw [mul_pow,←pow_mul,←mul_assoc, mul_comm 2 (k^4),mul_assoc,mul_comm (k^4)]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨M,hM,hl⟩ := finite_scheme T hN (by positivity) (hI.le.trans hs) hv
  rw [hI] at hl
  refine ⟨M,hM,hl.trans ?_⟩
  have hm : extra n (k^4) b (v b k) ≤ extra (k^4*b) (k^4) b (v b k) := by
    unfold extra Grid.budget
    dsimp
    gcongr
  have ht : (N:ℝ)^(k^4) ≤ exp (r*b*k^4) := by
    rw [mul_comm _ ((k:ℝ)^4),←Nat.cast_pow (α:=ℝ) k 4,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hc _
  have hz : 1 ≤ exp (r*b*k^4) := one_le_exp (by positivity)
  have hn : (n:ℝ) ≤ exp (r*b*k^4) * ↑(k^4*b:ℕ) :=
    (Nat.cast_le.mpr hs).trans (le_mul_of_one_le_left (by positivity) hz)
  have hp : 0 ≤ extra n (k^4) b (v b k) := by unfold extra Grid.budget;dsimp;positivity
  calc
    _ ≤ 2 * exp (r*b*k^4)*extra (k^4*b) (k^4) b (v b k) +
          exp (r*b*k^4) * ↑(k^4*b:ℕ) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hm hp (by positivity)) hn
    _ = exp (r*b*k^4)*(2*extra (k^4*b) (k^4) b (v b k) + ↑(k^4*b:ℕ)) := by ring
    _ ≤ exp (r*b*k^4)*exp (C*k^3) := mul_le_mul_of_nonneg_left (hC k hk).2 (exp_pos _).le
    _ ≤ _ := by rw [←exp_add,exp_le_exp];unfold r at *;linarith

end Syndrome.Cost

namespace Syndrome
theorem binary_policy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ (P : Set I → Prop) (hm : Monotone P) (h₀ : ¬ P ∅),
        ∃ M, Binary (taskOf P hm h₀) M ∧ (M:ℝ) ≤ (2:ℝ)^((logb 2 (9/7)+ε)*n) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [Cost.end_to_end (η:=ε*log 2/10) (by positivity)] with n hn
  intro I _ hI P hm h₀
  obtain ⟨M,hM,h⟩ := hn I hI (taskOf P hm h₀)
  refine ⟨M,hM,h.trans_eq ?_⟩
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),logb]
  congr 1
  field_simp
end Syndrome
end
#print axioms Syndrome.Layout.hide
#print axioms Syndrome.Source.realize
#print axioms Syndrome.field_data
#print axioms Syndrome.MatrixCover.layer
#print axioms Syndrome.Cost.prices
#print axioms Syndrome.Cost.packs
#print axioms Syndrome.finite_scheme
#print axioms Syndrome.Cost.end_to_end
#print axioms Syndrome.binary_policy
