module
public import Strong23.Model
public import Strong23.Policy

/-! Equal laws imply the matching of support points needed in the rank argument.
The reduction from local trilinear forms uses the same support matching. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {P S F : Type} {I : P → Type} {A : Set P → Prop} {d : Distribution S F I}

theorem Private.agree (h : Private A d) (E : Set P) (hE : A E) (a b : S → F)
    (u : Vector F I) (hu : u ∈ (d a).support) :
    ∃ v ∈ (d b).support, ∀ p ∈ E, u p = v p := by
  have hu' : observe E u ∈ ((d a).map (observe E)).support := by
    rw [PMF.support_map]
    exact ⟨u,hu,rfl⟩
  rw [h E hE a b, PMF.support_map] at hu'
  obtain ⟨v,hv,e⟩ := hu'
  exact ⟨v,hv,fun p hp => congrFun e.symm ⟨p,hp⟩⟩

variable [Field F] [Fintype P] [Fintype S] [∀ p, Fintype (I p)]

/-- The lower bound needs only one fixed sample per secret, and the ability
to realize any other sample from its support by changing the random input. -/
def restrictDealer {X Y Z : Type} (priv : Private A d) (mul : Products A d)
    (U : P → X → Prop) (V : P → Y → Prop) (W : P → Z → Prop)
    (hU : ∀ x, A {p | ¬ U p x}) (hV : ∀ y, A {p | ¬ V p y}) (hW : ∀ z, A {p | ¬ W p z}) :
    Dealer P S X Y Z F (Vector F I) I U V W := by
  classical
  let sample (a : S → F) (r : Vector F I) :=
    if r ∈ (d a).support then r else (d a).support_nonempty.choose
  have hs (a r) : sample a r ∈ (d a).support := by
    unfold sample
    split
    · assumption
    · exact (d a).support_nonempty.choose_spec
  have hm (E : Set P) (hE : A E) (a r) : ∃ v, ∀ p ∈ E, sample a r p = sample 0 v p := by
    obtain ⟨v,hv,e⟩ := priv.agree E hE a 0 _ (hs a r)
    exact ⟨v,by simpa only [sample, hv, ite_true] using e⟩
  choose c hc using fun z => mul _ (hW z)
  exact {
    give := sample
    matchX x := hm _ (hU x)
    matchY y := hm _ (hV y)
    coeff p z := c z p
    erased p z := (hc z).1 p
    correct z a b r r' := (hc z).2 a b _ (hs a r) _ (hs b r') }

variable {H V Q J : Type} [Fintype H] [Fintype V] [DecidableEq V] [DecidableEq Q]
    [Field J] {g : Graph H V} {root : V}

def protocol (priv : Private A d) (mul : Products A d) (roles : P → Role g root J Q)
    (hX : ∀ x, A {p | ¬ (roles p).X x}) (hY : ∀ y, A {p | ¬ (roles p).Y y})
    (hZ : ∀ z, A {p | ¬ (roles p).Z z}) :
    Role.Protocol roles S F (Vector F I) I :=
  restrictDealer priv mul _ _ _ hX hY (fun z => hZ (repeatZ z))

/-- Arbitrary trilinear forms on a player's own share coordinates. -/
def Triples (A₀ : Distribution S F I) : Prop :=
  ∃ T : ∀ p, (I p → F) →ₗ[F] (I p → F) →ₗ[F] (I p → F) →ₗ[F] F,
    ∀ a b c, ∀ u ∈ (A₀ a).support, ∀ v ∈ (A₀ b).support, ∀ w ∈ (A₀ c).support,
      (∑ p, T p (u p) (v p) (w p)) = ∑ i, a i * b i * c i

omit [Fintype P] [Fintype S] in
theorem thirdSlot {D : Type} [Fintype D] [DecidableEq D]
    (T : (D → F) →ₗ[F] (D → F) →ₗ[F] (D → F) →ₗ[F] F)
    (u v w : D → F) :
    bil u v (fun i j => T (Pi.single i 1) (Pi.single j 1) w) = T u v w := by
  have e (f : D → F) : (∑ i, f i • (Pi.single i 1 : D → F)) = f := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs =>
    rw [← e u, ← e v]
  simp only [bil, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => mul_left_comm _ _ _

theorem Triples.products (ht : Triples d) (hp : Private A d) : Products A d := by
  classical
  obtain ⟨T, hT⟩ := ht
  intro E hE
  obtain ⟨w,hw⟩ := (d 1).support_nonempty
  obtain ⟨w',hw',e⟩ := hp.agree E hE 1 0 _ hw
  refine ⟨fun p i j => T p (Pi.single i 1) (Pi.single j 1) (w p - w' p), ?_, ?_⟩
  · intro p h
    ext
    simp [e p h]
  · intro a b u hu v hv
    simp only [thirdSlot]
    simp only [map_sub, Finset.sum_sub_distrib, hT a b 1 u hu v hv w hw,
      hT a b 0 u hu v hv w' hw']
    simp

/-- Coordinatewise multiplication with a separate matrix for each output. -/
def Coordinatewise (A : Set P → Prop) (d : Distribution S F I) : Prop :=
  ∀ E, A E → ∀ i : S, ∃ c : ∀ p, I p → I p → F, (∀ p ∈ E, c p = 0) ∧
    ∀ a b, ∀ u ∈ (d a).support, ∀ v ∈ (d b).support,
      (∑ p, bil (u p) (v p) (c p)) = a i * b i

theorem Coordinatewise.products (hc : Coordinatewise A d) : Products A d := by
  intro E hE
  choose c h using hc E hE
  refine ⟨fun p => ∑ i, c i p, fun p hp => ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ => (h i).1 p hp
  intro a b u hu v hv
  have e (p : P) : bil (u p) (v p) (∑ i, c i p) = ∑ i, bil (u p) (v p) (c i p) := by
    simp only [bil, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm (γ := S)]
    exact Fintype.sum_congr _ _ fun i => Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun i => (h i).2 a b _ hu _ hv

end Strong23
