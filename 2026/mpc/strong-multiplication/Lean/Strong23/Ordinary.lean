module
public import Strong23.Rank

/-! Linear sharing for the four levels of the policy formula. Every player
occurrence receives a single coordinate. A translation of dealer coins couples
any two secrets for an unauthorized coalition. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
open scoped Classical

structure Ordinary (P K : Type) [Field K] (qualified : Set P → Prop) where
  I : P → Type
  finI : ∀ p, Fintype (I p)
  Coins : Type
  finCoins : Fintype Coins
  give : (K × (Coins → K)) →ₗ[K] ((p : P) → I p → K)
  recon : ∀ S : Set P, qualified S →
    ∃ R : ((p : S) → I p.val → K) →ₗ[K] K, ∀ a r, R (fun p => give (a,r) p.val) = a
  privacy : ∀ S : Set P, ¬qualified S → ∀ a b : K, ∃ e : Equiv.Perm (Coins → K),
    ∀ r p, p ∈ S → give (a,r) p = give (b,e r) p

attribute [instance] Ordinary.finI Ordinary.finCoins
variable {P K : Type} [Field K]
def Ordinary.size [Fintype P] {q : Set P → Prop} (d : Ordinary P K q) :=
  ∑ p, card (d.I p)

theorem hideLinear {I : P → Type} {R : Type}
    (d : (K × (R → K)) →ₗ[K] ((p : P) → I p → K)) (S : Set P)
    (h : ∀ a : K, ∃ r, ∀ p ∈ S, d (a,r) p = 0) (a b : K) :
    ∃ e : Equiv.Perm (R → K), ∀ r p, p ∈ S → d (a,r) p = d (b,e r) p := by
  obtain ⟨w,hw⟩ := h (b-a)
  refine ⟨Equiv.addRight w, fun r p hp => ?_⟩
  have e : (b, Equiv.addRight w r) = (a,r) + (b-a,w) := by
    ext <;> simp [Equiv.addRight]
  rw [e, map_add, Pi.add_apply, hw _ hp, add_zero]

variable {D : Type} [Fintype D]
def splitAt (pivot : D) (a : K) (r : D → K) (i : D) : K :=
  r i + (if pivot = i then a - ∑ j, r j else 0)

theorem split_sum (pivot : D) (a : K) (r : D → K) :
    ∑ i, splitAt pivot a r i = a := by
  simp [splitAt,Finset.sum_add_distrib]

theorem split_exact (pivot : D) (a : K) (r : D → K) (h : ∑ i, r i = a) :
    splitAt pivot a r = r := by
  funext i
  simp [splitAt,h]

theorem split_add (pivot : D) (a b : K) (r s : D → K) (i : D) :
    splitAt pivot (a+b) (fun j => r j + s j) i =
    splitAt pivot a r i + splitAt pivot b s i := by
  simp only [splitAt, Finset.sum_add_distrib]
  split <;> ring

theorem split_scale (pivot : D) (a b : K) (r : D → K) (i : D) :
    splitAt pivot (a*b) (fun j => a * r j) i = a * splitAt pivot b r i := by
  simp only [splitAt, ← Finset.mul_sum]
  split <;> ring

structure Formula (P : Type) where
  L : Type
  C : L → Type
  A : ∀ l, C l → Type
  finL : Fintype L
  finC : ∀ l, Fintype (C l)
  finA : ∀ l c, Fintype (A l c)
  leaf : ∀ l c, A l c → P → Prop

attribute [instance] Formula.finL Formula.finC Formula.finA
namespace Formula
variable (f : Formula P)
def holds (S : Set P) : Prop := ∀ l, ∃ c, ∀ a, ∃ p ∈ S, f.leaf l c a p
def size [Fintype P] : ℕ := ∑ l, ∑ c, ∑ a, ∑ p, if f.leaf l c a p then 1 else 0
abbrev Node := Σ l, Σ c, f.A l c
abbrev Coins := f.L ⊕ f.Node
abbrev Part (p : P) := {t : f.Node // f.leaf t.1 t.2.1 t.2.2 p}
noncomputable instance partFin (p : P) : Fintype (f.Part p) := by
  unfold Part
  infer_instance

theorem parts [Fintype P] : (∑ p, card (f.Part p)) = f.size := by
  simp only [Part, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [Node, Fintype.sum_sigma, size]

variable (l₀ : f.L) (a₀ : ∀ l c, f.A l c)

def inner (a : K) (r : f.Coins → K) (l : f.L) : K :=
  splitAt l₀ a (fun i => r (.inl i)) l

def emit (a : K) (r : f.Coins → K) (l : f.L) (c : f.C l) : f.A l c → K :=
  splitAt (a₀ l c) (f.inner l₀ a r l) (fun j => r (.inr ⟨l,c,j⟩))

def encode (K : Type) [Field K] :
    (K × (f.Coins → K)) →ₗ[K] ((p : P) → f.Part p → K) where
  toFun s _ i := f.emit l₀ a₀ s.1 s.2 i.val.1 i.val.2.1 i.val.2.2
  map_add' x y := by
    funext p i
    simp only [emit, inner, Prod.fst_add, Prod.snd_add, Pi.add_apply, split_add]
  map_smul' a x := by
    funext p i
    simp only [emit, inner, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, split_scale]

theorem recovers (K : Type) [Field K] (S : Set P) (h : f.holds S) :
    ∃ R : ((p : S) → f.Part p.val → K) →ₗ[K] K,
      ∀ a r, R (fun p => f.encode l₀ a₀ K (a,r) p.val) = a := by
  choose c hc using h
  choose p hp leaf using hc
  let who (l : f.L) (a : f.A l (c l)) : S := ⟨p l a, hp l a⟩
  let whereAt (l : f.L) (a : f.A l (c l)) : f.Part (who l a).val :=
    ⟨⟨l,c l,a⟩, leaf l a⟩
  refine ⟨{ toFun := fun v => ∑ l, ∑ a, v (who l a) (whereAt l a)
            map_add' := by intros; simp [Finset.sum_add_distrib]
            map_smul' := by intros; simp [Finset.mul_sum] }, ?_⟩
  intro s r
  change (∑ l, ∑ a, f.emit l₀ a₀ s r l (c l) a) = s
  simp only [emit, split_sum, inner]

theorem hides (K : Type) [Field K] (S : Set P) (h : ¬f.holds S) :
    ∀ a b : K, ∃ e : Equiv.Perm (f.Coins → K), ∀ r p, p ∈ S →
       f.encode l₀ a₀ K (a,r) p = f.encode l₀ a₀ K (b,e r) p := by
  apply hideLinear
  unfold holds at h
  push Not at h
  obtain ⟨bad, hb⟩ := h
  have chooseA (l : f.L) (c : f.C l) :
      ∃ i, l = bad → ∀ p ∈ S, ¬f.leaf l c i p := by
    by_cases eq : l = bad
    · subst l
      obtain ⟨i,hi⟩ := hb c
      exact ⟨i,fun _ => hi⟩
    · exact ⟨a₀ l c,fun e => False.elim (eq e)⟩
  choose miss hm using chooseA
  intro a
  let u := fun l => if bad = l then a else 0
  let v := fun l c (j : f.A l c) => if miss l c = j then u l else 0
  let r : f.Coins → K := Sum.elim u (fun i => v i.1 i.2.1 i.2.2)
  have eu : f.inner l₀ a r = u := split_exact _ _ _ (by simp [r,u])
  have ev (l : f.L) (c : f.C l) : f.emit l₀ a₀ a r l c = v l c := by
    unfold emit
    rw [eu]
    apply split_exact
    simp [r,v]
  refine ⟨r, fun p hp => ?_⟩
  funext i
  obtain ⟨⟨l,c,j⟩,hj⟩ := i
  change f.emit l₀ a₀ a r l c j = 0
  rw [ev]
  by_cases bl : bad = l
  · have ne : miss l c ≠ j := fun e => hm l c bl.symm p hp (e.symm ▸ hj)
    simp [v,ne]
  · simp [v,u,bl]

theorem ordinary (K : Type) [Field K] [Fintype P] (hL : Nonempty f.L)
    (hA : ∀ l c, Nonempty (f.A l c)) : ∃ s : Ordinary P K f.holds, s.size = f.size := by
  let pivot := Classical.choice hL
  let endpt := fun l c => Classical.choice (hA l c)
  refine ⟨{ I := f.Part
            finI := f.partFin
            Coins := f.Coins
            finCoins := inferInstance
            give := f.encode pivot endpt K
            recon := f.recovers pivot endpt K
            privacy := f.hides pivot endpt K }, f.parts⟩

end Formula
end Strong23
