module
public import Coin13.SamplePaths

@[expose] public section

/-! A polynomial index set for the two sampled blocks. -/
namespace Coin13.Sampling.Table
open Fallback

abbrev Slots (m r : ℕ) := Fin m × Bool × Option (Fin r)
abbrev Index (m₁ m₂ r : ℕ) := Fin 6 ⊕ Slots m₁ r ⊕ Slots m₂ r

theorem count (m r : ℕ) : Fintype.card (Index m m r) = 6 + 4*m*(r+1) := by
  simp [Index,Slots]
  ring

variable {ι : Type*}

def position (l : List ι) (i : Fin l.length) :=
  ((l.take i.val).reverse, l[i.val], l.drop (i.val+1))

theorem split (r : List ι) (x : ι) (a : List ι) (l : List ι)
    (h : r.reverse ++ x :: a = l) :
    ∃ j : Fin l.length, position l j = (r,x,a) := by
  subst l
  refine ⟨⟨r.reverse.length, by simp⟩,?_⟩
  simp only [position, List.take_left, List.reverse_reverse, List.getElem_append_right
    (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  rw [← List.drop_drop,List.drop_left]
  rfl

noncomputable section
variable [DecidableEq ι] [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (F : Fallback ι T) (p ρ θ H : ℝ) (N : ℕ) (x y z : ι) (BX BY : List ι)

def block (d : ℕ) (t : List ι × ι × List ι) (b : Bool) (s : Option (Fin F.r)) :
    Experiment ι T :=
  match s with
  | some k => F.incrExp p ρ θ N x k t.1 t.2.1 t.2.2 (if b then 1 else 0)
  | none => F.crossMomExp p ρ θ H N z y x BY d t.1 t.2.1 t.2.2
      (if b then insert z {x} else {x})

def entry : Index BX.length BY.length F.r → Experiment ι T
  | .inl ⟨0,_⟩ => zeroMeanExp ρ x BX
  | .inl ⟨1,_⟩ => zeroMeanExp ρ y BY
  | .inl ⟨2,_⟩ => F.zeroCorrExp ρ z x BX
  | .inl ⟨3,_⟩ => F.zeroCorrExp ρ z y BY
  | .inl ⟨4,_⟩ => F.crossExp ρ H N z x y BX BY 1
  | .inl _ => F.crossExp ρ H N z y x BY BX 0
  | .inr (.inl (j,b,s)) => block F p ρ θ H N x y z BY 0 (position BX j) b s
  | .inr (.inr (j,b,s)) => block F p ρ θ H N y x z BX 1 (position BY j) b s

theorem covers {X : Experiment ι T} (h : F.Family p ρ θ H N x y z BX BY X) :
    ∃ i, entry F p ρ θ H N x y z BX BY i = X := by
  cases h with
  | meanX => exact ⟨.inl 0,rfl⟩
  | meanY => exact ⟨.inl 1,rfl⟩
  | corrX => exact ⟨.inl 2,rfl⟩
  | corrY => exact ⟨.inl 3,rfl⟩
  | crossX => exact ⟨.inl 4,rfl⟩
  | crossY => exact ⟨.inl 5,rfl⟩
  | incrX s hs r i l hr d hd =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inl (j,decide (d=1),some ⟨s,hs⟩)),?_⟩
    rw [entry,hj]
    rcases show d=0 ∨ d=1 by omega with h|h <;> subst d <;> rfl
  | incrY s hs r i l hr d hd =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inr (j,decide (d=1),some ⟨s,hs⟩)),?_⟩
    rw [entry,hj]
    rcases show d=0 ∨ d=1 by omega with h|h <;> subst d <;> rfl
  | momXin r i l hr =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inl (j,true,none)),?_⟩
    rw [entry,hj]; rfl
  | momXout r i l hr =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inl (j,false,none)),?_⟩
    rw [entry,hj]; rfl
  | momYin r i l hr =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inr (j,true,none)),?_⟩
    rw [entry,hj]; rfl
  | momYout r i l hr =>
    obtain ⟨j,hj⟩ := split _ _ _ _ hr
    refine ⟨.inr (.inr (j,false,none)),?_⟩
    rw [entry,hj]; rfl

end
end Coin13.Sampling.Table
