module
public import Strong23.Rank

/-! Rectangles, the alternating sum, and the two orientations of a local term. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {K A X Y Z T P S : Type} [Field K]

theorem subtractShares {I : Type} [Fintype I] (f f₀ g g₀ : I → K) (c : I → I → K) :
    bil (f - f₀) (g - g₀) c =
      bil f g c - bil f g₀ c - bil f₀ g c + bil f₀ g₀ c := by
  simp only [bil, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => by ring

structure Shares (P S X Y Z K : Type) (I : P → Type)
    [Field K] [Fintype P] [DecidableEq S] [∀ p, Fintype (I p)]
    (R : P → X → Y → Z → Prop) where
  f : ∀ p, X × S → I p → K
  f₀ : ∀ p, X × S → I p → K
  g : ∀ p, Y × S → I p → K
  g₀ : ∀ p, Y × S → I p → K
  c : ∀ p, Z → I p → I p → K
  off : ∀ p x y z, ¬R p x.1 y.1 z → f p x = f₀ p x ∨ g p y = g₀ p y ∨ c p z = 0
  both : ∀ x y z, (∑ p, bil (f p x) (g p y) (c p z)) = if x.2 = y.2 then 1 else 0
  fst : ∀ x y z, (∑ p, bil (f p x) (g₀ p y) (c p z)) = 0
  snd : ∀ x y z, (∑ p, bil (f₀ p x) (g p y) (c p z)) = 0
  neither : ∀ x y z, (∑ p, bil (f₀ p x) (g₀ p y) (c p z)) = 0

section
variable [Fintype P] [DecidableEq S] {I : P → Type} [∀ p, Fintype (I p)]
    {R : P → X → Y → Z → Prop} (s : Shares P S X Y Z K I R)
theorem Shares.identity (x : X × S) (y : Y × S) (z : Z) :
    (∑ p, bil (s.f p x - s.f₀ p x) (s.g p y - s.g₀ p y) (s.c p z)) =
        if x.2 = y.2 then 1 else 0 := by
  simp only [subtractShares, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    s.both, s.fst, s.snd, s.neither, sub_zero, add_zero]

theorem Shares.support (p : P) (x : X × S) (y : Y × S) (z : Z)
    (h : bil (s.f p x - s.f₀ p x) (s.g p y - s.g₀ p y) (s.c p z) ≠ 0) :
    R p x.1 y.1 z := by
  by_contra hn
  apply h
  rcases s.off p x y z hn with e | e | e <;> simp [bil, e]
end

/-- A term sees the first or the second input only through a finite profile. -/
def Reads (T : Type) (W : X → Y → Z → K) : Prop :=
  (∃ a : X → T, ∃ b : T → Y → Z → K, ∀ x y z, W x y z = b (a x) y z) ∨
  (∃ a : Y → T, ∃ b : T → X → Z → K, ∀ x y z, W x y z = b (a y) x z)

theorem expand [Fintype T] (W : X → Y → Z → K) (c : K) (h : c ≠ 0 → Reads T W) :
    ∃ V : T → X → Y → Z → K, (∀ t, Slice (V t)) ∧
      (∀ x y z, c * W x y z = ∑ t, V t x y z) := by
  classical
  by_cases hc : c = 0
  · exact ⟨fun _ _ _ _ => 0, fun _ => Or.inl ⟨0,0,by simp⟩, by simp [hc]⟩
  rcases h hc with ⟨a,b,e⟩ | ⟨a,b,e⟩
  · refine ⟨fun t x y z => (if a x = t then 1 else 0) * (c * b t y z),
      fun t => Or.inl ⟨fun x => if a x = t then 1 else 0, fun y z => c * b t y z,
        fun _ _ _ => rfl⟩, ?_⟩
    simp [e, ite_mul]
  · refine ⟨fun t x y z => (if a y = t then 1 else 0) * (c * b t x z),
      fun t => Or.inr ⟨fun y => if a y = t then 1 else 0, fun x z => c * b t x z,
        fun _ _ _ => rfl⟩, ?_⟩
    simp [e, ite_mul]

variable [Fintype A]
theorem cancel (f : A → K) (π : A ≃ A) (c : K) (hc : c ≠ 1)
    (h : ∀ a, f (π a) = c * f a) : ∑ a, f a = 0 := by
  have e : (c - 1) * (∑ a, f a) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp only [← h, Equiv.sum_comp, sub_self]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hc)

structure Shift (d : A → K) (B : A → X → Y → Z → K) (low : A → Prop)
    (R : X → Y → Z → Prop) where
  perm : A ≃ A
  closed : ∀ a, low (perm a) ↔ low a
  scale : K
  coeff : ∀ a, low a → d (perm a) = scale * d a
  phase : ∀ x y z, R x y z → ∃ u : K, scale * u ≠ 1 ∧
    ∀ a, low a → B (perm a) x y z = u * B a x y z

theorem Shift.remove {d : A → K} {B : A → X → Y → Z → K}
    {low : A → Prop} [DecidablePred low] {R : X → Y → Z → Prop}
    (s : Shift d B low R) (x y z) (h : R x y z) :
    (∑ a, d a * B a x y z) = ∑ a, (if low a then 0 else d a) * B a x y z := by
  obtain ⟨u, hu, e⟩ := s.phase _ _ _ h
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine cancel _ s.perm (s.scale * u) hu fun a => ?_
  by_cases ha : low a
  · simp only [s.closed, ha, ↓reduceIte, s.coeff a ha, e a ha]
    ring
  · simp [s.closed, ha]

end Strong23
