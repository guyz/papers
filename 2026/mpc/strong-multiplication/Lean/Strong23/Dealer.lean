module
public import Strong23.Local

/-! A dealer with shared support under erasures. The extension field is used only for the proof. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {P S X Y Z F K Ω : Type} [Field F] [Field K] [Fintype P] [Fintype S]
    [DecidableEq S] {I : P → Type} [∀ p, Fintype (I p)]

/-- Equal marginal distributions imply the matching condition. Only one inclusion
of supports, from a given secret to zero, is used. -/
structure Dealer (P S X Y Z F Ω : Type) (I : P → Type)
    [Field F] [Fintype P] [Fintype S] [∀ p, Fintype (I p)]
    (U : P → X → Prop) (V : P → Y → Prop) (W : P → Z → Prop) where
  give : (S → F) → Ω → ∀ p, I p → F
  matchX : ∀ x a r, ∃ r', ∀ p, ¬U p x → give a r p = give 0 r' p
  matchY : ∀ y a r, ∃ r', ∀ p, ¬V p y → give a r p = give 0 r' p
  coeff : ∀ p, Z → I p → I p → F
  erased : ∀ p z, ¬W p z → coeff p z = 0
  correct : ∀ z a b r r', (∑ p, bil (give a r p) (give b r' p) (coeff p z)) =
    ∑ i, a i * b i

variable {U : P → X → Prop} {V : P → Y → Prop} {W : P → Z → Prop}

omit [DecidableEq S] in
theorem transfer (d : Dealer P S X Y Z F Ω I U V W) (ι : F →+* K)
    (z : Z) (a b : S → F) (r r' : Ω) :
    (∑ p, bil (fun i => ι (d.give a r p i)) (fun i => ι (d.give b r' p i))
      (fun i j => ι (d.coeff p z i j))) = ι (∑ i, a i * b i) := by
  rw [← d.correct z a b r r']
  simp only [bil, map_sum, map_mul]

def Dealer.samples (d : Dealer P S X Y Z F Ω I U V W) (ι : F →+* K) (r : Ω) :
    Shares P S X Y Z K I (fun p x y z => U p x ∧ V p y ∧ W p z) := by
  classical
  let e (i j : S) : F := if i = j then 1 else 0
  choose rX hx using fun (x : X × S) => d.matchX x.1 (e x.2) r
  choose rY hy using fun (y : Y × S) => d.matchY y.1 (e y.2) r
  refine {
    f := fun p x i => ι (d.give (e x.2) r p i)
    f₀ := fun p x i => ι (d.give 0 (rX x) p i)
    g := fun p y i => ι (d.give (e y.2) r p i)
    g₀ := fun p y i => ι (d.give 0 (rY y) p i)
    c := fun p z i j => ι (d.coeff p z i j)
    off := ?_
    both := ?_
    fst := ?_
    snd := ?_
    neither := ?_ }
  · intro p x y z hn
    by_cases h : U p x.1
    · by_cases k : V p y.1
      · have he : ¬W p z := fun l => hn ⟨h,k,l⟩
        exact Or.inr (Or.inr (by simp [d.erased p z he]; rfl))
      · exact Or.inr (Or.inl (by rw [hy y p k]))
    · exact Or.inl (by rw [hx x p h])
  · intro x y z
    rw [transfer]
    simp [e, eq_comm]
  · intro x y z
    rw [transfer]
    simp
  · intro x y z
    rw [transfer]
    simp
  · intro x y z
    rw [transfer]
    simp

end Strong23
