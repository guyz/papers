module

public import Coded
public import Matching

@[expose] public section

/-! A translated slot assignment yields one linear sum per translation and copy.
The decoder receives only the specified observations and the broadcast. -/
noncomputable section
namespace Schedule
open Finset Coded
variable {Y J P T S F : Type*} [Field F] [Fintype Y] [DecidableEq T] [DecidableEq P]
variable {b : ℕ}

def send (group : Y → T) (pick : Y → J) : Data Y J b F →ₗ[F] (T → Fin b → F) :=
  { toFun := fun z t i => ∑ x ∈ univ.filter (fun x => group x = t), z (x,pick x,i)
    map_add' := by
      intro u v
      funext t i
      simp [sum_add_distrib]
    map_smul' := by
      intro r u
      funext t i
      simp [mul_sum] }

def decode (group : Y → T) (pick own : Y → J) (y : Y)
    (message : T → Fin b → F) (info : Info Y J b F) (i : Fin b) :=
  message (group y) i - send group pick info.1 (group y) i + info.2 (y,own y,pick y,i)

theorem recover (w : J → Y → P) (group : Y → T) (pick own : Y → J)
    (unique : ∀ x y, x ≠ y → group x = group y → w (pick x) x ≠ w (pick x) y)
    (z : Data Y J b F) (y : Y) :
    decode group pick own y (send group pick z) (observe w y z) =
      fun i => z (y,own y,i) := by
  classical
  funext i
  let G := univ.filter (fun x => group x = group y)
  have diff : send group pick z (group y) i -
      send group pick (observe w y z).1 (group y) i = z (y,pick y,i) := by
    change (∑ x ∈ G, z (x,pick x,i)) - (∑ x ∈ G, (observe w y z).1 (x,pick x,i)) = _
    rw [← sum_sub_distrib, sum_eq_single_of_mem y (show y ∈ G by simp [G])]
    · simp [observe]
    · intro x hx ne
      have hw := unique x y ne (mem_filter.mp hx).2
      simp [observe,hw]
  unfold decode
  rw [diff]
  simp [observe]

/-- A slot has an assigned coordinate. Within each translation, agreement
there implies equality of the two slots. The element of a slot need not be unique. -/
theorem from_slots [DecidableEq S] (w : J → Y → P) (own : Y → J)
    (slots : Y → Finset (T × S)) (coordinate : T × S → J)
    (M : ℕ) (pos : 0 < M) (left : ∀ y, M ≤ (slots y).card)
    (right : ∀ p, (univ.filter (fun y => p ∈ slots y)).card ≤ M)
    (separate : ∀ x y a b, a ∈ slots x → b ∈ slots y → a.1 = b.1 →
      w (coordinate a) x = w (coordinate a) y → a.2 = b.2) :
    ∃ E : Data Y J b F →ₗ[F] (T → Fin b → F),
      ∃ D : Y → (T → Fin b → F) → Info Y J b F → Fin b → F,
      ∀ y z, D y (E z) (observe w y z) = fun i => z (y,own y,i) := by
  obtain ⟨f,inj,mem⟩ := Broadcast.assign slots M pos left right
  let group := fun y => (f y).1
  let pick := fun y => coordinate (f y)
  refine ⟨send group pick,decode group pick own,?_⟩
  intro y z
  apply recover
  exact Broadcast.private_window f inj (fun x j => w j x) pick
    (fun x v => separate x v _ _ (mem x) (mem v))

end Schedule
#print axioms Schedule.from_slots
