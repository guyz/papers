import Batch

/-! The union of disjointly tagged bundles shares a single adaptive query budget.
    Endpoints may be opened in any order. A physical corruption can open the
    endpoint roles it holds in succession. -/
noncomputable section
namespace VariablePacking.Adaptive
open Classical
namespace Game
variable {P E V T R J Ω X : Type}
variable (g : P → Game E V T R J Ω X)

def part (s : Set (P × E)) (i : P) : Set E := {e | (i,e) ∈ s}

def bundle : Game (P × E) V (P × T) R J (P → Ω) (P → X) where
  view x w a := (g a.1).view (x a.1) (w a.1) a.2
  cell x w a := (g a.1).cell (x a.1) (w a.1) a.2
  hidden x w s a := (g a.1).hidden (x a.1) (w a.1) (part s a.1) a.2
  back a := (g a.1).back a.2

theorem bundled_agree {x y : P → X} {w z : P → Ω} {s : Set (P × E)}
    (h : ∀ i, (g i).Agree (x i) (w i) (y i) (z i) (part s i)) :
    (bundle g).Agree x w y z s := by
  refine ⟨fun p hp => (h p.1).1 p.2 hp,?_⟩
  intro u hu p k
  have le : part u p.1 ⊆ part s p.1 := fun _ he => hu he
  exact (h p.1).2 _ le p.2 k

theorem bundled_private {allowed : Set E → X → X → Prop}
    (hp : ∀ i, (g i).Private allowed) :
    (bundle g).Private (fun s x y => ∀ i, allowed (part s i) (x i) (y i)) := by
  intro s x y h
  choose π hπ using fun i => hp i _ _ _ (h i)
  refine ⟨Equiv.piCongrRight π, fun w => bundled_agree g (fun i => ?_)⟩
  exact hπ i (w i)

def single (change : X → Set E → T → (J → B) → Ω → Ω)
    (x : P → X) (s : Set (P × E)) (t : P × T) (d : J → B) (w : P → Ω) :=
  fun i => if i = t.1 then change (x i) (part s i) t.2 d (w i) else w i

theorem bundled_edits {change : X → Set E → T → (J → B) → Ω → Ω}
    (he : ∀ i, (g i).Edits change) : (bundle g).Edits (single change) := by
  intro x s t d w h
  obtain ⟨i,t⟩ := t
  obtain ⟨ha,ht,hi⟩ := he i (x i) (part s i) t d (w i) h
  refine ⟨bundled_agree g ?_,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [single,ite_true] using ha
    simp only [single,hj,ite_false]
    exact ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  · simpa only [bundle,single,ite_true] using ht
  funext j
  by_cases hj : j = i
  · subst j
    simpa only [single,ite_true] using hi
  simp [single,hj]

end Game
end VariablePacking.Adaptive

namespace VariablePacking.Batch
open Classical Adaptive Adaptive.Game

variable {P I A J W N : Type} [Fintype P] [Fintype N] [Fintype I] [Fintype A]
  [Fintype J] [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq J]
  (D : Frame I A J W) (f : Forest D N) (bg : P → Tag N A → Key J → Answer I J W)

def trim (x : P → Input A) (u : Set (P × Bool)) : P → Input A := fun i =>
  ⟨if (i,false) ∈ u then (x i).u else 0, if (i,true) ∈ u then (x i).v else 0,
   if (i,false) ∈ u then (x i).received else 0⟩

def allBatches := bundle fun i => game D f (bg i)

local instance : Fintype (View I A J W N) := by
  letI : Fintype (A → B) := Fintype.ofFinite _
  letI : Fintype (N → Key J) := Fintype.ofFinite _
  letI : Fintype (Streams I W) := Fintype.ofFinite _
  letI : Fintype (A → B → B) := Fintype.ofFinite _
  unfold View
  infer_instance
local instance : Fintype (Answer I J W) := Fintype.ofFinite _

set_option maxHeartbeats 800000 in
/-- This simulator uses only the ideal data already available at each step.
    The displayed inequality is unnormalized by the number of tapes. -/
theorem bundled_security (valid : D.Valid) (x : P → Input A)
    (a : Test (P × Bool) (View I A J W N) (P × Tag N A) (Answer I J W) J)
    (q : ℕ) (b : Budget a q) :
    let g := allBatches D f bg
    let count := Fintype.card (P → Coins I A J W N)
    |mass x (fun y w => g.run true y w a ∅ = true) -
        count * g.simulate (trim x) a ∅ (fun _ _ => True)| * (2 : ℚ) ^ Fintype.card J ≤
      q * (count : ℚ) := by
  have h : ∀ s i, allowed (part s i) (x i) (trim x s i) := by
    intro s i
    constructor
    · intro he
      change (i,false) ∈ s at he
      simp [trim,he]
    · intro he
      change (i,true) ∈ s at he
      simp [trim,he]
  let gs (i : P) := game D f (bg i)
  exact (bundle gs).simulator_bound (bundled_edits gs fun i => edits D f (bg i) valid)
    (bundled_private gs fun i => private_batch D f (bg i) valid) x (trim x) h a q b

end VariablePacking.Batch

#print axioms VariablePacking.Adaptive.Game.bundled_private
#print axioms VariablePacking.Adaptive.Game.bundled_edits
#print axioms VariablePacking.Batch.bundled_security
