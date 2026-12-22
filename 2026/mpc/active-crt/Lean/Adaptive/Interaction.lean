module
public import Adaptive.Driver

/-!
# Forward interactive execution

A reference keeps its input assignment and its tape fixed. The deployed
machine takes one step at a time. Only an accepted disclosure changes the
assignment used by the simulator. Invalid disclosure requests are ignored.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Interaction
open Network Replay Finset

variable {n t : ℕ} {Ω H Q A W : Type}
inductive Action (n : ℕ) (Q : Type)
| send (q : Q)
| expose (j : Fin n)

abbrev Outside (n : ℕ) (Q A W : Type) := Driver (Action n Q) (Option A) W

structure Kernel (n t : ℕ) (Ω H Q A : Type) where
  initial : H
  read : SetOf n → Ω → SetOf n → H → A
  update : SetOf n → H → A → Q → H
  shift : SetOf n → SetOf n → H → Ω → Ω
  undo : SetOf n → SetOf n → H → Ω → Ω

structure State (n : ℕ) (Ω H : Type) where
  roster : SetOf n
  stage : H
  tape : Ω

inductive Rest (n : ℕ) (Q A W : Type)
| endOf (out : W)
| next (j : Fin n) (d : Outside n Q A W)

structure Cursor (n : ℕ) (H Q A W : Type) where
  roster : SetOf n
  stage : H
  rest : Rest n Q A W

namespace Cursor
variable (c : Cursor n H Q A W)
def req : Option (Fin n) := match c.rest with
| .endOf _ => none
| .next i _ => some i
def result : Option W := match c.rest with
| .endOf out => some out
| .next _ _ => none
end Cursor

namespace Kernel
variable (b : Kernel n t Ω H Q A) (T : SetOf n) (w : Ω)

def assignment (sim : Bool) (r : SetOf n) := if sim then r else univ

def step (sim : Bool) (a : State n Ω H) : Action n Q → State n Ω H × Option A
| .send q =>
  let v := b.read (assignment sim a.roster) a.tape a.roster a.stage
  (⟨a.roster,b.update a.roster a.stage v q,a.tape⟩,some v)
| .expose i =>
  if i ∉ a.roster ∧ a.roster.card < t then
    let u := insert i a.roster
    (⟨u,a.stage,if sim then b.shift a.roster u a.stage a.tape else a.tape⟩,none)
  else (a,none)

def start : State n Ω H := ⟨∅,b.initial,w⟩

def skip (r : SetOf n) (h : H) : Outside n Q A W → Cursor n H Q A W
| .stop out => ⟨r,h,.endOf out⟩
| .ask (.send q) f =>
  let v := b.read T w r h
  skip r (b.update r h v q) (f (some v))
| .ask (.expose i) f =>
  if i ∉ r ∧ r.card < t then ⟨r,h,.next i (f none)⟩ else skip r h (f none)

def more (c : Cursor n H Q A W) : Cursor n H Q A W :=
  match c.rest with
  | .endOf _ => c
  | .next i d => b.skip T w (insert i c.roster) c.stage d

def slice (d : Outside n Q A W) : ℕ → Cursor n H Q A W
| 0 => b.skip T w ∅ b.initial d
| k+1 => b.more T w (slice d k)

/-- A path contains only elementary activations on the specified reference. -/
inductive Path : SetOf n → H → SetOf n → H → Prop
| same (r h) : Path r h r h
| send (r h q) {s u} (tail : Path r (b.update r h (b.read T w r h) q) s u) :
    Path r h s u
| expose (r h i) (new : i ∉ r) (room : r.card < t) {s u}
    (tail : Path (insert i r) h s u) : Path r h s u

variable {b T w} {r r' r'' : SetOf n} {h h' h'' : H}
theorem Path.join (first : b.Path T w r h r' h') (last : b.Path T w r' h' r'' h'') :
    b.Path T w r h r'' h'' := by
  induction first with
  | same => exact last
  | send r h q _ ih => exact .send r h q (ih last)
  | expose r h i new room _ ih => exact .expose r h i new room (ih last)

variable (b T w)
theorem skipped (r : SetOf n) (h : H) (d : Outside n Q A W) :
    let c := b.skip T w r h d
    b.Path T w r h c.roster c.stage ∧ c.roster = r ∧
      ∀ i f, c.rest = .next i f → i ∉ r ∧ r.card < t := by
  induction d generalizing h r with
  | stop out => exact ⟨.same _ _,rfl,by intros; contradiction⟩
  | ask a f ih =>
    cases a with
    | send q =>
      obtain ⟨p,e,v⟩ := ih (some (b.read T w r h)) r (b.update r h (b.read T w r h) q)
      exact ⟨.send r h q p,e,v⟩
    | expose j =>
      simp only [skip]
      split
      · rename_i ok
        exact ⟨.same _ _,rfl,by rintro _ _ e; cases e; exact ok⟩
      · exact ih none r h

variable (d : Outside n Q A W)
theorem sliced (k : ℕ) :
    let c := b.slice T w d k
    b.Path T w ∅ b.initial c.roster c.stage ∧ c.roster.card ≤ t ∧
      ∀ i f, c.rest = .next i f → i ∉ c.roster ∧ c.roster.card = k ∧ k < t := by
  induction k with
  | zero =>
    obtain ⟨p,e,v⟩ := b.skipped T w ∅ b.initial d
    simp only [slice]
    refine ⟨p,by simp [e],?_⟩
    intro i f next
    obtain ⟨new,room⟩ := v _ _ next
    rw [e,card_empty]
    exact ⟨new,rfl,by simpa using room⟩
  | succ k ih =>
    rw [slice,more]
    obtain ⟨p,sz,v⟩ := ih
    split
    · rename_i z eq
      exact ⟨p,sz,by intro i f e; rw [eq] at e; contradiction⟩
    · rename_i j f eq
      obtain ⟨new,card,room⟩ := v j f eq
      obtain ⟨p',e,v'⟩ := b.skipped T w (insert j (b.slice T w d k).roster)
        (b.slice T w d k).stage f
      have c := card_insert_of_notMem new
      rw [card] at c
      refine ⟨p.join (.expose _ _ _ new (by omega) p'),by rw [e,c]; omega,?_⟩
      intro i g next
      obtain ⟨fr,lt⟩ := v' _ _ next
      rw [e]
      exact ⟨fr,c,by omega⟩

theorem later (k : ℕ) :
    let c := b.slice T w d k
    let z := b.slice T w d (k+1)
    b.Path T w c.roster c.stage z.roster z.stage ∧
    z.roster = match c.req with
    | none => c.roster
    | some j => insert j c.roster := by
  have v := (b.sliced T w d k).2.2
  dsimp only
  rw [slice,more,Cursor.req]
  split
  · exact ⟨.same _ _,rfl⟩
  · rename_i i f eq
    obtain ⟨new,card,room⟩ := v i f eq
    obtain ⟨p,e,_⟩ := b.skipped T w (insert i (b.slice T w d k).roster)
      (b.slice T w d k).stage f
    exact ⟨.expose _ _ _ new (by omega) p,e⟩

theorem between {j k : ℕ} (le : j ≤ k) :
    let a := b.slice T w d j
    let z := b.slice T w d k
    b.Path T w a.roster a.stage z.roster z.stage := by
  induction le with
  | refl => exact .same _ _
  | step h ih => exact ih.join (b.later T w d _).1

def run : Run n (Cursor n H Q A W) := fun k =>
  let c := b.slice T w d k
  ⟨c.req,c⟩

theorem roster (k : ℕ) : disclosed (b.run T w d) k = (b.slice T w d k).roster := by
  induction k with
  | zero => exact (b.skipped T w ∅ b.initial d).2.1.symm
  | succ k ih =>
    rw [disclosed,ih]
    exact (b.later T w d k).2.symm

def system (bad : SetOf n → Finset Ω) (edge : Finset Ω) :
    System n Ω (Cursor n H Q A W) where
  ref T w := b.run T w d
  shift k T U w := b.shift T U (b.slice T w d k).stage w
  undo k T U w := b.undo T U (b.slice U w d k).stage w
  faults := bad
  edge := edge


end Kernel
end CRTActive.Interaction
