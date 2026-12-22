module

public import Adaptive.Trial

@[expose] public section
noncomputable section
open Finset
namespace CRTActive.Replay

/-- A finite decision tree with arbitrary rushing choices. Subsequent
queries can depend on all preceding answers. At a request the first
query of the next segment may be the entire state of that party. -/
inductive Tree (n : ℕ) (Q A : Type) : Type
| stop
| query (q : Q) (next : A → Tree n Q A)
| request (i : Fin n) (next : Tree n Q A)

abbrev Log (n : ℕ) (Q A : Type) := Segment n (List (Q × A))

namespace Tree
variable {n k : ℕ} {Q A : Type}

def play (answer : Q → A) : Tree n Q A → Run n (List (Q × A))
| .stop => fun _ => ⟨none, []⟩
| .request i next => fun
  | 0 => ⟨some i, []⟩
  | j+1 => play answer next j
| .query q next => fun
  | 0 => let x := answer q
         let head := play answer (next x) 0
         ⟨head.request, (q,x) :: head.record⟩
  | j+1 => play answer (next (answer q)) (j+1)

def visited (r : Run n (List (Q × A))) (k : ℕ) (q : Q) : Prop :=
  ∃ j ≤ k, ∃ x, (q,x) ∈ (r j).record

/-- No condition at all on unvisited branches or on the first request
about the state of the newly exposed party. -/
theorem replay (d : Tree n Q A) (a b : Q → A)
    (same : ∀ q, visited (play a d) k q → b q = a q) :
    ∀ j ≤ k, play b d j = play a d j := by
  induction d generalizing k with
  | stop => intro j _; rfl
  | request i next ih =>
    rintro (_|j) hj
    · rfl
    cases k with
    | zero => omega
    | succ k =>
      apply ih (k := k) _ j (by omega)
      rintro q ⟨l,hl,x,hx⟩
      exact same q ⟨l+1, by omega, x, hx⟩
  | query q next ih =>
    have hq : b q = a q := same q ⟨0,Nat.zero_le _, a q, by simp [play]⟩
    have tails := ih (a q) (k := k) (by
      rintro u ⟨l,hl,x,hx⟩
      apply same u
      refine ⟨l,hl,x,?_⟩
      cases l with
      | zero => rw [play]; exact List.mem_cons_of_mem _ hx
      | succ l => rw [play]; exact hx)
    rintro (_|j) hj
    · simp only [play, hq, tails 0 hj]
    · simp only [play, hq, tails (j+1) hj]

end Tree

/-- A plan is computed from the requests and answers up to the cut.
The simulation never needs the answers on unvisited branches. -/
abbrev Prefix (n k : ℕ) (Q A : Type) := Fin (k+1) → Log n Q A
abbrev SetOf (n : ℕ) := Finset (Fin n)

structure Game (n : ℕ) (Ω Q A Plan : Type) where
  driver : Tree n Q A
  answer : SetOf n → Ω → Q → A
  plan : (k : ℕ) → SetOf n → SetOf n → Prefix n k Q A → Plan
  forward : Plan → Ω → Ω
  backward : Plan → Ω → Ω
  faults : SetOf n → Finset Ω
  edge : Finset Ω

namespace Game
variable {n t : ℕ} {Ω Q A Plan : Type}
variable (d : Game n Ω Q A Plan)

def run (T : SetOf n) (w : Ω) := Tree.play (d.answer T w) d.driver

def frozen (k : ℕ) (T U S : SetOf n) (w : Ω) : Plan :=
  d.plan k T U (fun j => d.run S w j.val)

def system : System n Ω (List (Q × A)) where
  ref := d.run
  shift k T U w := d.forward (d.frozen k T U T w) w
  undo k T U w := d.backward (d.frozen k T U U w) w
  faults := d.faults
  edge := d.edge

/-- All requirements at a cut are phrased in terms of a single frozen
plan. The inverse has no access to the plan until the trace has been
recovered from the *target* tape. -/
def legal (t k : ℕ) (T U : SetOf n) (w : Ω) : Prop :=
  k ≤ t ∧ disclosed (d.run T w) k = T ∧ w ∉ d.faults T ∧ w ∉ d.edge ∧
    U = if k < t then disclosed (d.run T w) (k+1) else univ

theorem localOfPlan
    (pointwise : ∀ k T U w, d.legal t k T U w →
      ∀ q, Tree.visited (d.run T w) k q →
        d.answer U (d.forward (d.frozen k T U T w) w) q = d.answer T w q)
    (cancel : ∀ k T U w, d.legal t k T U w →
      let f := d.frozen k T U T w
      d.backward f (d.forward f w) = w) :
    d.system.Local t := by
  have played (k : ℕ) (T U : SetOf n) (w : Ω) (h : d.legal t k T U w) :
      ∀ j ≤ k, d.run U (d.forward (d.frozen k T U T w) w) j = d.run T w j :=
    Tree.replay d.driver _ _ (pointwise k T U w h)
  constructor
  · intro k hk a atK ok
    exact played k a.1 (d.system.destination t k a) a.2 ⟨hk,atK,ok.1,ok.2,rfl⟩
  · intro k hk a atK ok
    let U := d.system.destination t k a
    have h : d.legal t k a.1 U a.2 := ⟨hk,atK,ok.1,ok.2,rfl⟩
    let f := d.frozen k a.1 U a.1 a.2
    have eq : d.frozen k a.1 U U (d.forward f a.2) = f :=
      congrArg (d.plan k a.1 U) (funext fun j =>
        played k a.1 U a.2 h j.val (Nat.le_of_lt_succ j.isLt))
    change d.backward (d.frozen k a.1 U U (d.forward f a.2)) (d.forward f a.2) = a.2
    rw [eq]
    exact cancel _ _ _ _ h

end Game
end CRTActive.Replay
