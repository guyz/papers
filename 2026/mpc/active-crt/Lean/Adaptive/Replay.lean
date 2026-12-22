module

public import Core
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section
noncomputable section
open Finset

namespace CRTActive.Replay

/-- A segment ends immediately before the next state disclosure. The last
segment contains the joint output and has no further request. Pad a short run
with empty segments. A request made before the first message is allowed. -/
structure Segment (n : ℕ) (V : Type) where
  request : Option (Fin n)
  record : V

abbrev Run (n : ℕ) (V : Type) := ℕ → Segment n V

variable {n : ℕ} {V Ω : Type}

def disclosed (r : Run n V) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k+1 => match (r k).request with
    | none => disclosed r k
    | some j => insert j (disclosed r k)

theorem restore {a b : Run n V} (k : ℕ) (copies : ∀ j < k, a j = b j) :
    disclosed a k = disclosed b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [disclosed, copies k (by omega), ih (fun j h => copies j (by omega))]

/-- Fixed coins for the adversary are implicit. ref T uses true inputs on T
and dummy inputs elsewhere. At a request the change is made before the
new state is given out. Completing with univ is only used by the proof. -/
structure System (n : ℕ) (Ω V : Type) where
  ref : Finset (Fin n) → Ω → Run n V
  shift : ℕ → Finset (Fin n) → Finset (Fin n) → Ω → Ω
  undo : ℕ → Finset (Fin n) → Finset (Fin n) → Ω → Ω
  faults : Finset (Fin n) → Finset Ω
  edge : Finset Ω

abbrev Point (n : ℕ) (Ω : Type) := Finset (Fin n) × Ω

namespace System
variable (g : System n Ω V)

def honest (a : Point n Ω) : Prop := a.2 ∉ g.faults a.1 ∧ a.2 ∉ g.edge

def atCut (k : ℕ) (a : Point n Ω) : Prop :=
  disclosed (g.ref a.1 a.2) k = a.1

def advance (k : ℕ) (a : Point n Ω) : Point n Ω :=
  let t := disclosed (g.ref a.1 a.2) (k+1)
  (t, g.shift k a.1 t a.2)

def pos (w : Ω) : ℕ → Point n Ω
  | 0 => (∅, w)
  | k+1 => g.advance k (pos w k)

def safe (w : Ω) (k : ℕ) : Prop := ∀ j < k, g.honest (g.pos w j)

def observation (w : Ω) (j : ℕ) : Segment n V :=
  let a := g.pos w j
  g.ref a.1 a.2 j

/-- The two admissible destinations are the next disclosure prefix and,
on the last segment, the comparison with the real experiment. -/
def destination (t k : ℕ) (a : Point n Ω) : Finset (Fin n) :=
  if k < t then (g.advance k a).1 else univ

def moved (t k : ℕ) (a : Point n Ω) : Ω :=
  g.shift k a.1 (g.destination t k a) a.2

/-- This local interface concerns a single fixed prefix. No distribution on
the tapes at a dynamically selected disclosure is assumed. -/
structure Local (t : ℕ) : Prop where
  history : ∀ k ≤ t, ∀ a, g.atCut k a → g.honest a →
    ∀ j ≤ k, g.ref (g.destination t k a) (g.moved t k a) j = g.ref a.1 a.2 j
  inverse : ∀ k ≤ t, ∀ a, g.atCut k a → g.honest a →
    g.undo k a.1 (g.destination t k a) (g.moved t k a) = a.2

variable {t : ℕ} (cert : g.Local t)
include cert

theorem advanceHistory (k : ℕ) (hk : k < t) (a : Point n Ω) (ha : g.atCut k a)
    (h : g.honest a) (j : ℕ) (hj : j ≤ k) :
    g.ref (g.advance k a).1 (g.advance k a).2 j = g.ref a.1 a.2 j := by
  have e := cert.history k hk.le a ha h j hj
  simp only [moved, destination, ite_eq_left hk] at e
  exact e

theorem reached {k : ℕ} (hk : k ≤ t) (w : Ω) (h : g.safe w k) : g.atCut k (g.pos w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (by omega) (fun j hj => h j (by omega))
    have link := g.advanceHistory cert k hk (g.pos w k) prev (h k (by omega))
    exact restore (k+1) (fun j hj => link j (by omega))

/-- A state at the first failed check is still reached by an injection. The
condition on j=k is deliberately absent from safe w k. -/
theorem posInj {k : ℕ} (hk : k ≤ t) {x y : Ω} (hx : g.safe x k) (hy : g.safe y k)
    (e : g.pos x k = g.pos y k) : x = y := by
  induction k with
  | zero => exact congrArg Prod.snd e
  | succ k ih =>
    have back (w : Ω) (h : g.safe w (k+1)) :
        let b := g.pos w (k+1)
        let old := disclosed (g.ref b.1 b.2) k
        (old, g.undo k old b.1 b.2) = g.pos w k := by
      intro b old
      have prior := g.reached cert (show k ≤ t by omega) w (fun j hj => h j (by omega))
      have now := h k (by omega)
      have oldset : old = (g.pos w k).1 :=
        (restore k (fun j hj => g.advanceHistory cert k hk _ prior now j hj.le)).trans prior
      have rev := cert.inverse k (by omega) _ prior now
      simp only [moved, destination, ite_eq_left (show k < t from hk)] at rev
      rw [oldset]
      exact Prod.ext rfl rev
    apply ih (by omega) (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))
    exact (back x hx).symm.trans (by rw [e]; exact back y hy)

theorem allHistory (k : ℕ) (hk : k ≤ t) (w : Ω) (h : g.safe w k) (j : ℕ) (hj : j ≤ k) :
    g.ref (g.pos w k).1 (g.pos w k).2 j = g.observation w j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    rcases eq_or_ne j (k+1) with rfl | hj'
    · rfl
    have earlier : g.safe w k := fun i hi => h i (by omega)
    exact (g.advanceHistory cert k hk _ (g.reached cert (by omega) w earlier)
      (h k (by omega)) j (by omega)).trans (ih (by omega) earlier (by omega))

omit cert in
def complete (t : ℕ) (w : Ω) : Ω := g.moved t t (g.pos w t)

omit cert in
def decode (t : ℕ) (w : Ω) : Ω :=
  let undoCut (j : ℕ) (a : Point n Ω) :=
    let old := disclosed (g.ref a.1 a.2) j
    (old, g.undo j old a.1 a.2)
  let a := undoCut t (univ,w)
  ((List.range t).foldr undoCut a).2

theorem matchRun (w : Ω) (h : g.safe w (t+1)) (j : ℕ) (hj : j ≤ t) :
    g.ref univ (g.complete t w) j = g.observation w j := by
  have prev : g.safe w t := fun i hi => h i (by omega)
  have a := cert.history t le_rfl _ (g.reached cert le_rfl w prev) (h t (by omega)) j hj
  rw [show g.destination t t (g.pos w t) = univ by simp [destination]] at a
  exact a.trans (g.allHistory cert t le_rfl w prev j hj)

theorem recover (w : Ω) (h : g.safe w (t+1)) : g.decode t (g.complete t w) = w := by
  let undoCut (j : ℕ) (a : Point n Ω) :=
    let old := disclosed (g.ref a.1 a.2) j
    (old, g.undo j old a.1 a.2)
  have back (k : ℕ) (hk : k ≤ t) :
      undoCut k (g.destination t k (g.pos w k),g.moved t k (g.pos w k)) = g.pos w k := by
    have prev := g.reached cert hk w (fun i hi => h i (by omega))
    have now := h k (by omega)
    have eq := (restore k (fun j hj => cert.history k hk _ prev now j hj.le)).trans prev
    simp only [undoCut, eq, cert.inverse k hk _ prev now]
  have fold (k : ℕ) (hk : k ≤ t) :
      (List.range k).foldr undoCut (g.pos w k) = g.pos w 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have sub := back k (by omega)
      simp only [destination, moved, ite_eq_left (show k < t from hk)] at sub
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      change (List.range k).foldr undoCut
        (undoCut k ((g.advance k (g.pos w k)).1, (g.advance k (g.pos w k)).2)) = _
      rw [show undoCut k (g.advance k (g.pos w k)) = g.pos w k from sub]
      exact ih (by omega)
  have fin := back t le_rfl
  rw [show g.destination t t (g.pos w t) = univ by simp [destination]] at fin
  change ((List.range t).foldr undoCut (undoCut t (univ, g.moved t t (g.pos w t)))).2 = w
  rw [fin, fold t le_rfl]
  rfl
end System
end CRTActive.Replay
