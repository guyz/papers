import Anchors

/- Local facts used by the constant-cell construction. Addresses, coverage
   of the constructed tables, and the parallel schedule are treated on paper. -/
namespace Cells
open Anchors

-- An interval guard pulled back to a narrower interval either misses one
-- of the two cuts or is empty. The two alternatives describe its support.
theorem support_cut {lo hi a b : Int} (width : hi - lo ≤ b - a) :
    (∀ x, lo ≤ x → x ≤ hi → ((a ≤ x ∧ x ≤ b) ↔ x ≤ b)) ∨
    (∀ x, lo ≤ x → x ≤ hi → ((a ≤ x ∧ x ≤ b) ↔ a ≤ x)) := by
  by_cases h : a ≤ lo
  · left; intros; omega
  · right; intros; omega

theorem halo {h a x z : Int} {A : List Edge} (near : Near (3*h-1) a x)
    (witness : Near h (run A a) z) : Near (4*h-1) (run A x) z := by
  have d := run_lip A near
  unfold Near at *
  omega

-- The first edge of a robust path is forced even off its core.
def Forced : List Edge → Int → Prop
| [], _ => True
| e::r, x => Safe r (e.move x) 0

theorem forced_append {P : List Edge} (hne : P ≠ []) (Q : List Edge) (x : Int) :
    Forced (P ++ Q) x ↔ Forced P x ∧ Safe Q (run P x) 0 := by
  cases P with
  | nil => contradiction
  | cons e r => simp only [List.cons_append, Forced, safe_append, run]

theorem extend_forced {A P Q : List Edge} {h a x z : Int} (ne : P ≠ [])
    (near : Near (3*h-1) a x) (witness : Near h (run A a) z)
    (left : Forced (A ++ P) x)
    (valid : Int → Prop) (inside : valid (run A x))
    (coarse : ∀ u, valid u → Near (4*h) u z → Forced (P ++ Q) u) :
    Forced ((A ++ P) ++ Q) x ∧ Near (4*h-1) (run ((A ++ P) ++ Q) x) (run (P ++ Q) z) := by
  have d := halo near witness
  have hco := coarse (run A x) inside (by unfold Near at *; omega)
  constructor
  · apply (forced_append (by simp [ne]) Q x).mpr
    rw [run_append]
    exact ⟨left, ((forced_append ne Q _).mp hco).2⟩
  · rw [List.append_assoc, run_append A]
    exact run_lip _ d

theorem probe_range {h x z t : Int} (d : Near (4*h-1) x z)
    (stop : gap z t ≤ 16*h) : gap x t < 20*h := by
  have g := gap_lip (t := t) d
  unfold Near at *
  omega

theorem same_side {h x y t : Int} (d : Near (3*h-1) x y)
    (far : 8*h < gap x t) : (x ≥ t ↔ y ≥ t) := by
  unfold Near gap at *
  split at far <;> omega

theorem probe_stop {h x z t : Int} (tr : List Edge) (d : Near (3*h-1) x z)
    (stop : gap (run tr z) t ≤ 4*h) : gap (run tr x) t ≤ 8*h := by
  have g := gap_lip (t := t) (run_lip tr d)
  unfold Near at *
  omega

-- Each point has a deterministic complete trace. On a chain of overlapping
-- neighborhoods we can propagate the first m steps in either direction.
variable {α β : Type}
def Covers (trace : α → List β) (U : α → Prop) (p : List β) :=
    ∀ x, U x → (trace x).take p.length = p

theorem neighboring {trace : α → List β} {U V : α → Prop} {p q : List β} {m : Nat}
    (a : Covers trace U p) (b : Covers trace V q) (overlap : ∃ x, U x ∧ V x)
    (hp : m ≤ p.length) (hq : m ≤ q.length) : p.take m = q.take m := by
  obtain ⟨x,hu,hv⟩ := overlap
  calc
    _ = ((trace x).take p.length).take m := congrArg (List.take m) (a x hu).symm
    _ = (trace x).take m := by rw [List.take_take, Nat.min_eq_left hp]
    _ = ((trace x).take q.length).take m := by rw [List.take_take, Nat.min_eq_left hq]
    _ = _ := congrArg (List.take m) (b x hv)

theorem shortest {trace : α → List β} {U : Nat → α → Prop} {p : Nat → List β}
    {k j : Nat} (valid : ∀ i, i ≤ k → Covers trace (U i) (p i))
    (overlap : ∀ i, i < k → ∃ x, U i x ∧ U (i+1) x)
    (hj : j ≤ k) (least : ∀ i, i ≤ k → (p j).length ≤ (p i).length) :
    ∀ x, (∃ i, i ≤ k ∧ U i x) → (trace x).take (p j).length = p j := by
  let m := (p j).length
  have eq : ∀ i, i ≤ k → (p i).take m = (p 0).take m := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i ≤ k := by omega
      exact (neighboring (valid i hi') (valid (i+1) hi) (overlap i hi)
        (least i hi') (least (i+1) hi)).symm.trans (ih hi')
  rintro x ⟨i,hi,hx⟩
  have step := congrArg (List.take m) (valid i hi x hx)
  rw [List.take_take, Nat.min_eq_left (least i hi), eq i hi, ← eq j hj] at step
  simpa [m] using step
end Cells
