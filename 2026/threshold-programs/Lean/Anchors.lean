import Std

/- Trace stability and the two joins in the precision-by-block construction.
   The lists name chosen edges. Instruction addresses and table generation
   are handled in the mathematical proof accompanying the executable. -/
namespace Anchors

def Near (e x y : Int) := x ≤ y + e ∧ y ≤ x + e

structure Edge where
  threshold : Int
  high : Bool
  move : Int → Int
  lip : ∀ e x y, Near e x y → Near e (move x) (move y)

def gap (x t : Int) : Int := if x < t then t - 1 - x else x - t

def Accept (a : Edge) (x m : Int) : Prop :=
  (a.high = true ↔ x ≥ a.threshold) ∧ m ≤ 2 * gap x a.threshold

def run : List Edge → Int → Int
| [], x => x
| a::as, x => run as (a.move x)

def Safe : List Edge → Int → Int → Prop
| [], _, _ => True
| a::as, x, m => Accept a x m ∧ Safe as (a.move x) m

def Cert : List Edge → Int → Int → Prop
| [], _, _ => True
| a::as, x, m => Accept a x 0 ∧ Safe as (a.move x) m

theorem near_refl (x : Int) : Near 0 x x := by unfold Near; omega

theorem near_triangle {e f x y z : Int} (h : Near e x y) (k : Near f y z) :
    Near (e+f) x z := by unfold Near at *; omega

theorem gap_lip {e x y t : Int} (d : Near e x y) :
    Near e (gap x t) (gap y t) := by
  unfold Near gap at *
  split <;> split <;> omega

theorem accept_reuse {a : Edge} {m m' e x y : Int} (h : Accept a x m)
    (d : Near e x y) (slack : m' + 2*e ≤ m) (hm : 0 ≤ m') : Accept a y m' := by
  have g := gap_lip (t:=a.threshold) d
  unfold Near at *
  refine ⟨?_,by have := h.2; omega⟩
  rw [h.1]
  have := h.2
  unfold gap at this
  split at this <;> omega

theorem run_lip (tr : List Edge) {e x y : Int} (d : Near e x y) :
    Near e (run tr x) (run tr y) := by
  induction tr generalizing x y with
  | nil => exact d
  | cons a tr ih => exact ih (a.lip e x y d)

theorem safe_reuse {tr : List Edge} {m m' e x y : Int} (h : Safe tr x m)
    (d : Near e x y) (slack : m' + 2*e ≤ m) (hm : 0 ≤ m') : Safe tr y m' := by
  induction tr generalizing x y with
  | nil => trivial
  | cons a tr ih =>
    change Accept a x m ∧ Safe tr (a.move x) m at h
    exact ⟨accept_reuse h.1 d slack hm, ih h.2 (a.lip _ _ _ d)⟩

theorem run_append (a b : List Edge) (x : Int) :
    run (a++b) x = run b (run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons c a ih => exact ih (c.move x)

theorem safe_append (a b : List Edge) (x m : Int) :
    Safe (a++b) x m ↔ Safe a x m ∧ Safe b (run a x) m := by
  induction a generalizing x with
  | nil => simp [Safe,run]
  | cons c a ih => simp only [List.cons_append, Safe, run, ih, and_assoc]

theorem cert_append {a : List Edge} (ne : a ≠ []) (b : List Edge) (x m : Int) :
    Cert (a++b) x m ↔ Cert a x m ∧ Safe b (run a x) m := by
  cases a with
  | nil => contradiction
  | cons c a => simp only [List.cons_append, Cert, run, safe_append, and_assoc]

-- The old crossing trace P has already run, so its first guard needs no
-- extra margin. Only the new suffix Q is reused at shifted input.
theorem extend {A P Q : List Edge} {x z m mc e : Int}
    (nonempty : P ≠ []) (left : Cert (A++P) x m)
    (coarse : Cert (P++Q) z mc) (near : Near e z (run A x))
    (budget : m + 2*e ≤ mc) (pos : 0 ≤ m) :
    Cert ((A++P)++Q) x m ∧ Near e (run (P++Q) z) (run ((A++P)++Q) x) := by
  have ne : A++P ≠ [] := by simp [nonempty]
  have tail := ((cert_append nonempty Q z mc).mp coarse).2
  constructor
  · apply (cert_append ne Q x m).mpr
    refine ⟨left,?_⟩
    rw [run_append]
    exact safe_reuse tail (run_lip P near) budget pos
  · rw [List.append_assoc, run_append A]
    exact run_lip _ near

-- Continue with a same-scale right row. Its first decision is made on
-- the actual incoming state, and later guards use the stored margin.
theorem join_right {A R : List Edge} {b : Edge} {x z m mr e : Int}
    (ne : A ≠ []) (start : Cert A x m) (right : Cert (b::R) z mr)
    (first : Accept b (run A x) m) (near : Near e z (run A x))
    (budget : m + 2*e ≤ mr) (pos : 0 ≤ m) :
    Cert (A++(b::R)) x m ∧ Near e (run (b::R) z) (run (A++(b::R)) x) := by
  change Accept b z 0 ∧ Safe R (b.move z) mr at right
  constructor
  · apply (cert_append ne _ x m).mpr
    exact ⟨start,first,safe_reuse right.2 (b.lip _ _ _ near) budget pos⟩
  · rw [run_append]
    exact run_lip _ near

-- p = level * h. All margins in the joins are twice an integer gap.
theorem crossing_budget {h D p e : Int} (scale : 0 < h) (lo : h ≤ p)
    (hi : p ≤ D) (near : 2*e ≤ p+h) :
    0 ≤ 3*D-p ∧ 3*D-p + 2*e ≤ 6*D-2*p ∧ 6*D+2*p+2*e ≤ 10*D := by
  omega

theorem right_budget {h D p e : Int} (near : 2*e ≤ h) :
    3*D-p+2*e ≤ 3*D-(p-h) ∧ 3*D+(p-h)+2*e ≤ 3*D+p ∧
    (p-h)+2*h+2*e ≤ p+2*h := by omega

theorem endpoint {x y t e m : Int} (near : Near e x y) (stop : 2*gap x t ≤ m) :
    2*gap y t ≤ m+2*e := by
  have := gap_lip (t:=t) near
  unfold Near at *
  omega

theorem affine_lip {a c e x y : Int} (s : a = -1 ∨ a = 0 ∨ a = 1)
    (d : Near e x y) : Near e (a*x+c) (a*y+c) := by
  unfold Near at *
  rcases s with rfl|rfl|rfl <;> simp <;> omega

theorem cert_exact {tr : List Edge} {x m : Int} (v : Cert tr x m) (h : 0 ≤ m) :
    Safe tr x 0 := by
  cases tr with
  | nil => trivial
  | cons a tr =>
    change Accept a x 0 ∧ Safe tr (a.move x) m at v
    exact ⟨v.1,safe_reuse v.2 (near_refl _) (by omega) (by omega)⟩

end Anchors
