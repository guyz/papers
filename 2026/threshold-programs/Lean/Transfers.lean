import Std

/- Local arithmetic in the space-bounded circuit simulations.
   Each move tests the sender's current balance and, when possible,
   credits the same amount to the recipient. -/
namespace Transfers

def debit (x c : Int) := if x ≥ c then x-c else x

theorem digit_gate {D R A q d : Int}
    (pd : 0 < D) (r0 : 0 ≤ R) (a0 : 0 ≤ A)
    (r : 7*R ≤ 2*D) (a : 7*A ≤ 2*D)
    (gate : q = 1 ∨ q = 2) (digit : d = 0 ∨ d = 1 ∨ d = 2) :
    0 < q*D-A ∧
    ((d*D+R ≥ q*D-A) ↔ d ≥ q) ∧
    debit (debit (d*D+R) (q*D-A)) D = R + if d ≥ q then A else 0 := by
  rcases gate with rfl|rfl <;> rcases digit with rfl|rfl|rfl <;>
    simp only [debit,Int.zero_mul,Int.one_mul] <;> omega

structure State where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def zx (s : State) (a : Int) :=
  if s.z ≥ a then State.mk (s.x+a) s.y (s.z-a) else s

def xy (s : State) (a : Int) :=
  if s.x ≥ a then State.mk (s.x-a) (s.y+a) s.z else s

def xz (s : State) (a : Int) :=
  if s.x ≥ a then State.mk (s.x-a) s.y (s.z+a) else s

def yx (s : State) (a : Int) :=
  if s.y ≥ a then State.mk (s.x+a) (s.y-a) s.z else s

theorem upward {s : State} {A F : Int}
    (_cost : 0 < F) (_large : F < A) (small : 0 ≤ s.x ∧ s.x < A)
    (bank : s.z ≥ A-F) :
    xz (xy (zx s (A-F)) A) (A-F) =
      if s.x ≥ F then State.mk (s.x-F) (s.y+A) (s.z+F-A) else s := by
  cases s
  simp only [zx, xy, xz] at *
  repeat' split
  all_goals simp only [State.mk.injEq, true_and] at * <;> omega

theorem downward {s : State} {A F : Int}
    (small : 0 ≤ s.x ∧ 0 ≤ A ∧ s.x+A < F) :
    0 < F-A ∧
    ((yx s F).x ≥ F-A ↔ s.y ≥ F) := by
  simp only [yx]
  split <;> simp <;> omega

theorem downward_action {s : State} {A F : Int}
    (small : 0 ≤ s.x ∧ 0 ≤ A ∧ s.x+A < F) :
    xz (yx s F) (F-A) =
      if s.y ≥ F then State.mk (s.x+A) (s.y-F) (s.z+F-A) else s := by
  cases s
  simp only [xz,yx] at *
  repeat' split
  all_goals simp only [State.mk.injEq, true_and] at * <;> omega

theorem complement_test {x y total c : Int} (eq : x+y=total) :
    (y ≥ c ↔ x < total-c+1) := by omega

end Transfers
