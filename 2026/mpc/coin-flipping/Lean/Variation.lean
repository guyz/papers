import Std

/- Thresholds are integers 1,...,H. Paths, the common outcome and
   accumulated variations are measured in units of the same grid. -/
namespace Variation

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem totalAdd (f g : Nat → Int) (H : Nat) :
    total (fun i => f i + g i) H = total f H + total g H := by
  induction H with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

def slot (a b : Nat) (v : Int) (i : Nat) : Int :=
  if a < i ∧ i ≤ b then v else 0

theorem slotSum (a b H : Nat) (v : Int) (hab : a ≤ b) (hb : b ≤ H) :
    total (slot a b v) H = ((b : Int) - a) * v := by
  suffices ∀ n : Nat, total (slot a b v) n = (↑(min n b) - ↑(min n a) : Int) * v by
    rw [this, Nat.min_eq_right hb, Nat.min_eq_right (Nat.le_trans hab hb)]
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, slot]
    split
    · have h : (↑(min (n+1) b) - ↑(min (n+1) a) : Int) =
          (↑(min n b) - ↑(min n a) : Int) + 1 := by omega
      rw [h, Int.add_mul, Int.one_mul]
    · have h : (↑(min (n+1) b) - ↑(min (n+1) a) : Int) =
          (↑(min n b) - ↑(min n a) : Int) := by omega
      rw [h, Int.add_zero]

def sgn (d : Int) : Int := if d < 0 then -1 else 1

theorem weightedJump (a H : Nat) (d z : Int) (h : a + d.natAbs ≤ H) :
    total (slot a (a + d.natAbs) (sgn d * z)) H = d * z := by
  rw [slotSum _ _ _ _ (by omega) h, Int.natCast_add]
  unfold sgn
  split
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    grind
  · rw [Int.ofNat_natAbs_of_nonneg (by omega)]
    grind

theorem disjointSlots (a b c d i : Nat) (h : b ≤ c) :
    ¬ ((a < i ∧ i ≤ b) ∧ (c < i ∧ i ≤ d)) := by omega

theorem step (b x y u v : Int) :
    (b-x)*(b-y) - (b-u)*(b-v) = (u-x)*(b-y)+(v-y)*(b-u) := by grind

abbrev Point := Int × Int

def finish (H : Nat) (x y : Int) (a c : Nat) : List Point → Point
  | [] => (x,y)
  | (u,v)::rest =>
    let a' := a + (u-x).natAbs
    let c' := c + (v-y).natAbs
    if a' ≤ H ∧ c' ≤ H then finish H u v a' c' rest else (x,y)

/-- The two tests use separate variation intervals. Joint survival
    zeroes all payments from the first violation onwards. -/
def pay (b : Int) (H : Nat) (x y : Int) (a c : Nat) : List Point → Nat → Int
  | [] => fun _ => 0
  | (u,v)::rest =>
    let a' := a + (u-x).natAbs
    let c' := c + (v-y).natAbs
    if a' ≤ H ∧ c' ≤ H then
      fun i => slot a a' (sgn (u-x) * (b-y)) i +
        (slot c c' (sgn (v-y) * (b-u)) i + pay b H u v a' c' rest i)
    else fun _ => 0

theorem totalZero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

def potential (b : Int) (p : Point) := (b-p.1)*(b-p.2)

theorem stoppedProduct (b : Int) (H : Nat) (x y : Int) (a c : Nat) (path : List Point) :
    total (pay b H x y a c path) H =
      (b-x)*(b-y) - potential b (finish H x y a c path) := by
  induction path generalizing x y a c with
  | nil => simp [pay, finish, totalZero, potential]
  | cons hd rest ih =>
    rcases hd with ⟨u,v⟩
    by_cases h : a + (u-x).natAbs ≤ H ∧ c + (v-y).natAbs ≤ H
    · simp only [finish, pay, ite_eq_left h]
      rw [totalAdd, totalAdd, weightedJump _ _ _ _ h.1, weightedJump _ _ _ _ h.2,
          ih, ← Int.add_assoc, ← step]
      omega
    · simp [pay, finish, h, totalZero, potential]

/-- Positive-integer comparisons after clearing the fifth roots and denominators. -/
theorem rateCertificate :
    13^5 < 5^8 ∧ 3^5*2^2 < 5^5 ∧
    5^3*1000^5 < 897^5*6^3 ∧ 1000^5 < 342^5*6^3 ∧
    55*897 + 37*342 < 62*1000 ∧
    3^8*10000^5 < 4417^5*5^8 ∧ 2^8*10000^5 < 2309^5*5^8 ∧
    25*4417 + 31*2309 < 25*7284 ∧ 7284^35*2^16 < 10000^35 := by
  decide +kernel

end Variation
