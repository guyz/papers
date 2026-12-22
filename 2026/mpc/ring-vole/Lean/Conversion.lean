import Std

/- Counting the exact number of unsuccessful shifts, including negative errors.
   Sums use half-open integer intervals starting at zero. -/
namespace Conversion

def total (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => total f n + f n

def liftValue (M q t : Int) := (M*t)/q
def convert (M q t : Int) := liftValue M q (t%q) % M

def residual (M q b D k : Int) :=
  liftValue M q (b+D) - liftValue M q b - k

def failure (M q b D k : Int) :=
  if (convert M q (b+D) - convert M q b) % M = k % M then (0:Int) else 1

theorem period (M q t : Int) (pos : 0 < q) :
    liftValue M q (t+q) = liftValue M q t + M := by
  unfold liftValue
  rw [Int.mul_add, Int.add_mul_ediv_right _ _ (by omega)]

theorem wrap (M q t : Int) (pos : 0 < q) :
    convert M q t = liftValue M q t % M := by
  have eq : M*t = M*(t%q) + q*(M*(t/q)) := by
    have h := congrArg (fun z => M*z) (Int.emod_add_mul_ediv t q)
    grind
  unfold convert liftValue
  rw [eq, Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left]

theorem failed (M q b D k : Int) (pos : 0 < q) :
    failure M q b D k = if residual M q b D k % M = 0 then 0 else 1 := by
  unfold failure residual
  rw [wrap _ _ _ pos, wrap _ _ _ pos, ← Int.sub_emod]
  simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero]

theorem slide (f : Int → Int) (b : Int) (n : Nat) :
    total (fun i => f (b+1+i)) n - total (fun i => f (b+i)) n =
    f (b+n) - f b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Int.natCast_succ]
    rw [show b+1+↑n = b+(↑n+1) by omega]
    omega

theorem sumResidues (M b D k : Int) (q : Nat) (pos : 0 < (q:Int)) :
    total (fun i => residual M q (b+i) D k) q = M*D-q*k := by
  let w (x : Int) := total (fun i => liftValue M q (x+i)) q
  have step (x : Int) : w (x+1) = w x + M := by
    have h := slide (liftValue M q) x q
    rw [period _ _ _ pos] at h
    unfold w
    omega
  have jumps (x : Int) (n : Nat) : w (x+n) = w x + M*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc, step, ih]
      grind
  have sum (n : Nat) : total (fun i => residual M q (b+i) D k) n =
      total (fun i => liftValue M q (b+D+i)) n -
      total (fun i => liftValue M q (b+i)) n - n*k := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      simp only [total, ih, Int.natCast_succ]
      unfold residual
      rw [show b+↑n+D = b+D+↑n by omega]
      grind
  rw [sum]
  change w (b+D) - w b - ↑q*k = _
  by_cases h : D ≥ 0
  · have hh := jumps b D.toNat
    rw [Int.toNat_of_nonneg h] at hh
    omega
  · have hh := jumps (b+D) (-D).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -D), show b+D + -D = b by omega,
      Int.mul_neg] at hh
    omega

theorem lowResidue (M q b D k : Int) (pos : 0 < q) :
    residual M q b D k = ((M*b)%q + (M*D-q*k))/q := by
  have eq : M*(b+D) = ((M*b)%q + (M*D-q*k)) + q*((M*b)/q+k) := by
    have h := Int.emod_add_mul_ediv (M*b) q
    grind
  unfold residual liftValue
  rw [eq, Int.add_mul_ediv_left _ _ (by omega)]
  omega

theorem signedCount (M q b D k : Int) (pos : 0 < q) (large : 2 ≤ M)
    (lo : -q < M*D-q*k) (hi : M*D-q*k < q) :
    failure M q b D k =
      if 0 ≤ M*D-q*k then residual M q b D k else -residual M q b D k := by
  rw [failed _ _ _ _ _ pos, lowResidue _ _ _ _ _ pos]
  have a := Int.emod_nonneg (M*b) (by omega : q ≠ 0)
  have c := Int.emod_lt_of_pos (M*b) pos
  let z := (M*b)%q + (M*D-q*k)
  by_cases h : 0 ≤ M*D-q*k
  · have hz : 0 ≤ z/q := Int.ediv_nonneg (by unfold z; omega) (by omega)
    have ht : z/q < 2 := (Int.ediv_lt_iff_lt_mul pos).mpr (by unfold z; omega)
    rw [ite_eq_left h]
    change (if z/q % M = 0 then (0:Int) else 1) = z/q
    rw [Int.emod_eq_of_lt hz (by omega : z/q < M)]
    split <;> omega
  · have hz : -1 ≤ z/q := (Int.le_ediv_iff_mul_le pos).mpr (by unfold z; omega)
    have ht : z/q < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by unfold z; omega)
    rw [ite_eq_right h]
    change (if z/q % M = 0 then (0:Int) else 1) = -(z/q)
    by_cases hzero : z/q = 0
    · simp [hzero]
    · have hn : z/q = -1 := by omega
      have hm : (-1 + 1*M)%M = (-1)%M := Int.add_mul_emod_self_right _ _ _
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ -1+1*M) (by omega : -1+1*M < M)] at hm
      rw [hn, ← hm]
      split <;> omega

theorem exactCount (M b D k : Int) (q : Nat) (pos : 0 < (q:Int)) (large : 2 ≤ M)
    (lo : -(q:Int) < M*D-q*k) (hi : M*D-q*k < q) :
    total (fun i => failure M q (b+i) D k) q = ↑(M*D-q*k).natAbs := by
  have sum (n : Nat) : total (fun i => failure M q (b+i) D k) n =
      if 0 ≤ M*D-q*k then total (fun i => residual M q (b+i) D k) n
      else -total (fun i => residual M q (b+i) D k) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      simp only [total, ih, signedCount M q (b+n) D k pos large lo hi]
      split <;> omega
  rw [sum, sumResidues _ _ _ _ _ pos]
  split <;> omega

end Conversion
#print axioms Conversion.exactCount
