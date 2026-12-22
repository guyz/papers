module
public import Adaptive.Scale
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand

/-!
# Choosing the CRT bases from the public parameters

The interval from n to 6 n ⌈log₂(n+1)⌉ contains at least n eligible
primes even after excluding the field characteristic. We choose the
first n in increasing order. The bit cap is the ceiling of the binary
logarithm of one plus the largest selected base, as in the protocol.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source.PrimeSupply
open Finset

variable {n : ℕ}

def bound (n : ℕ) := 6*n*Nat.clog 2 (n+1)

theorem logLower (hn : 2 ≤ n) : 2 ≤ Nat.clog 2 (n+1) := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  simp only [pow_one]
  omega

theorem bound_lt (hn : 2 ≤ n) : bound n < 2^(3*Nat.clog 2 (n+1)) := by
  let l := Nat.clog 2 (n+1)
  have hl : 2 ≤ l := logLower hn
  have hn' : n < 2^l := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have hl' : l ≤ 2^(l-1) := by
    have h := Nat.lt_two_pow_self (n := l-1)
    omega
  calc
    bound n = 6*n*l := rfl
    _ < (2^3)*2^l*2^(l-1) :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (by decide) hn'.le (by omega)) hl' (by omega)
    _ = 2^(3+l+(l-1)) := by rw [pow_add,pow_add]
    _ ≤ 2^(3*l) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Chebyshev's explicit lower bound supplies twice as many primes
as parties before removing the small primes and the field prime. -/
theorem enough (hn : 2 ≤ n) : 2*n ≤ Nat.primeCounting (bound n) := by
  let l := Nat.clog 2 (n+1)
  have hl : 2 ≤ l := logLower hn
  have hb : 4 ≤ bound n := by
    change 4 ≤ 6*n*l
    nlinarith
  have logBound : Real.log (bound n : ℝ) ≤ (3*l:ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (show 0 < bound n by omega))
      (by exact_mod_cast (bound_lt hn).le)
  suffices ((2*n:ℕ):ℝ) ≤ Nat.primeCounting (bound n) by exact_mod_cast this
  apply le_trans _ (Chebyshev.pi_ge_of_four_le hb)
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < bound n by omega)))).mpr
  apply (mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg (2*n))).trans
  change _ ≤ ((6*n*l:ℕ):ℝ)*Real.log 2
  push_cast
  exact le_of_eq (by ring)

def eligible (n p : ℕ) := ((bound n).primesLE \ n.primesLE).erase p

theorem count (hn : 2 ≤ n) (p : ℕ) : n ≤ (eligible n p).card := by
  have lo : n.primesLE.card ≤ n-1 := by
    have sub : n.primesLE ⊆ Icc 2 n := fun _ i =>
      mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE i,Nat.le_of_mem_primesLE i⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    omega
  have hi : 2*n ≤ (bound n).primesLE.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact enough hn
  apply le_trans _ pred_card_le_card_erase
  exact le_trans (by omega : n ≤ ((bound n).primesLE.card-n.primesLE.card)-1)
    (Nat.sub_le_sub_right (le_card_sdiff _ _) 1)

/-- The i-th available prime. Only indices below n are used. -/
def base (hn : 2 ≤ n) (p i : ℕ) :=
  if h : i < n then (eligible n p).orderEmbOfCardLe (count hn p) ⟨i,h⟩ else 0

variable (hn : 2 ≤ n) (p : ℕ)

theorem mem {i : ℕ} (hi : i < n) : base hn p i ∈ eligible n p := by
  rw [base,dite_eq_left hi]
  exact orderEmbOfCardLe_mem _ _ _

theorem properties {i : ℕ} (hi : i < n) :
    (base hn p i).Prime ∧ n < base hn p i ∧ Odd (base hn p i) ∧
      p ≠ base hn p i ∧ base hn p i ≤ 6*n*Nat.clog 2 (n+1) := by
  have h := mem hn p hi
  rw [eligible,mem_erase,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE] at h
  have prime := h.2.1.2
  have lt := lt_of_not_ge fun le => h.2.2 ⟨le,prime⟩
  exact ⟨prime,lt,prime.odd_of_ne_two (by omega),h.1.symm,h.2.1.1⟩

theorem increasing : StrictMonoOn (base hn p) (range n) := by
  intro i hi j hj lt
  rw [base,base,dite_eq_left (mem_range.mp hi),dite_eq_left (mem_range.mp hj)]
  exact ((eligible n p).orderEmbOfCardLe (count hn p)).strictMono (show
    (⟨i,mem_range.mp hi⟩ : Fin n) < ⟨j,mem_range.mp hj⟩ from lt)

/-- No eligible prime is skipped in the sorted enumeration. -/
theorem first {i q : ℕ} (hi : i < n) (prime : q.Prime) (large : n < q)
    (different : q ≠ p) (le : q ≤ base hn p i) : ∃ j ≤ i, base hn p j = q := by
  let s := eligible n p
  have inSet : q ∈ s := by
    change q ∈ eligible n p
    rw [eligible,mem_erase,mem_sdiff]
    exact ⟨different,Nat.mem_primesLE.mpr ⟨le.trans (properties hn p hi).2.2.2.2,prime⟩,
      fun bad => large.not_ge (Nat.le_of_mem_primesLE bad)⟩
  let j := (s.orderIsoOfFin rfl).symm ⟨q,inSet⟩
  have found : s.orderEmbOfFin rfl j = q := by
    rw [← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨q,inSet⟩)
  have earlier : j ≤ (⟨i,hi.trans_le (count hn p)⟩ : Fin s.card) := by
    apply (s.orderEmbOfFin rfl).le_iff_le.mp
    rw [found]
    rw [base,dite_eq_left hi] at le
    exact le
  have hj : j.val ≤ i := earlier
  refine ⟨j.val,hj,?_⟩
  rw [base,dite_eq_left (hj.trans_lt hi)]
  exact found

/-- A compact cap computed from the last of the n selected primes. -/
def cap (hn : 2 ≤ n) (p : ℕ) := Nat.clog 2 (base hn p (n-1)+1)

theorem cap_le : cap hn p ≤ 3*Nat.clog 2 (n+1) := by
  apply Nat.clog_le_of_le_pow
  exact ((properties hn p (i := n-1) (by omega)).2.2.2.2).trans_lt (bound_lt hn)

theorem below {i : ℕ} (hi : i < n) : base hn p i < 2^cap hn p := by
  have h := (increasing hn p).monotoneOn (mem_range.mpr hi)
    (mem_range.mpr (show n-1 < n by omega)) (by omega : i ≤ n-1)
  exact h.trans_lt (show base hn p (n-1) < 2^cap hn p from
    Nat.le_pow_clog (by decide : 1 < 2) _)

theorem supply (hn : 2 ≤ n) (p : ℕ) :
    ∃ β : ℕ → ℕ, Set.InjOn β (range n) ∧
      ∀ i ∈ range n, (β i).Prime ∧ n < β i ∧ Odd (β i) ∧ p ≠ β i ∧
        β i ≤ 6*n*Nat.clog 2 (n+1) ∧ β i < 2^(3*Nat.clog 2 (n+1)) := by
  refine ⟨base hn p,(increasing hn p).injOn,?_⟩
  intro i hi
  obtain ⟨a,b,c,d,e⟩ := properties hn p (mem_range.mp hi)
  exact ⟨a,b,c,d,e,e.trans_lt (bound_lt hn)⟩

/-- If only the desired field length is specified, Bertrand's
postulate supplies a prime of exactly that length. -/
theorem field {b : ℕ} (hb : 1 ≤ b) : ∃ p : ℕ, p.Prime ∧ Nat.clog 2 p = b := by
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(b-1)) (by positivity)
  have upper : Nat.clog 2 q ≤ b := by
    apply Nat.clog_le_of_le_pow
    simpa only [mul_comm (2:ℕ),← pow_succ,Nat.sub_add_cancel hb] using hi
  have lower := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr lo
  exact ⟨q,prime,by omega⟩

/-- The public circuit and party data. The field can be specified
separately. The CRT primes and their bit cap are computed below. -/
structure Request (lam : ℕ) where
  n : ℕ
  t : ℕ
  inputs : ℕ
  gates : List Gate
  output : List ℕ
  ε : ℝ
  owner : ℕ → Fin n
  king : Fin n
  parties : 2 ≤ n
  positive : 0 < ε
  threshold : (t:ℝ) < (1/2-ε)*n
  security : 0 < lam

namespace Request
variable {lam : ℕ} (a : Request lam)

def N := 1+a.inputs+a.gates.length+a.output.length
def s := lam+2*a.n+2*Nat.clog 2 (a.N+2)+40

def program (p : ℕ) (prime : p.Prime) (large : 2^a.s < p) : Program lam where
  n := a.n
  t := a.t
  p := p
  inputs := a.inputs
  gates := a.gates
  output := a.output
  ε := a.ε
  c := cap a.parties p
  β := base a.parties p
  owner := a.owner
  king := a.king
  parties := a.parties
  positive := a.positive
  threshold := a.threshold
  prime := prime
  security := a.security
  large := large
  primes _ i := (properties a.parties p (mem_range.mp i)).1
  distinct := (increasing a.parties p).injOn
  different _ i := (properties a.parties p (mem_range.mp i)).2.2.2.1
  cap _ i := (below a.parties p (mem_range.mp i)).le

theorem accounting (p : ℕ) (prime : p.Prime) (large : 2^a.s < p) :
    let b := a.program p prime large
    a.ε * (b.bits:ℝ) ≤ 94*(a.N+a.n+a.n*a.output.length : ℕ)*(260:ℝ)*b.design.B := by
  intro b
  have result := b.accounting (κ := 3) (cap_le a.parties p)
  norm_num at result ⊢
  exact result

def atThreshold (p : ℕ) (prime : p.Prime) {k : ℕ} (security : lam ≤ a.n)
    (poly : a.N+2 ≤ (a.n+1)^k)
    (size : (24+2*k)*a.n*Nat.clog 2 (a.n+1) ≤ Nat.clog 2 p) : Program lam :=
  a.program p prime (sufficient a.parties security poly size).1

/-- The linear traffic bound with no CRT-prime or bit-cap hypotheses. -/
theorem linear (p : ℕ) (prime : p.Prime) {d k : ℕ} (security : lam ≤ a.n)
    (poly : a.N+2 ≤ (a.n+1)^k)
    (size : (24+2*k)*a.n*Nat.clog 2 (a.n+1) ≤ Nat.clog 2 p)
    (output : 1 ≤ a.output.length) (io : a.inputs+a.n*a.output.length ≤ d*a.gates.length) :
    let b := a.atThreshold p prime security poly size
    a.ε * (b.bits:ℝ) ≤ 48880*(1+2*(d:ℝ))*a.gates.length*Nat.clog 2 p := by
  intro b
  have result := b.linear (κ := 3) (cap_le a.parties p) security poly size output io
  apply result.trans_eq
  change 94*(1+2*(d:ℝ))*(257+(3:ℕ))*(1+(1:ℝ))*a.gates.length*Nat.clog 2 p = _
  push_cast
  ring

/-- Every integer length at or above the explicit sufficient length
admits a field and a program satisfying the same traffic estimate. -/
theorem existsLinear {b d k : ℕ} (security : lam ≤ a.n)
    (poly : a.N+2 ≤ (a.n+1)^k)
    (size : (24+2*k)*a.n*Nat.clog 2 (a.n+1) ≤ b)
    (output : 1 ≤ a.output.length) (io : a.inputs+a.n*a.output.length ≤ d*a.gates.length) :
    ∃ (p : ℕ) (prime : p.Prime) (large : 2^a.s < p), Nat.clog 2 p = b ∧
      a.ε * ((a.program p prime large).bits:ℝ) ≤ 48880*(1+2*(d:ℝ))*a.gates.length*b := by
  have npos : 0 < a.n := lt_of_lt_of_le (by decide) a.parties
  have lpos : 0 < Nat.clog 2 (a.n+1) := lt_of_lt_of_le (by decide) (logLower a.parties)
  have bpos : 1 ≤ b := lt_of_lt_of_le (by positivity) size
  obtain ⟨p,prime,len⟩ := field bpos
  have fit := size.trans_eq len.symm
  have large : 2^a.s < p := (sufficient a.parties security poly fit).1
  refine ⟨p,prime,large,len,?_⟩
  rw [← len]
  exact a.linear p prime security poly fit output io

end Request
end CRTActive.Hybrid.Wire.Source.PrimeSupply
