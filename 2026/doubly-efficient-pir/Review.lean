import Std

/-!
Review.lean. Independent additions by the referee. Lean 4.36.0, `Std` only.

1. `Review.Layer.layers`: the symmetric rule on a prefix, equation (A.2) of the paper,
   for every coefficient function on r bits and every d ≥ 1. The weights are given by
   the Pascal recursion `pascal`, and `Review.Layer.pascal_binomial` identifies that
   recursion with the binomial sums printed in the paper.
2. `Review.Digits`: the digit-weight facts used for the homogenization in Lemma 3.1
   and for the gap of the row polynomial in Appendix B.
3. `Review.Arith`: the integer inequalities of the split (Appendix A) and of the first passes.
4. `Review.Views.coupling`: the coalition view of a concrete sequence of pad passes
   depends only on the coalition's initial strings, up to a bijection of the coin tape.
-/

namespace Review

theorem xor4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem and_rc (a b c : Bool) : ((a && b) && c) = ((a && c) && b) := by
  cases a <;> cases b <;> cases c <;> rfl

namespace Layer

/-- XOR of `F` over all Boolean lists of length `n`. -/
def sumAll : Nat → (List Bool → Bool) → Bool
  | 0, F => F []
  | n+1, F => sumAll n (fun t => F (false :: t)) ^^ sumAll n (fun t => F (true :: t))

/-- XOR of `f` over all subsets of `T` (lists below `T` coordinatewise). -/
def subSum : List Bool → (List Bool → Bool) → Bool
  | [], f => f []
  | false :: t, f => subSum t (fun s => f (false :: s))
  | true :: t, f => subSum t (fun s => f (false :: s)) ^^ subSum t (fun s => f (true :: s))

/-- XOR of `f` over all supersets of `B` (lists above `B` coordinatewise). -/
def superSum : List Bool → (List Bool → Bool) → Bool
  | [], f => f []
  | true :: t, f => superSum t (fun s => f (true :: s))
  | false :: t, f => superSum t (fun s => f (false :: s)) ^^ superSum t (fun s => f (true :: s))

/-- Hamming weight. -/
def wt : List Bool → Nat
  | [] => 0
  | true :: t => wt t + 1
  | false :: t => wt t

/-- Number of zero coordinates. -/
def zc : List Bool → Nat
  | [] => 0
  | true :: t => zc t
  | false :: t => zc t + 1

def neg : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: neg t

def zeros : Nat → List Bool
  | 0 => []
  | n+1 => false :: zeros n

def ones : Nat → List Bool
  | 0 => []
  | n+1 => true :: ones n

/-- `pascal φ n w` is the XOR of `φ (w + j)` over `j ≤ n` with multiplicity `C(n,j)`. -/
def pascal (φ : Nat → Bool) : Nat → Nat → Bool
  | 0, w => φ w
  | n+1, w => pascal φ n w ^^ pascal φ n (w+1)

theorem sumAll_congr {n : Nat} {F G : List Bool → Bool}
    (h : ∀ t, t.length = n → F t = G t) : sumAll n F = sumAll n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumAll]
    rw [ih (F := fun t => F (false :: t)) (G := fun t => G (false :: t))
          (fun t ht => h _ (by simp [ht])),
        ih (F := fun t => F (true :: t)) (G := fun t => G (true :: t))
          (fun t ht => h _ (by simp [ht]))]

theorem sumAll_xor (n : Nat) (F G : List Bool → Bool) :
    sumAll n (fun t => F t ^^ G t) = (sumAll n F ^^ sumAll n G) := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [sumAll]
    rw [ih (fun t => F (false :: t)) (fun t => G (false :: t)),
        ih (fun t => F (true :: t)) (fun t => G (true :: t))]
    exact xor4 _ _ _ _

theorem sumAll_and_xor (n : Nat) (X Y Z : List Bool → Bool) :
    sumAll n (fun t => X t && (Y t ^^ Z t)) =
      (sumAll n (fun t => X t && Y t) ^^ sumAll n (fun t => X t && Z t)) := by
  rw [← sumAll_xor]
  exact sumAll_congr (fun t _ => Bool.and_xor_distrib_left _ _ _)

theorem subSum_xor (t : List Bool) (f g : List Bool → Bool) :
    subSum t (fun s => f s ^^ g s) = (subSum t f ^^ subSum t g) := by
  induction t generalizing f g with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      simp only [subSum]
      exact ih _ _
    | true =>
      simp only [subSum]
      rw [ih (fun s => f (false :: s)) (fun s => g (false :: s)),
          ih (fun s => f (true :: s)) (fun s => g (true :: s))]
      exact xor4 _ _ _ _

/-- Boolean (Möbius) inversion over the field with two elements. -/
theorem inversion (u : List Bool) (f : List Bool → Bool) :
    subSum u (fun T => subSum T f) = f u := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | false =>
      simp only [subSum]
      exact ih _
    | true =>
      simp only [subSum]
      rw [subSum_xor u (fun s => subSum s (fun s' => f (false :: s')))
            (fun s => subSum s (fun s' => f (true :: s'))),
          ih (fun s' => f (false :: s')), ih (fun s' => f (true :: s'))]
      exact xor_cancel _ _

theorem subSum_ones (n : Nat) (f : List Bool → Bool) : subSum (ones n) f = sumAll n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [ones, subSum, sumAll]
    rw [ih, ih]

theorem subSum_zeros (n : Nat) (f : List Bool → Bool) : subSum (zeros n) f = f (zeros n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [zeros, subSum]
    exact ih _

/-- Double counting: sum over pairs B ⊆ A in either order. -/
theorem exchange (n : Nat) (χ q : List Bool → Bool) :
    sumAll n (fun A => χ A && subSum A q) = sumAll n (fun B => q B && superSum B χ) := by
  induction n generalizing χ q with
  | zero => exact Bool.and_comm _ _
  | succ n ih =>
    simp only [sumAll, subSum, superSum]
    rw [sumAll_and_xor n (fun t => χ (true :: t)) (fun t => subSum t (fun s => q (false :: s)))
          (fun t => subSum t (fun s => q (true :: s))),
        sumAll_and_xor n (fun t => q (false :: t)) (fun t => superSum t (fun s => χ (false :: s)))
          (fun t => superSum t (fun s => χ (true :: s))),
        ih (fun t => χ (false :: t)) (fun s => q (false :: s)),
        ih (fun t => χ (true :: t)) (fun s => q (false :: s)),
        ih (fun t => χ (true :: t)) (fun s => q (true :: s))]
    exact (Bool.xor_assoc _ _ _).symm

theorem neg_neg (x : List Bool) : neg (neg x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [neg, ih]

theorem wt_neg (x : List Bool) : wt (neg x) = zc x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [neg, wt, zc, ih]

theorem zc_neg (x : List Bool) : zc (neg x) = wt x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [neg, wt, zc, ih]

theorem wt_add_zc (x : List Bool) : wt x + zc x = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [wt, zc] <;> omega

theorem neg_ones (n : Nat) : neg (ones n) = zeros n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ones, zeros, neg, ih]

theorem wt_zeros (n : Nat) : wt (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, wt, ih]

theorem sumAll_neg (n : Nat) (F : List Bool → Bool) :
    sumAll n (fun t => F (neg t)) = sumAll n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [sumAll, neg, Bool.not_false, Bool.not_true]
    rw [ih (fun t => F (true :: t)), ih (fun t => F (false :: t))]
    exact Bool.xor_comm _ _

theorem pascal_shift (φ : Nat → Bool) (n w : Nat) :
    pascal (fun x => φ (x + 1)) n w = pascal φ n (w + 1) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [pascal]
    rw [ih, ih]

/-- A sum over supersets of a function of the weight depends only on the two counts. -/
theorem superSum_sym (φ : Nat → Bool) (S : List Bool) :
    superSum S (fun z => φ (wt z)) = pascal φ (zc S) (wt S) := by
  induction S generalizing φ with
  | nil => rfl
  | cons b S ih =>
    cases b with
    | true =>
      simp only [superSum, wt, zc]
      rw [ih (fun x => φ (x + 1)), pascal_shift]
    | false =>
      simp only [superSum, wt, zc, pascal]
      rw [ih φ, ih (fun x => φ (x + 1)), pascal_shift]

/-- Translating a polynomial of degree below `d` by the all-ones point keeps its degree
below `d`. `c` is the coefficient function and `subSum A (fun x => subSum (neg x) c)`
is the coefficient at `A` of the translate. -/
theorem translate_degree (A : List Bool) (c : List Bool → Bool) (d : Nat)
    (hc : ∀ S, S.length = A.length → d ≤ wt S → c S = false) (hA : d ≤ wt A) :
    subSum A (fun x => subSum (neg x) c) = false := by
  induction A generalizing c d with
  | nil => exact hc [] rfl hA
  | cons b A ih =>
    cases b with
    | false =>
      simp only [subSum, neg, Bool.not_false]
      rw [subSum_xor A (fun s => subSum (neg s) (fun s' => c (false :: s')))
            (fun s => subSum (neg s) (fun s' => c (true :: s'))),
          ih (fun s' => c (false :: s')) d
            (fun S hl hw => hc (false :: S) (by simp [hl]) hw) hA,
          ih (fun s' => c (true :: s')) d
            (fun S hl hw => hc (true :: S) (by simp [hl]) (Nat.le_succ_of_le hw)) hA]
      rfl
    | true =>
      have hA' : d ≤ wt A + 1 := hA
      have h1 : subSum A (fun s => subSum (neg s) (fun s' => c (true :: s'))) = false :=
        ih (fun s' => c (true :: s')) (d - 1)
          (fun S hl hw => hc (true :: S) (by simp [hl])
            (by show d ≤ wt S + 1; omega)) (by omega)
      simp only [subSum, neg, Bool.not_false, Bool.not_true]
      rw [subSum_xor A (fun s => subSum (neg s) (fun s' => c (false :: s')))
            (fun s => subSum (neg s) (fun s' => c (true :: s'))), h1]
      simp

/-- The part of a coefficient function in degrees below `d`, and the rest. -/
def low (d : Nat) (c : List Bool → Bool) : List Bool → Bool :=
  fun S => decide (wt S < d) && c S

def high (d : Nat) (c : List Bool → Bool) : List Bool → Bool :=
  fun S => decide (d ≤ wt S) && c S

theorem low_split (d : Nat) (c : List Bool → Bool) (z : List Bool) :
    subSum z (low d c) = (subSum z c ^^ subSum z (high d c)) := by
  have e : low d c = fun s => c s ^^ high d c s := by
    funext s
    unfold low high
    by_cases h : wt s < d
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  rw [e, subSum_xor]

/-- Weight of a point with `ℓ` ones among `n` bits: the paper's `a_ℓ`. -/
def aw (n d ℓ : Nat) : Bool := pascal (fun w => decide (w < d)) ℓ (n - ℓ)

/-- Weight of a coefficient of degree `ℓ`: the paper's `b_ℓ`, zero below degree `d`. -/
def bw (n d ℓ : Nat) : Bool := decide (d ≤ ℓ) && pascal (aw n d) (n - ℓ) ℓ

/-- Equation (A.2). For a multilinear polynomial on `n` bits with coefficient function `c`
(its value at `z` is `subSum z c`) and any `d ≥ 1`, the constant term is a combination of
the values with weights `a` depending only on the Hamming weight, plus a combination of
the coefficients of degree at least `d` with weights `b` depending only on the degree. -/
theorem layers (n d : Nat) (hd : 0 < d) (c : List Bool → Bool) :
    c (zeros n) =
      (sumAll n (fun z => aw n d (wt z) && subSum z c) ^^
       sumAll n (fun S => bw n d (wt S) && c S)) := by
  have stepA : c (zeros n) = subSum (zeros n) (low d c) := by
    rw [subSum_zeros]
    unfold low
    simp [wt_zeros, hd]
  have stepB : subSum (zeros n) (low d c) =
      sumAll n (fun A => decide (wt A < d) &&
        subSum A (fun x => subSum (neg x) (low d c))) :=
    calc subSum (zeros n) (low d c)
        = subSum (neg (ones n)) (low d c) := by rw [neg_ones]
      _ = subSum (ones n) (fun T => subSum T (fun x => subSum (neg x) (low d c))) :=
          (inversion (ones n) (fun x => subSum (neg x) (low d c))).symm
      _ = sumAll n (fun T => subSum T (fun x => subSum (neg x) (low d c))) := subSum_ones n _
      _ = sumAll n (fun A => decide (wt A < d) &&
            subSum A (fun x => subSum (neg x) (low d c))) := by
          apply sumAll_congr
          intro T _
          by_cases h : wt T < d
          · simp [h]
          · have hz := translate_degree T (low d c) d
              (fun S _ hS => by unfold low; simp [Nat.not_lt.mpr hS]) (Nat.le_of_not_lt h)
            rw [hz]
            simp
  have stepC := exchange n (fun A => decide (wt A < d))
    (fun x => subSum (neg x) (low d c))
  have stepD : sumAll n (fun B => (fun x => subSum (neg x) (low d c)) B &&
        superSum B (fun A => decide (wt A < d))) =
      sumAll n (fun z => aw n d (wt z) && subSum z (low d c)) := by
    rw [← sumAll_neg n (fun B => (fun x => subSum (neg x) (low d c)) B &&
        superSum B (fun A => decide (wt A < d)))]
    apply sumAll_congr
    intro z hz
    have hs : superSum (neg z) (fun A => decide (wt A < d)) =
        pascal (fun w => decide (w < d)) (zc (neg z)) (wt (neg z)) :=
      superSum_sym (fun w => decide (w < d)) (neg z)
    have hzc : zc z = n - wt z := by
      have := wt_add_zc z
      omega
    show (subSum (neg (neg z)) (low d c) && superSum (neg z) (fun A => decide (wt A < d))) =
      (aw n d (wt z) && subSum z (low d c))
    rw [hs, neg_neg, zc_neg, wt_neg, hzc]
    exact Bool.and_comm _ _
  have stepE : sumAll n (fun z => aw n d (wt z) && subSum z (low d c)) =
      (sumAll n (fun z => aw n d (wt z) && subSum z c) ^^
       sumAll n (fun z => aw n d (wt z) && subSum z (high d c))) := by
    rw [← sumAll_and_xor]
    exact sumAll_congr (fun z _ => by rw [low_split])
  have stepF : sumAll n (fun z => aw n d (wt z) && subSum z (high d c)) =
      sumAll n (fun S => bw n d (wt S) && c S) := by
    rw [exchange n (fun z => aw n d (wt z)) (high d c)]
    apply sumAll_congr
    intro S hS
    have hs : superSum S (fun z => aw n d (wt z)) = pascal (aw n d) (zc S) (wt S) :=
      superSum_sym (aw n d) S
    have hzc : zc S = n - wt S := by
      have := wt_add_zc S
      omega
    rw [hs, hzc]
    unfold high bw
    exact and_rc _ _ _
  rw [stepA, stepB, stepC, stepD, stepE, stepF]

theorem pascal_false (φ : Nat → Bool) (n w : Nat) (h : ∀ x, w ≤ x → φ x = false) :
    pascal φ n w = false := by
  induction n generalizing w with
  | zero => exact h w (Nat.le_refl w)
  | succ n ih =>
    simp only [pascal]
    rw [ih w h, ih (w + 1) (fun x hx => h x (by omega))]
    rfl

/-- The points that carry weight have at most `d - 1` zero coordinates. With `n = u + d - 1`
this is the range `ℓ ≥ u` printed in (A.2). -/
theorem aw_range (n d ℓ : Nat) (h : d ≤ n - ℓ) : aw n d ℓ = false := by
  unfold aw
  exact pascal_false _ _ _ (fun x hx => by simp; omega)

/-- Only coefficients of degree at least `d` appear. -/
theorem bw_range (n d ℓ : Nat) (h : ℓ < d) : bw n d ℓ = false := by
  unfold bw
  simp [Nat.not_le.mpr h]

/-! ### The Pascal recursion equals the binomial sums printed in the paper -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def odd (m : Nat) : Bool := decide (m % 2 = 1)

/-- XOR of `g j` over `j < m`. -/
def xorRange (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | m+1 => xorRange g m ^^ g m

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      show choose n k + choose n (k+1) = 0
      rw [ih k (by omega), ih (k+1) (by omega)]

theorem odd_add (a b : Nat) : odd (a + b) = (odd a ^^ odd b) := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem xorRange_xor (f g : Nat → Bool) (m : Nat) :
    xorRange (fun j => f j ^^ g j) m = (xorRange f m ^^ xorRange g m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange]
    rw [ih]
    exact xor4 _ _ _ _

theorem xorRange_congr {f g : Nat → Bool} (m : Nat) (h : ∀ j, j < m → f j = g j) :
    xorRange f m = xorRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange]
    rw [ih (fun j hj => h j (by omega)), h m (by omega)]

theorem xorRange_front (g : Nat → Bool) (m : Nat) :
    xorRange g (m+1) = (g 0 ^^ xorRange (fun j => g (j+1)) m) := by
  induction m with
  | zero => simp [xorRange]
  | succ m ih =>
    have e : xorRange g (m+1+1) = (xorRange g (m+1) ^^ g (m+1)) := rfl
    have e' : xorRange (fun j => g (j+1)) (m+1) =
        (xorRange (fun j => g (j+1)) m ^^ g (m+1)) := rfl
    rw [e, ih, e']
    exact Bool.xor_assoc _ _ _

/-- `pascal φ n w` is the sum over `j ≤ n` of `C(n,j) φ(w+j)` modulo two. -/
theorem pascal_binomial (φ : Nat → Bool) (n w : Nat) :
    pascal φ n w = xorRange (fun j => odd (choose n j) && φ (w + j)) (n + 1) := by
  induction n generalizing w with
  | zero => simp [pascal, xorRange, choose, odd]
  | succ n ih =>
    have e1 : pascal φ n w =
        (φ w ^^ xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) n) := by
      rw [ih w, xorRange_front]
      simp [choose_zero_right, odd]
    have e3 : xorRange (fun j => odd (choose (n+1) (j+1)) && φ (w + (j+1))) (n+1) =
        (xorRange (fun j => odd (choose n j) && φ (w + 1 + j)) (n+1) ^^
         xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) (n+1)) := by
      rw [← xorRange_xor]
      apply xorRange_congr
      intro j _
      show (odd (choose n j + choose n (j+1)) && φ (w + (j+1))) =
        ((odd (choose n j) && φ (w + 1 + j)) ^^ (odd (choose n (j+1)) && φ (w + (j+1))))
      rw [odd_add, Bool.and_xor_distrib_right, show w + 1 + j = w + (j+1) by omega]
    have e4 : xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) (n+1) =
        xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) n := by
      simp [xorRange, choose_gt n (n+1) (Nat.lt_succ_self n), odd]
    have e2 : xorRange (fun j => odd (choose (n+1) j) && φ (w + j)) (n + 1 + 1) =
        (φ w ^^ (pascal φ n (w+1) ^^
          xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) n)) := by
      rw [xorRange_front, e3, e4, ← ih (w+1)]
      simp [choose_zero_right, odd]
    simp only [pascal]
    rw [e1, e2]
    generalize φ w = x
    generalize pascal φ n (w+1) = y
    generalize xorRange (fun j => odd (choose n (j+1)) && φ (w + (j+1))) n = z
    cases x <;> cases y <;> cases z <;> rfl

/-- The paper's formula `a_ℓ = Σ_{q ≤ d-1-(r-ℓ)} C(ℓ,q) mod 2`. -/
theorem aw_binomial (n d ℓ : Nat) :
    aw n d ℓ = xorRange (fun q => odd (choose ℓ q) && decide (n - ℓ + q < d)) (ℓ + 1) :=
  pascal_binomial _ _ _

/-- The paper's formula `b_ℓ = Σ_v a_v C(r-ℓ, v-ℓ) mod 2`, with `v = ℓ + j`. -/
theorem bw_binomial (n d ℓ : Nat) :
    bw n d ℓ = (decide (d ≤ ℓ) &&
      xorRange (fun j => odd (choose (n - ℓ) j) && aw n d (ℓ + j)) (n - ℓ + 1)) := by
  unfold bw
  rw [pascal_binomial]

#print axioms Review.Layer.layers
#print axioms Review.Layer.inversion
#print axioms Review.Layer.pascal_binomial
#print axioms Review.Layer.aw_range

end Layer

/-! ## 2. Digit weights (Lemma 3.1 and Appendix B.3) -/
namespace Digits

/-- Number of ones among the lowest `m` binary digits of `n`. -/
def wtBits : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, n => n % 2 + wtBits m (n / 2)

theorem wtBits_zero (m : Nat) : wtBits m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wtBits, ih]

/-- With `Q = 2^m - 1`, the weights of `N` and `Q - N` add to `m`. This is
`wt(Q - |ν|) = m - wt(|ν|)` in the proof of Lemma 3.1. -/
theorem complement (m N : Nat) (h : N < 2^m) :
    wtBits m (2^m - 1 - N) + wtBits m N = m := by
  induction m generalizing N with
  | zero => simp [wtBits]
  | succ m ih =>
    have hP : 2^(m+1) = 2 * 2^m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : N / 2 < 2^m := by omega
    have h1 : (2^(m+1) - 1 - N) % 2 = 1 - N % 2 := by omega
    have h2 : (2^(m+1) - 1 - N) / 2 = 2^m - 1 - N / 2 := by omega
    simp only [wtBits]
    rw [h1, h2]
    have := ih (N/2) hq
    omega

/-- Degree bound of Lemma 3.1: a term whose exponent sum has weight at least `h`
is multiplied by a power of `ζ` of weight at most `m - h`. -/
theorem complement_le (m N h : Nat) (hN : N < 2^m) (hw : h ≤ wtBits m N) :
    wtBits m (2^m - 1 - N) ≤ m - h := by
  have := complement m N hN
  omega

/-- No carries between a low part below `2^l` and a multiple of `2^l`. -/
theorem low_high (l k a b : Nat) (h : a < 2^l) :
    wtBits (l + k) (a + 2^l * b) = wtBits l a + wtBits k b := by
  induction l generalizing a b with
  | zero =>
    have ha : a = 0 := by simpa using h
    subst ha
    simp [wtBits]
  | succ l ih =>
    have hP : 2^(l+1) * b = 2 * (2^l * b) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^l) 2, Nat.mul_assoc]
    have hlt : 2^(l+1) = 2 * 2^l := by rw [Nat.pow_succ, Nat.mul_comm]
    have e : l + 1 + k = (l + k) + 1 := by omega
    have h1 : (a + 2^(l+1) * b) % 2 = a % 2 := by omega
    have h2 : (a + 2^(l+1) * b) / 2 = a / 2 + 2^l * b := by omega
    rw [e]
    simp only [wtBits]
    rw [h1, h2, ih (a/2) b (by omega)]
    omega

/-- Gap of the row polynomial, Appendix B.3: a nonconstant term of a translated `M_B`
has at least `h` ones below digit `l`, and the high powers only add multiples of `2^l`. -/
theorem gap_low (l k v N h : Nat) (hv : v < 2^l) (hw : h ≤ wtBits l v) :
    h ≤ wtBits (l + k) (v + 2^l * N) := by
  rw [low_high l k v N hv]
  omega

/-- A pure high term `2^l N` has the weight of `N`. -/
theorem high_only (l k N : Nat) : wtBits (l + k) (2^l * N) = wtBits k N := by
  have := low_high l k 0 N (Nat.two_pow_pos l)
  simpa [wtBits_zero] using this

/-- The exponent sum of every term of the row polynomial stays below `Q = 2^m - 1`
with `m = l + m0 + c` and `d ≤ 2^c`. In the paper `l = 8h`, `m0 = 24h + 3⌈log d⌉`,
`c = ⌈log d⌉`. This is the inequality used for `ζ = 0` in Lemma 3.1. -/
theorem degree_fits (d c l m0 : Nat) (hd : d ≤ 2^c) (hm : 2 ≤ m0) :
    d * 2^(l + m0 - 1) + 2^l - 1 < 2^(l + m0 + c) - 1 := by
  have h1 : d * 2^(l + m0 - 1) ≤ 2^(l + m0 - 1 + c) := by
    have e : 2^c * 2^(l + m0 - 1) = 2^(l + m0 - 1 + c) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    exact e ▸ Nat.mul_le_mul_right _ hd
  have h2 : 2^l < 2^(l + m0 - 1 + c) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 2^(l + m0 + c) = 2 * 2^(l + m0 - 1 + c) := by
    have e : l + m0 + c = (l + m0 - 1 + c) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.mul_comm]
  have h4 : 0 < 2^l := Nat.two_pow_pos l
  omega

#print axioms Review.Digits.complement
#print axioms Review.Digits.low_high
#print axioms Review.Digits.degree_fits

end Digits

/-! ## 3. Integer inequalities -/
namespace Arith

/-- The parameters of a split in Appendix A.2, with `d = ⌈T/4⌉` and `a = ⌊T/8⌋`. -/
theorem split (U T d a U' u r : Nat) (hU : 2 ≤ U) (hT : T = U - 1)
    (hd : d = (T + 3) / 4) (ha : a = T / 8) (hU' : U' = U - d)
    (hu : u = d + a) (hr : r = u + d - 1) :
    1 ≤ d ∧ r + a ≤ U' ∧ r ≤ U ∧ 1 ≤ r ∧ a < U ∧ 4 * (U' - 1) ≤ 3 * T ∧
    (∀ ℓ, u ≤ ℓ → ℓ ≤ r → ℓ + a ≤ U' ∧ U - ℓ + a ≤ U') ∧
    (∀ s, d ≤ s → U - s ≤ U') := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun ℓ h1 h2 => by omega, fun s h => by omega⟩

/-- First passes, Section 5.2: with `h = ⌊s/4⌋` and at most `⌊s/2⌋` groups the length
`d + 2h - 2` of Lemma 2.2 fits in `s`, and one pass removes an eighth of the positions. -/
theorem firstPass (s : Nat) (hs : 8 ≤ s) :
    s / 2 + 2 * (s / 4) - 2 ≤ s ∧ 8 * (s - s / 4) ≤ 7 * s ∧ s ≤ 3 * (s / 2) := by
  refine ⟨by omega, by omega, by omega⟩

/-- Lemma 6.2: `S j = Σ_{k=1}^{j} 2^{j-k} (k+1)` satisfies `S j + j + 3 = 3 · 2^j`. -/
def treeCost : Nat → Nat
  | 0 => 0
  | j+1 => 2 * treeCost j + (j + 2)

theorem treeCost_closed (j : Nat) : treeCost j + j + 3 = 3 * 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hP : 2^(j+1) = 2 * 2^j := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [treeCost]
    omega

#print axioms Review.Arith.split

end Arith

/-! ## 4. Coalition views of concrete pad passes (Lemma 4.1)

Every server holds a list of bits. A `pad` step gives a fresh coin `b` to the old
endpoint and `b ^^ f (q old) (q inc)` to the incoming endpoint. A `loc` step appends a
function of a server's own query (the product tables of the first passes). The steps
and the functions are public. -/
namespace Views

abbrev State := Nat → List Bool

def upd (σ : State) (i : Nat) (v : List Bool) : State := fun k => if k = i then v else σ k

inductive Step where
  | pad (old inc : Nat) (f : List Bool → List Bool → Bool)
  | loc (i : Nat) (f : List Bool → Bool)

def locStep (σ : State) (i : Nat) (f : List Bool → Bool) : State :=
  upd σ i (σ i ++ [f (σ i)])

def padStep (σ : State) (i j : Nat) (f : List Bool → List Bool → Bool) (b : Bool) : State :=
  upd (upd σ i (σ i ++ [b])) j (upd σ i (σ i ++ [b]) j ++ [b ^^ f (σ i) (σ j)])

/-- The real execution on a coin tape. -/
def run : List Step → State → List Bool → State
  | [], σ, _ => σ
  | .loc i f :: l, σ, r => run l (locStep σ i f) r
  | .pad _ _ _ :: _, σ, [] => σ
  | .pad i j f :: l, σ, b :: r => run l (padStep σ i j f b) r

variable (C : Nat → Bool)

/-- The mask of a pad whose incoming endpoint alone is visible. -/
def shift (σ : State) (i j : Nat) (f : List Bool → List Bool → Bool) : Bool :=
  !C i && C j && f (σ i) (σ j)

def translate : List Step → State → List Bool → List Bool
  | [], _, r => r
  | .loc i f :: l, σ, r => translate l (locStep σ i f) r
  | .pad _ _ _ :: _, _, [] => []
  | .pad i j f :: l, σ, b :: r =>
      (b ^^ shift C σ i j f) :: translate l (padStep σ i j f b) r

def untranslate : List Step → State → List Bool → List Bool
  | [], _, r => r
  | .loc i f :: l, σ, r => untranslate l (locStep σ i f) r
  | .pad _ _ _ :: _, _, [] => []
  | .pad i j f :: l, σ, c :: r =>
      (c ^^ shift C σ i j f) ::
        untranslate l (padStep σ i j f (c ^^ shift C σ i j f)) r

def simLoc (τ : State) (i : Nat) (f : List Bool → Bool) : State :=
  if C i then locStep τ i f else τ

def simPad (τ : State) (i j : Nat) (f : List Bool → List Bool → Bool) (c : Bool) : State :=
  if C i then (if C j then padStep τ i j f c else upd τ i (τ i ++ [c]))
  else (if C j then upd τ j (τ j ++ [c]) else τ)

/-- The simulator. It reads and writes visible servers only. -/
def sim : List Step → State → List Bool → State
  | [], τ, _ => τ
  | .loc i f :: l, τ, r => sim l (simLoc C τ i f) r
  | .pad _ _ _ :: _, τ, [] => τ
  | .pad i j f :: l, τ, c :: r => sim l (simPad C τ i j f c) r

def Agree (σ τ : State) : Prop := ∀ k, C k = true → σ k = τ k

theorem agree_loc (σ τ : State) (h : Agree C σ τ) (i : Nat) (f : List Bool → Bool) :
    Agree C (locStep σ i f) (simLoc C τ i f) := by
  intro k hk
  have hk' := h k hk
  unfold simLoc locStep upd
  by_cases hki : k = i
  · subst hki
    simp [hk, hk']
  · cases hC : C i <;> simp [hki, hk']

theorem agree_pad (σ τ : State) (h : Agree C σ τ) (i j : Nat)
    (f : List Bool → List Bool → Bool) (b : Bool) :
    Agree C (padStep σ i j f b) (simPad C τ i j f (b ^^ shift C σ i j f)) := by
  intro k hk
  have hk' := h k hk
  cases hi : C i <;> cases hj : C j
  · have hki : k ≠ i := by
      intro e; rw [e, hi] at hk; exact Bool.false_ne_true hk
    have hkj : k ≠ j := by
      intro e; rw [e, hj] at hk; exact Bool.false_ne_true hk
    simp [simPad, padStep, upd, hi, hj, hki, hkj, hk']
  · have hki : k ≠ i := by
      intro e; rw [e, hi] at hk; exact Bool.false_ne_true hk
    by_cases hkj : k = j
    · subst hkj
      simp [simPad, padStep, upd, shift, hi, hj, hki, hk']
    · simp [simPad, padStep, upd, hi, hj, hki, hkj, hk']
  · have hkj : k ≠ j := by
      intro e; rw [e, hj] at hk; exact Bool.false_ne_true hk
    by_cases hki : k = i
    · subst hki
      simp [simPad, padStep, upd, shift, hi, hj, hkj, hk']
    · simp [simPad, padStep, upd, hi, hj, hki, hkj, hk']
  · have hσi := h i hi
    have hσj := h j hj
    by_cases hkj : k = j <;> by_cases hki : k = i <;>
      simp [simPad, padStep, upd, shift, hi, hj, hki, hkj, hk', hσi, hσj]

/-- The visible queries after the real execution equal the simulator's output on the
translated tape, for any simulator start that agrees with the real start on the coalition. -/
theorem view_eq (l : List Step) (σ τ : State) (r : List Bool) (h : Agree C σ τ) :
    Agree C (run l σ r) (sim C l τ (translate C l σ r)) := by
  induction l generalizing σ τ r with
  | nil => exact h
  | cons s l ih =>
    cases s with
    | loc i f =>
      simp only [run, sim, translate]
      exact ih _ _ r (agree_loc C σ τ h i f)
    | pad i j f =>
      cases r with
      | nil => exact h
      | cons b r =>
        simp only [run, sim, translate]
        exact ih _ _ r (agree_pad C σ τ h i j f b)

theorem xor_xor (b s : Bool) : ((b ^^ s) ^^ s) = b := by
  cases b <;> cases s <;> rfl

theorem untranslate_translate (l : List Step) (σ : State) (r : List Bool) :
    untranslate C l σ (translate C l σ r) = r := by
  induction l generalizing σ r with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | loc i f => simp only [translate, untranslate, ih]
    | pad i j f =>
      cases r with
      | nil => rfl
      | cons b r => simp only [translate, untranslate, xor_xor, ih]

theorem translate_untranslate (l : List Step) (σ : State) (r : List Bool) :
    translate C l σ (untranslate C l σ r) = r := by
  induction l generalizing σ r with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | loc i f => simp only [translate, untranslate, ih]
    | pad i j f =>
      cases r with
      | nil => rfl
      | cons b r => simp only [translate, untranslate, xor_xor, ih]

theorem length_translate (l : List Step) (σ : State) (r : List Bool) :
    (translate C l σ r).length = r.length := by
  induction l generalizing σ r with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | loc i f => simp only [translate, ih]
    | pad i j f =>
      cases r with
      | nil => rfl
      | cons b r => simp only [translate, List.length_cons, ih]

theorem length_untranslate (l : List Step) (σ : State) (r : List Bool) :
    (untranslate C l σ r).length = r.length := by
  induction l generalizing σ r with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | loc i f => simp only [untranslate, ih]
    | pad i j f =>
      cases r with
      | nil => rfl
      | cons b r => simp only [untranslate, List.length_cons, ih]

def Bijective {X : Type} (f : X → X) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y

/-- Lemma 4.1 in coupling form. If two global start states agree on the coalition, there
is a bijection of the coin tapes of every length under which the coalition's final
queries are equal. With uniform coins the two views therefore have the same distribution. -/
theorem coupling (l : List Step) (σ σ' : State) (h : Agree C σ σ') (n : Nat) :
    ∃ Φ : {r : List Bool // r.length = n} → {r : List Bool // r.length = n},
      Bijective Φ ∧ ∀ r k, C k = true → run l σ r.val k = run l σ' (Φ r).val k := by
  have h' : Agree C σ' σ := fun k hk => (h k hk).symm
  refine ⟨fun r => ⟨untranslate C l σ' (translate C l σ r.val),
      (length_untranslate C l σ' _).trans ((length_translate C l σ _).trans r.property)⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro x y eq
    have e := congrArg (fun z : {r : List Bool // r.length = n} =>
      untranslate C l σ (translate C l σ' z.val)) eq
    simp only [translate_untranslate, untranslate_translate] at e
    exact Subtype.ext e
  · intro y
    refine ⟨⟨untranslate C l σ (translate C l σ' y.val),
      (length_untranslate C l σ _).trans ((length_translate C l σ' _).trans y.property)⟩, ?_⟩
    apply Subtype.ext
    simp only [translate_untranslate, untranslate_translate]
  · intro r k hk
    have e1 := view_eq C l σ σ r.val (fun _ _ => rfl) k hk
    have e2 := view_eq C l σ' σ (untranslate C l σ' (translate C l σ r.val)) h' k hk
    rw [translate_untranslate] at e2
    exact e1.trans e2.symm

#print axioms Review.Views.view_eq
#print axioms Review.Views.coupling

end Views

#print axioms Review.Layer.aw_binomial
#print axioms Review.Layer.bw_binomial
#print axioms Review.Layer.bw_range
#print axioms Review.Layer.exchange
#print axioms Review.Layer.translate_degree
#print axioms Review.Layer.superSum_sym
#print axioms Review.Digits.complement_le
#print axioms Review.Digits.gap_low
#print axioms Review.Digits.high_only
#print axioms Review.Arith.firstPass
#print axioms Review.Arith.treeCost_closed

end Review
