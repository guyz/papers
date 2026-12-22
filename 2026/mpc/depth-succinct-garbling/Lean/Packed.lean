import Std

/-! Deterministic algebra for packed evaluation.
We clear the scale q/p by writing E = p * phase - q * W.
Rounding is checked on arbitrary signed integer coefficients.
The product and key switch are identities in any commutative ring. -/
namespace Packed

def roundDiv (x q : Int) := (x + q / 2) / q

/-- The signed residual includes the positive half-way case. -/
theorem roundBound (x q : Int) (hq : 0 < q) :
    -q < 2 * (q * roundDiv x q - x) ∧
      2 * (q * roundDiv x q - x) ≤ q := by
  have h := (Int.ediv_eq_iff_of_pos hq).mp
    (show (x + q / 2) / q = roundDiv x q from rfl)
  rw [Int.mul_comm q]
  omega

/-- Exact recovery after changing to a canonical ciphertext representative.
The two strict inequalities are the coefficient form of |η| < q/(2p). -/
theorem decode (A W p q : Int) (hq : 0 < q)
    (lo : -q < 2 * (p * A - q * W)) (hi : 2 * (p * A - q * W) < q) :
    roundDiv (p * (A % q)) q % p = W % p := by
  have h : p * (A % q) - (W - p * (A / q)) * q = p * A - q * W := by
    rw [Int.emod_def]
    grind
  have k : roundDiv (p * (A % q)) q = W - p * (A / q) := by
    apply (Int.ediv_eq_iff_of_pos hq).mpr
    omega
  rw [k, Int.sub_mul_emod_self_left]

/-- Center a coefficient after reduction modulo the packing prime. -/
def center (x p : Int) : Int :=
  if x % p > p / 2 then x % p - p else x % p

theorem centerExact (x n p : Int) (size : 2*n < p) (lo : -n ≤ x) (hi : x ≤ n) :
    center x p = x := by
  unfold center
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]
    split <;> omega
  · have h : x % p = x + p := by
      have k := Int.add_mul_emod_self_left x p 1
      rw [Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)] at k
      exact k.symm
    rw [h]
    split <;> omega

/-- A coefficient of a negacyclic convolution of two bit planes is
a sum of signed products, one per possible first index. -/
theorem bitPlane {ι : Type} (indices : List ι) (sign x y : ι → Int)
    (hs : ∀ i, sign i = -1 ∨ sign i = 1)
    (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1)
    (p : Int) (h : 2 * (indices.length : Int) < p) :
    let c := (indices.map (fun i => sign i * x i * y i)).sum
    center c p = c := by
  have bound (js : List ι) :
      let c := (js.map (fun i => sign i * x i * y i)).sum
      (-(js.length : Int) ≤ c ∧ c ≤ js.length) := by
    induction js with
    | nil => simp
    | cons i rest ih =>
      have term : -1 ≤ sign i * x i * y i ∧ sign i * x i * y i ≤ 1 := by
        rcases hs i with a|a <;> rcases hx i with b|b <;>
          rcases hy i with c|c <;> simp [a, b, c]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
        Int.natCast_one]
      omega
  exact centerExact _ _ _ h (bound indices).1 (bound indices).2

/-- Reconstruct one canonical coefficient from its L binary digits. -/
theorem digits (x L : Nat) :
    ((List.range L).map (fun j => (x / 2^j % 2) * 2^j)).sum = x % 2^L := by
  have h (k : Nat) :
      ((List.range k).map (fun j => (x / 2^j % 2) * 2^j)).sum +
        2^k * (x / 2^k) = x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hdiv := Nat.mod_add_div (x / 2^k) 2
      have eq : x / 2 ^ k % 2 * 2 ^ k + 2 ^ k * 2 * (x / 2 ^ k / 2) =
          2^k * (x / 2^k) := by
        grind
      omega
  have e := Nat.mod_add_div x (2^L)
  have s := h L
  omega

section
variable {R : Type} [Lean.Grind.CommRing R]

private theorem residual {x y z : R} (h : x = y + z) : z = x - y := by grind

/-- Clear the denominators in the product invariant.
The eᵢ are the signed residuals q*rᵢ - p*fᵢ of three rounded coefficients.
The d term accounts for an added switch error and q*k for changing lifts. -/
theorem scaledProduct
    (p q s a₀ a₁ b₀ b₁ W V E F r₀ r₁ r₂ e₀ e₁ e₂ d k phase : R)
    (ha : p * (a₀ + a₁*s) = q*W + E)
    (hb : p * (b₀ + b₁*s) = q*V + F)
    (h₀ : q*r₀ = p*(a₀*b₀) + e₀)
    (h₁ : q*r₁ = p*(a₀*b₁ + a₁*b₀) + e₁)
    (h₂ : q*r₂ = p*(a₁*b₁) + e₂)
    (hphase : phase = r₀ + r₁*s + r₂*s^2 + d + q*k) :
    q * (p*phase - q*(W*V + p*k)) =
      q*(W*F + V*E) + E*F + p*(e₀ + e₁*s + e₂*s^2) + q*p*d := by
  rw [hphase, residual h₀, residual h₁, residual h₂, residual ha, residual hb]
  clear ha hb h₀ h₁ h₂ hphase
  grind

/-- Evaluate a linear form over a finite list of digit positions. -/
def dot {ι : Type} (js : List ι) (d y : ι → R) : R :=
  (js.map (fun j => d j * y j)).sum

/-- One source term v contributes a weighted pair under the target key t. -/
def first {ι : Type} (js : List ι) (d g a e : ι → R) (v t : R) : R :=
  dot js d (fun j => g j * v - a j * t + e j)

theorem switchRow {ι : Type} (js : List ι) (d g a e : ι → R) (v t : R) :
    first js d g a e v t + dot js d a * t = dot js d g * v + dot js d e := by
  unfold first dot
  induction js with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons j rest ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Switch a degree-two ciphertext to a fresh key. The input digit sums
may represent different lifts of the nonconstant coefficients. The
output pair may likewise be changed by arbitrary multiples of q. -/
theorem keySwitch {ι : Type} (js : List ι)
    (g d₁ d₂ a₁ a₂ e₁ e₂ : ι → R) (s t q r₀ r₁ r₂ m₁ m₂ k₀ k₁ : R)
    (digits₁ : dot js d₁ g = r₁ + q*m₁)
    (digits₂ : dot js d₂ g = r₂ + q*m₂) :
    let y₀ := r₀ + first js d₁ g a₁ e₁ s t + first js d₂ g a₂ e₂ (s^2) t + q*k₀
    let y₁ := dot js d₁ a₁ + dot js d₂ a₂ + q*k₁
    let err := dot js d₁ e₁ + dot js d₂ e₂
    let lift := m₁*s + m₂*s^2 + k₀ + k₁*t
    y₀ + y₁*t = r₀ + r₁*s + r₂*s^2 + err + q*lift := by
  dsimp only
  have h₁ := switchRow js d₁ g a₁ e₁ s t
  have h₂ := switchRow js d₂ g a₂ e₂ (s^2) t
  rw [digits₁] at h₁
  rw [digits₂] at h₂
  grind

/-- Properties used of the maximum coefficient norm in a rank N
negacyclic ring. The algebraic bounds below are conditional on these laws. -/
structure CoeffNorm (R : Type) [Lean.Grind.CommRing R] (N : Nat) where
  size : R → Nat
  zero : size 0 = 0
  add : ∀ x y, size (x + y) ≤ size x + size y
  mul : ∀ x y, size (x * y) ≤ N * size x * size y

variable {N : Nat} (ν : CoeffNorm R N)

private theorem addBound {x y : R} {X Y : Nat}
    (hx : ν.size x ≤ X) (hy : ν.size y ≤ Y) :
    ν.size (x + y) ≤ X + Y :=
  Nat.le_trans (ν.add x y) (Nat.add_le_add hx hy)

private theorem mulBound {x y : R} {X Y : Nat}
    (hx : ν.size x ≤ X) (hy : ν.size y ≤ Y) :
    ν.size (x * y) ≤ N * X * Y :=
  Nat.le_trans (ν.mul x y) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy)

private theorem scalarBound {s x : R} {S X : Nat}
    (hs : ∀ a, ν.size (s*a) = S * ν.size a) (hx : ν.size x ≤ X) :
    ν.size (s*x) ≤ S*X := by
  rw [hs]
  exact Nat.mul_le_mul_left _ hx

/-- Accumulated error for one complete row of binary digits. -/
theorem digitError {ι : Type} (js : List ι) (d e : ι → R) (B : Nat)
    (hd : ∀ j, ν.size (d j) ≤ 1) (he : ∀ j, ν.size (e j) ≤ B) :
    ν.size (dot js d e) ≤ js.length * (N*B) := by
  induction js with
  | nil => simp [dot, ν.zero]
  | cons j rest ih =>
    have term := mulBound ν (hd j) (he j)
    rw [Nat.mul_one] at term
    have step := addBound ν term ih
    simp only [dot, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at step ⊢
    omega

/-- The two switch rows in a product contribute at most 2*L*N*B. -/
theorem switchError {ι : Type} (js : List ι) (d₁ d₂ e₁ e₂ : ι → R) (B : Nat)
    (hd₁ : ∀ j, ν.size (d₁ j) ≤ 1) (he₁ : ∀ j, ν.size (e₁ j) ≤ B)
    (hd₂ : ∀ j, ν.size (d₂ j) ≤ 1) (he₂ : ∀ j, ν.size (e₂ j) ≤ B) :
    ν.size (dot js d₁ e₁ + dot js d₂ e₂) ≤ 2*js.length*N*B := by
  have step := addBound ν (digitError ν js d₁ e₁ B hd₁ he₁)
    (digitError ν js d₂ e₂ B hd₂ he₂)
  rw [show 2*js.length*N*B = js.length*(N*B) + js.length*(N*B) by grind]
  exact step

/-- The residual Z is p times the output phase error, as in scaledProduct.
Capital P and Q give the natural magnitudes of p and q. D bounds the
added switch error. Dividing the right side by P*Q gives the product
bound before the switch, plus D, when Q is positive and even and P > 0. -/
theorem productError (p q s W V E F e₀ e₁ e₂ d Z : R)
    (P Q K H B D : Nat)
    (hp : ∀ x, ν.size (p*x) = P * ν.size x)
    (hq : ∀ x, ν.size (q*x) = Q * ν.size x)
    (hW : ν.size W ≤ K) (hV : ν.size V ≤ K)
    (hE : ν.size E ≤ P*H) (hF : ν.size F ≤ P*H)
    (h₀ : ν.size e₀ ≤ Q/2) (h₁ : ν.size e₁ ≤ Q/2) (h₂ : ν.size e₂ ≤ Q/2)
    (hs : ν.size s ≤ B) (hd : ν.size d ≤ D)
    (phase : q*Z = q*(W*F + V*E) + E*F + p*(e₀ + e₁*s + e₂*s^2) + q*p*d) :
    Q * ν.size Z ≤ Q * (2*N*K*(P*H)) + N*(P*H)^2 +
      P * ((Q/2) * (1+N*B+N^2*B^2)) + Q*P*D := by
  have sq : ν.size (s^2) ≤ N*B*B := by
    rw [show s^2 = s*s by grind]
    exact mulBound ν hs hs
  have lin := scalarBound ν hq (addBound ν (mulBound ν hW hF) (mulBound ν hV hE))
  have quad := mulBound ν hE hF
  have rnd := scalarBound ν hp
    (addBound ν (addBound ν h₀ (mulBound ν h₁ hs)) (mulBound ν h₂ sq))
  have sw := scalarBound ν hq (scalarBound ν hp hd)
  have step := addBound ν (addBound ν (addBound ν lin quad) rnd) sw
  rw [← hq, phase, show q*p*d = q*(p*d) by grind]
  refine Nat.le_trans step (Nat.le_of_eq ?_)
  grind

end
end Packed
#print axioms Packed.roundBound
#print axioms Packed.decode
#print axioms Packed.centerExact
#print axioms Packed.bitPlane
#print axioms Packed.digits
#print axioms Packed.scaledProduct
#print axioms Packed.switchRow
#print axioms Packed.keySwitch
#print axioms Packed.digitError
#print axioms Packed.switchError
#print axioms Packed.productError
