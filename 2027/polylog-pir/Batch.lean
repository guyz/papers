import Std

/- Multiplication by Laurent polynomials over the binary field.
   The list for a factor gives its nonzero degrees. Repetitions
   are also allowed and count modulo two. -/
namespace Batch

def parity (f : Int → Bool) : List Int → Bool
  | [] => false
  | x :: xs => xor (f x) (parity f xs)

theorem parity_congr {f g : Int → Bool} {xs : List Int}
    (h : ∀ x ∈ xs, f x = g x) : parity f xs = parity g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity, parity, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem parity_false (f : Int → Bool) (xs : List Int)
    (h : ∀ x ∈ xs, f x = false) : parity f xs = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem parity_zero (xs : List Int) (b : Bool) :
    parity (fun x => (x == 0) && b) xs =
      (parity (fun x => x == 0) xs && b) := by
  cases b
  · simp [parity_false]
  · simp

def coeff (H : Int → Bool) : List (List Int) → Int → Bool
  | [], c => H c
  | f :: fs, c => parity (fun x => coeff H fs (c-x)) f

def constants : List (List Int) → Bool
  | [] => true
  | f :: fs => parity (fun x => x == 0) f && constants fs

def gap (R T M : Int) (fs : List (List Int)) : Prop :=
  ∀ f ∈ fs, ∀ x ∈ f, -R ≤ x ∧ (x < -T ∨ x = 0 ∨ M ≤ x)

def radius (R : Int) (fs : List (List Int)) : Int := fs.length * R

theorem step (R : Int) (f : List Int) (fs : List (List Int)) :
    radius R (f :: fs) = radius R fs + R := by
  simp [radius, Int.add_mul]

theorem below (H : Int → Bool) (R T M : Int)
    (supp : ∀ i, H i = true → 0 ≤ i ∧ i ≤ T)
    (fs : List (List Int)) (h : gap R T M fs)
    (c : Int) (hc : c < -radius R fs) : coeff H fs c = false := by
  induction fs generalizing c with
  | nil =>
    simp [radius] at hc
    rw [coeff]
    cases hh : H c with
    | false => rfl
    | true => have := supp c hh; omega
  | cons f fs ih =>
    rw [step] at hc
    rw [coeff]
    apply parity_false
    intro x hx
    have := (h f (by simp) x hx).1
    exact ih (fun a ha => h a (by simp [ha])) (c-x) (by omega)

theorem between (H : Int → Bool) (R T M : Int)
    (hR : 0 ≤ R) (hT : 0 ≤ T)
    (supp : ∀ i, H i = true → 0 ≤ i ∧ i ≤ T)
    (fs : List (List Int)) (h : gap R T M fs)
    (c : Int) (hc : T < c) (upper : c + radius R fs < M) :
    coeff H fs c = false := by
  induction fs generalizing c with
  | nil =>
    rw [coeff]
    cases hh : H c with
    | false => rfl
    | true => have := supp c hh; omega
  | cons f fs ih =>
    rw [step] at upper
    rw [coeff]
    apply parity_false
    intro x hx
    have ht : gap R T M fs := fun a ha => h a (by simp [ha])
    obtain ⟨hlo, hx'⟩ := h f (by simp) x hx
    by_cases he : M ≤ x
    · exact below H R T M supp fs ht (c-x) (by omega)
    · exact ih ht (c-x) (by omega) (by omega)

theorem batchCoeff (H : Int → Bool) (R T M : Int)
    (hR : 0 ≤ R) (hT : 0 ≤ T)
    (supp : ∀ i, H i = true → 0 ≤ i ∧ i ≤ T)
    (fs : List (List Int)) (h : gap R T M fs)
    (large : T + radius R fs < M)
    (c : Int) (hc : 0 ≤ c ∧ c ≤ T) :
    coeff H fs c = (constants fs && H c) := by
  induction fs with
  | nil => simp [coeff, constants]
  | cons f fs ih =>
    rw [step] at large
    have ht : gap R T M fs := fun a ha => h a (by simp [ha])
    rw [coeff, constants, Bool.and_assoc, ← parity_zero]
    apply parity_congr
    intro x hx
    obtain ⟨hlo, hx'⟩ := h f (by simp) x hx
    by_cases hz : x = 0
    · subst x
      simpa using ih ht (by omega)
    · have hb : (x == 0) = false := by
        cases hv : (x == 0) with
        | false => rfl
        | true => exact False.elim (hz (beq_iff_eq.mp hv))
      rw [hb, Bool.false_and]
      by_cases he : M ≤ x
      · exact below H R T M supp fs ht (c-x) (by omega)
      · exact between H R T M hR hT supp fs ht (c-x) (by omega) (by omega)

#print axioms batchCoeff
end Batch
