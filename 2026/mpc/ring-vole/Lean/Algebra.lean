import Std

/- Deterministic identities common to the two constructions.
   This file makes no computational indistinguishability assumptions. -/
namespace Algebra

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- A list representation of sums over either the gadget or the node coordinates. -/
def total {ι : Type} (I : List ι) (term : ι → R) : R :=
  match I with
  | [] => 0
  | i :: rest => term i + total rest term

theorem sumCongr {ι : Type} (I : List ι) (f g : ι → R)
    (h : ∀ i, f i = g i) : total I f = total I g := by
  rw [funext h]

theorem sumLinear {ι : Type} (I : List ι) (f g : ι → R) (a b : R) :
    total I (fun i => a*f i + b*g i) = a * total I f + b * total I g := by
  induction I with
  | nil => simp only [total]; grind
  | cons i rest ih => simp only [total, ih]; grind

theorem sumDiff {ι : Type} (I : List ι) (f g : ι → R) :
    total I (fun i => f i - g i) = total I f - total I g := by
  induction I with
  | nil => simp only [total]; grind
  | cons i rest ih => simp only [total, ih]; grind

/-- A dot product can be evaluated in either order. -/
theorem sumSwap {ι κ : Type} (I : List ι) (K : List κ) (f : ι → κ → R) :
    total I (fun i => total K (f i)) =
    total K (fun k => total I (fun i => f i k)) := by
  induction I with
  | nil =>
    simp only [total]
    induction K with
    | nil => rfl
    | cons k rest ih => simp only [total]; grind
  | cons i rest ih =>
    simp only [total, ih]
    have eq := sumLinear K (f i) (fun k => total rest (fun j => f j k)) (1:R) 1
    have cong : ∀ k, (1:R) * f i k + 1 * total rest (fun j => f j k) =
        f i k + total rest (fun j => f j k) := by intro k; grind
    rw [sumCongr _ _ _ cong] at eq
    grind

theorem weightedDifference {ι : Type} (I : List ι) (S T u v e : ι → R) (s : R)
    (old : ∀ i, S i - T i = v i * s + e i) :
    total I (fun i => u i * S i) - total I (fun i => u i * T i) =
      total I (fun i => u i * v i) * s + total I (fun i => u i * e i) := by
  induction I with
  | nil => simp only [total]; grind
  | cons i rest ih => simp only [total]; have := old i; grind

/-- The entire unary reader, with arbitrary lists for inputs, digest coordinates and
    digit positions. The selector hypothesis specifies the desired output slot. -/
theorem read {ι κ δ : Type} (I : List ι) (K : List κ) (D : List δ)
    (s target output : R) (z sel err : ι → R) (g : δ → R)
    (b : ι → κ → R) (U F : κ → R) (d S T noise : κ → δ → R)
    (digit : ∀ a, total D (fun k => d a k * g k) = U a)
    (selector : total I (fun i => sel i * z i) = output)
    (old : ∀ a k, S a k - T a k =
      g k * (total I (fun i => b i a * z i) * s) + noise a k) :
    let H := fun a => total I (fun i => b i a * z i)
    let C := fun i => total K (fun a => (s*U a + F a) * b i a) + err i - sel i*target
    let transfer := fun (P : κ → δ → R) => total K (fun a => total D (fun k => d a k * P a k))
    transfer S - total I (fun i => C i * z i) - transfer T =
      output*target + (transfer noise - total K (fun a => F a * H a) -
        total I (fun i => err i * z i)) := by
  dsimp only
  let main := fun a i => (s*U a + F a)*b i a*z i
  have h₁ : total K (fun a => total D (fun k => d a k * S a k)) -
      total K (fun a => total D (fun k => d a k * T a k)) =
      total K (fun a => total I (main a)) -
      total K (fun a => F a * total I (fun i => b i a * z i)) +
      total K (fun a => total D (fun k => d a k * noise a k)) := by
    induction K with
    | nil => simp only [total]; grind
    | cons a rest ih =>
      have localRow := weightedDifference D (S a) (T a) (d a) g (noise a) _ (old a)
      rw [digit a] at localRow
      have m : total I (main a) = (s*U a + F a)* total I (fun i => b i a * z i) := by
        clear localRow ih old selector
        induction I with
        | nil => simp only [total]; grind
        | cons i tail hh => simp only [total]; dsimp only [main] at *; grind
      simp only [total]; grind
  have h₂ : total I (fun i =>
          (total K (fun a => (s*U a + F a) * b i a) + err i - sel i*target) * z i) =
      total K (fun a => total I (main a)) + total I (fun i => err i * z i) -
        output*target := by
    rw [sumSwap K I main, ← selector]
    clear h₁ old selector
    induction I with
    | nil => simp only [total]; grind
    | cons i tail ih =>
      have m : total K (fun a => main a i) =
          total K (fun a => (s*U a+F a)*b i a) * z i := by
        clear ih
        induction K with
        | nil => simp only [total]; grind
        | cons a rest hh => simp only [total]; dsimp only [main] at *; grind
      simp only [total]; grind
  grind

/-- Equality of the two publicly computed linear forms in the reader row hybrid. -/
theorem reprogram (v ξ g b e : R) :
    ξ * (g*b) + e + v*b = (v+ξ*g)*b + e := by grind


end


end Algebra
#print axioms Algebra.read
#print axioms Algebra.reprogram
