module
public import Strong23.Gradient
public import Strong23.Dealer
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! A lower bound over an arbitrary sharing field, using the two systems of equations. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {P S V F Ω H Q J : Type} [Fintype P] [Fintype S] [Fintype V]
  [DecidableEq V] [Field F] [Field J] [Fintype H] [DecidableEq Q]
  {I : P → Type} [∀ p, Fintype (I p)] {g : Graph H V} {root : V}

/-- One copy of the policy, restricted to the erasures used in the proof. -/
structure Copy (g : Graph H V) (root : V) (J Q P S F Ω : Type)
    [Field J] [DecidableEq Q] (I : P → Type) [Field F] [Fintype P] [Fintype S]
    [∀ p, Fintype (I p)] where
  U : P → Input H Q → Prop
  V' : P → Input H Q → Prop
  W : P → Diagonal H Q → Prop
  vertex : P → V
  bad : ∀ p x y z, U p x → V' p y → W p z →
    equation (g.incidence J (vertex p)) x y z ≠ Graph.unitAt J (vertex p) root
  dealer : Dealer P S (Input H Q) (Input H Q) (Diagonal H Q) F Ω I U V' W

variable [Fintype Q] [DecidableEq H] [DecidableEq S] {t : ℕ}

theorem fromCopy {K : Type} [Field K] [DecidableEq J] [Fintype J]
    (A : Copy g root J Q P S F Ω I) (r : Ω) (cg : g.Cuts t)
    (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t+1)) (hq : card Q + 1 = 2^160)
    (hj : card J ≤ 3) (ι : F →+* K) (c : Phase J K) :
    2^(38*t-122) * card S ≤ ∑ p, card (I p) := by
  let v := fun p => g.incidence J (A.vertex p)
  have hc := cg.covariance hj c root
  refine exponentialGap (A.dealer.samples ι r) c.mask (g.coeff c t root)
    (cg.base c root (by omega)) (fun p => interior t (v p))
    (fun p => c.violation t (v p) _ _ (hc (A.vertex p)) _
      (fun x y z h => A.bad p x y z h.1 h.2.1 h.2.2)) t ht hh hq hj ?_
  intro p a h _
  apply cutCover _ h
  rw [show v p = g.incidence J (A.vertex p) from rfl, Graph.degree]
  exact cg.cubic _

theorem primeCopy {n : ℕ} [Fact n.Prime]
    (A : Copy g root (ZMod n) Q P S F Ω I) (r : Ω) (cg : g.Cuts t)
    (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t+1)) (hq : card Q + 1 = 2^160)
    (hn : n ≤ 3) (hF : (n : F) ≠ 0)
    (signs : ∀ a : ZMod n, a ≠ 0 → a = 1 ∨ a = -1) :
    2^(38*t-122) * card S ≤ ∑ p, card (I p) := by
  let b : ℕ+ := ⟨n, (Fact.out : n.Prime).pos⟩
  let w : AddChar.PrimitiveAddChar (ZMod n) F := AddChar.primitiveZModChar b F hF
  let c : Phase (ZMod n) (CyclotomicField w.n.val F) :=
    ⟨w.char, w.char.map_zero_eq_one, w.char.map_add_eq_mul,
      fun x hx he => hx ((w.prim.zmod_char_eq_one_iff n x).mp he), signs⟩
  exact fromCopy A r cg ht hh hq (by rwa [ZMod.card]) (algebraMap F _) c

/-- No restriction on the characteristic of the sharing field or on the packing length. -/
theorem separation (A₂ : Copy g root (ZMod 2) Q P S F Ω I)
    (A₃ : Copy g root (ZMod 3) Q P S F Ω I) (r : Ω) (cg : g.Cuts t)
    (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t+1)) (hq : card Q + 1 = 2^160) :
    2^(38*t-122) * card S ≤ ∑ p, card (I p) := by
  by_cases h : (2 : F) = 0
  · have h3 : ((3 : ℕ) : F) ≠ 0 := by
      rw [show ((3 : ℕ) : F) = (2 : F) + 1 by ring, h, zero_add]
      exact one_ne_zero
    exact primeCopy A₃ r cg ht hh hq (by decide) h3 (by decide)
  · exact primeCopy A₂ r cg ht hh hq (by decide) (by simpa using h) (by decide)
end Strong23
