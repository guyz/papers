module
public import Adaptive.Program

/-! The sufficient prime length and the session error at source level. -/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source
open Protocol Parameters HybridCost Network Population CRTActive.Composition

/-- An explicit sufficient constant for polynomial circuit families. -/
theorem sufficient {p N n lam k : ℕ} (parties : 2 ≤ n) (security : lam ≤ n)
    (poly : N+2 ≤ (n+1)^k)
    (size : (24+2*k)*n*Nat.clog 2 (n+1) ≤ Nat.clog 2 p) :
    let s := lam + 2*n + 2*Nat.clog 2 (N+2) + 40
    2^s < p ∧ s + n*Nat.clog 2 (n+1) ≤ Nat.clog 2 p := by
  intro s
  let l := Nat.clog 2 (n+1)
  have ln : 0 < l := Nat.clog_pos (by decide) (by omega)
  have le : Nat.clog 2 (N+2) ≤ l*k :=
    Nat.clog_le_of_le_pow (poly.trans (by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) k))
  have a : n ≤ n*l := Nat.le_mul_of_pos_right _ ln
  have b : l*k ≤ (n*l)*k := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have cost : s + n*l ≤ Nat.clog 2 p := by
    apply le_trans _ size
    rw [show (24+2*k)*n*Nat.clog 2 (n+1) = 24*(n*l)+2*((n*l)*k) by unfold l; ring]
    unfold s
    omega
  exact ⟨Nat.pow_lt_of_lt_clog (by omega),cost⟩

namespace Program
variable {lam : ℕ} (a : Program lam)
def bits :=
  traffic a.n a.t a.inputs a.design.code.length a.output.length a.s lam (a.n*a.design.w)

theorem countOps : a.design.code.length = a.gates.length + a.output.length := by
  change (place a.ops a.room).length = _
  rw [count,ops,length]

theorem countOutputs :
    (a.design.code.filter Signals.Instruction.publish).length = a.output.length := by
  let x : Circuit.Wires := fun _ => 0
  have len (os : Signals.Code (Concrete.Key a.groups a.design.n a.design.t)) (y : Circuit.Wires) :
      (Signals.clear a.p y os).length = os.length := by
    induction os generalizing y with
    | nil => rfl
    | cons o os ih => rw [Signals.clear,List.length_cons,List.length_cons,ih]
  rw [← publishedLength a.design.code _ (len a.design.code x),a.evaluation]
  simp [result]

theorem accounting {κ : ℕ} (cap : a.c ≤ κ * Nat.clog 2 (a.n+1)) :
    a.ε * (a.bits:ℝ) ≤
      (94:ℝ)*(a.N+a.n+a.n*a.output.length : ℕ)*(257+(κ:ℝ))*a.design.B := by
  unfold bits
  rw [a.countOps]
  exact allOutputs (I := a.inputs) (G := a.gates.length) (o := a.output.length) (p := a.p)
    (s := a.s) (by have := a.parties; omega) a.positive a.threshold a.security
    (by unfold s; omega) (by unfold s; omega) cap


theorem linear {κ d k : ℕ} (cap : a.c ≤ κ * Nat.clog 2 (a.n+1)) (security : lam ≤ a.n)
    (poly : a.N+2 ≤ (a.n+1)^k) (size : (24+2*k)*a.n*Nat.clog 2 (a.n+1) ≤ Nat.clog 2 a.p)
    (output : 1 ≤ a.output.length) (io : a.inputs+a.n*a.output.length ≤ d*a.gates.length) :
    a.ε * (a.bits:ℝ) ≤ 94*(1+2*(d:ℝ))*(257+(κ:ℝ))*(1+(1:ℝ))*a.gates.length*Nat.clog 2 a.p := by
  unfold bits
  rw [a.countOps]
  have fits : a.s + a.n*Nat.clog 2 (a.n+1) ≤ 1 * Nat.clog 2 a.p := by
    rw [one_mul]
    exact (sufficient a.parties security poly size).2
  have eq : a.design.w = width a.ε a.n (budgetBits a.n a.p a.s) a.c := rfl
  rw [eq]
  simpa only [Nat.cast_one] using fieldUnits (s := a.s) (n := a.n)
    (by have := a.parties; omega) a.positive a.threshold output a.security
    (by unfold s; omega) (by unfold s; omega) cap fits io
end Program

variable {m k lam : ℕ} {W : Type} (menu : Fin k → Program lam)

theorem adaptiveStarts (names : Names (descriptions menu) m) (starts : ℕ)
    (ρ : Lottery) (env : ρ.Sample →
      Outside (descriptions menu) m (Answer (descriptions menu)) W)
    (test : W → Prop) [DecidablePred test] :
    |Allocation.probability (fun _ : Fin starts => .real) names ρ env test -
      Allocation.probability (fun _ : Fin starts => .ideal) names ρ env test| ≤
        (starts:ℝ) * (1 / (2:ℝ)^lam) :=
  Allocation.adaptiveStarts names starts ρ env test

end CRTActive.Hybrid.Wire.Source
