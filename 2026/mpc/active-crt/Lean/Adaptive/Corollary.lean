module
public import Adaptive.ParametersUC
public import Adaptive.PrimeSupply
public import Adaptive.Traffic

/-!
# The field length, adaptive security and communication for one construction

The public data here supply an ordinary arithmetic circuit, a prime field
and the numerical hypotheses of the arbitrary-depth corollary. The CRT
primes and their width are chosen by the construction.
-/
@[expose] public section
noncomputable section

namespace CRTActive.Hybrid.Wire.Source
open Network Population CRTActive.Composition

structure Instance (level : ℕ) where
  circuit : PrimeSupply.Request level
  p : ℕ
  prime : p.Prime
  k : ℕ
  d : ℕ
  security : level ≤ circuit.n
  poly : circuit.N+2 ≤ (circuit.n+1)^k
  bits : (24+2*k)*circuit.n*Nat.clog 2 (circuit.n+1) ≤ Nat.clog 2 p
  output : 1 ≤ circuit.output.length
  ratio : circuit.inputs+circuit.n*circuit.output.length ≤ d*circuit.gates.length

namespace Instance
variable {level : ℕ} (a : Instance level)

def build : Program level :=
  a.circuit.atThreshold a.p a.prime a.security a.poly a.bits

/-- An upper bound on all reserved slots along each interaction, including
aborted executions. Environment requests are outside the protocol traffic. -/
def Linear : Prop :=
  ∀ (V : Type) (x : Circuit.Wires) (w : a.build.design.describe.paddedTape)
    (d : Traffic.DriverWithCoins a.build.design.protocol level V),
    a.circuit.ε * (a.build.allocated x w d : ℝ) ≤
      48880*(1+2*(a.d:ℝ))*a.circuit.gates.length*Nat.clog 2 a.p

theorem linear : a.Linear := by
  intro V x w d
  apply le_trans _ (a.circuit.linear a.p a.prime a.security a.poly a.bits a.output a.ratio)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.build.realTraffic x w d).1)
    a.circuit.positive.le

end Instance

variable {k n : ℕ} {W : Type} {level : Fin k → ℕ}
  (publicData : ∀ j, Instance (level j))

def programs (j : Fin k) := (publicData j).build

/-- Every test of the concurrent execution and every individual real
session use exactly the same menu. The sum charges successful starts
with their respective exponents under the adjacent prefix laws. -/
theorem adaptiveLinearUC (names : Names (Varying.entries (programs publicData)) n)
    (ρ : Lottery) (env : ρ.Sample → Outside (Varying.entries (programs publicData))
      n (Varying.Responses (programs publicData)) W)
    (limit : ℕ) (test : W → Prop) [DecidablePred test] :
    (|Varying.probability (programs publicData) names ρ env limit .real test -
      Varying.probability (programs publicData) names ρ env limit .ideal test| ≤
        ∑ i, Varying.expected (programs publicData) names ρ env limit i) ∧
      (∀ j, (publicData j).Linear) :=
  ⟨Varying.statisticalUC (programs publicData) names ρ env limit test,
    fun j => (publicData j).linear⟩

end CRTActive.Hybrid.Wire.Source
