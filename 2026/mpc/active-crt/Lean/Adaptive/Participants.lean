module
public import Adaptive.Specialize

/-!
# Separate adversary and environment

The environment registers inputs directly. Its other port exchanges
arbitrary messages with a stateful adversary. Each adversarial activation
may choose a finite sequence of requests and branch on the replies.
The adversary can return control after any request, and the environment
can resume it after other inputs and public reads.

The simulator runs this same adversary against the fixed ideal relay.
Its state and its translation of requests are fixed independently of the
environment, which retains its own random tape and output test.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source.Participants
open Network Population CRTActive.Composition

def independent (μ ν : Lottery) : Lottery where
  Sample := μ.Sample × ν.Sample
  weight x := μ.weight x.1 * ν.weight x.2
  nonnegative x := mul_nonneg (μ.nonnegative _) (ν.nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ν.normalized,mul_one,μ.normalized]

variable {k n l : ℕ} {I O W : Type} (a : Fin k → Program l)

abbrev Report (n : ℕ) := Reply n (Answer (descriptions a))

/-- A request at the adversary port has no input-supply operation. -/
inductive Request (n : ℕ)
| ready (i : Fin n) (party : ℕ)
| start (i : Fin n)
| act (i : Fin n) (j : Fin k) (q : Ordinary (descriptions a j).γ)
| disclose (party : ℕ)

def forward : Request a n → Event (descriptions a) n
| .ready i p => .ready i p
| .start i => .start i
| .act i j q => .act i j q
| .disclose p => .disclose p

theorem noSupply (r : Request a n) (i : Fin n) (j : Fin k) (p : ℕ) (x : Circuit.Wires) :
    forward a r ≠ .supply i j p x := by cases r <;> simp [forward]

/-- Posting an honest input or reading a public decision does not
activate the adversary. Communication with it is a separate operation. -/
inductive Call (n : ℕ) (I : Type)
| enroll (i : Fin n) (j : Fin k)
| supply (i : Fin n) (j : Fin k) (party : ℕ) (x : Circuit.Wires)
| read (i : Fin n) (j : Fin k)
| send (msg : I)

abbrev Environment (n : ℕ) (I O W : Type) := Driver (Call (k := k) n I) (Report a n ⊕ O) W

/-- The adversary has private coins and private persistent memory. Its
only arguments at activation are its own state and the message sent to it. -/
structure Adversary (n : ℕ) (I O : Type) where
  coins : Lottery
  State : Type
  init : coins.Sample → State
  next : State → I → Driver (Request a n) (Report a n) (State × O)

def lift : Driver (Request a n) (Report a n) W →
    Outside (descriptions a) n (Answer (descriptions a)) W
| .stop w => .stop w
| .ask r f => .ask (forward a r) fun u => lift (f u)

def connect (A : Adversary a n I O) (u : A.coins.Sample) :
    Client (Event (descriptions a) n) (Report a n) A.State (Call (k := k) n I)
      (Report a n ⊕ O) where
  init := A.init u
  call s := fun
    | .enroll i j => .ask (.enroll i j) fun r => .stop (s,.inl r)
    | .supply i j p x => .ask (.supply i j p x) fun r => .stop (s,.inl r)
    | .read i j => .ask (.act i j .inspect) fun r => .stop (s,.inl r)
    | .send msg => (lift a (A.next s msg)).bind fun z => .stop (z.1,.inr z.2)

theorem privateInput (A : Adversary a n I O) (u : A.coins.Sample) (s : A.State)
    (i : Fin n) (j : Fin k) (p : ℕ) (x : Circuit.Wires) :
    (connect a A u).call s (.supply i j p x) =
      .ask (.supply i j p x) (fun r => .stop (s,.inl r)) := rfl

def join (A : Adversary a n I O) (μ : Lottery)
    (Z : μ.Sample → Environment a n I O W) (u : (independent A.coins μ).Sample) :
    Outside (descriptions a) n (Answer (descriptions a)) W :=
  let port := connect a A u.1
  port.compile (Z u.2) port.init

/-- The ideal system uses the same relay for every adversary and every
environment. Only the adversary's private control program is supplied
by the simulator. Its port cannot supply an input to an honest party. -/
structure Simulator (n : ℕ) (I O : Type) where
  controller : Adversary a n I O

def simulate (A : Adversary a n I O) : Simulator a n I O := ⟨A⟩

variable (names : Names (descriptions a) n) (limit : ℕ)

def realExperiment (A : Adversary a n I O) (μ : Lottery)
    (Z : μ.Sample → Environment a n I O W) (test : W → Prop) [DecidablePred test] :=
  Source.probability a names (independent A.coins μ) (join a A μ Z) limit .real test

def idealExperiment (S : Simulator a n I O) (μ : Lottery)
    (Z : μ.Sample → Environment a n I O W) (test : W → Prop) [DecidablePred test] :=
  Source.probability a names (independent S.controller.coins μ)
    (join a S.controller μ Z) limit .ideal test

/-- The same simulator works for all auxiliary inputs, output spaces,
environments, tests and public limits on starts. -/
theorem universal (A : Adversary a n I O) :
    ∃ S : Simulator a n I O, ∀ (names : Names (descriptions a) n) (limit : ℕ) (W : Type)
        (μ : Lottery) (Z : μ.Sample → Environment a n I O W)
        (test : W → Prop) [DecidablePred test],
      |realExperiment a names limit A μ Z test - idealExperiment a names limit S μ Z test| ≤
        (limit:ℝ) * (1 / (2:ℝ)^l) := by
  refine ⟨simulate a A, ?_⟩
  intro labels budget V μ Z test pred
  exact Source.statisticalUC a labels (independent A.coins μ) (join a A μ Z) budget test

end CRTActive.Hybrid.Wire.Source.Participants
