module

public import Adaptive.Service

/-!
# Statistical replacement in a finite interactive context

Fix the state before a target starts and the outside tapes, including
coins for later sessions. The resulting script can still branch on all
replies, scheduling other activity and disclosures between them. A
projection of its record gives the complete outside observation. Only
the target tape remains uniform at this point.

Adjacent hybrids can use different decompositions of their randomness.
An opening of a hybrid specifies how the independent target and outside
draws give its actual random state and observation. It is an exact
statement about individual atoms, independent of any distinguishing test.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Composition
open Replay Protocol CRTActive.Ideal Circuit Finset

inductive Side
| real
| ideal

variable {lam m : ℕ} {W : Type}

/-- A deterministic interaction after the prefix and outside tapes are
fixed. The input, program, evidence and readout are all fixed before any
target tape is sampled. The evidence is used only for the proof. -/
structure Session (lam : ℕ) (W : Type) where
  γ : Type
  δ : Type
  Rest : Type
  Q : Type
  A : Type
  Y : Type
  [eqγ : DecidableEq γ]
  [eqδ : DecidableEq δ]
  [finγ : Fintype γ]
  [finδ : Fintype δ]
  [finRest : Fintype Rest]
  [hasRest : Nonempty Rest]
  d : Sizes δ
  t : ℕ
  D : ℕ
  s : ℕ
  N : ℕ
  g : ℕ
  p : ℕ
  program : Machine γ Rest Q A Y d t
  input : Wires
  readout : Experiment.joint d (Cmd d Q Y) (Reply A Y) t → W
  analysis : Analysis γ Rest d D s
  messages : (program.experiment input analysis).Messages t
  threshold : 2*t < d.n
  parties : 2 ≤ d.n
  depth : D ≤ N
  size : d.inputs + g ≤ N
  groups : Fintype.card γ ≤ g ⌈/⌉ (d.n-t)
  pads : Fintype.card δ ≤ Slots.padGroups (d.n-t) d.inputs g s
  security : s = lam + 2*d.n + 2*Nat.clog 2 (N+2) + 40
  primeSize : 2^s < p
  width : d.B = Nat.clog 2 p+s+d.n*Nat.clog 2 (d.n+1)

attribute [local instance] Session.eqγ Session.eqδ Session.finγ Session.finδ
  Session.finRest Session.hasRest

namespace Session
variable (c : Session lam W)

abbrev Tape := Space c.γ c.Rest c.d

def run : Side → c.Tape → W
| .real => c.readout ∘ c.program.real c.input
| .ideal => c.readout ∘ c.program.simulated c.input

/-- The single-session comparison gives the counting bound for this context. -/
theorem deterministic : System.TV lam (c.run .ideal) (c.run .real) :=
  Machine.comparison c.program c.input c.analysis c.messages c.threshold c.parties
    c.depth c.size c.groups c.pads c.security c.primeSize c.width c.readout

end Session

/-- A run in which the candidate session never starts uses the same
outside observation in both hybrids and consumes no fresh target coins. -/
inductive Target (lam : ℕ) (W : Type)
| skip (observation : W)
| start (session : Session lam W)

namespace Target

def Tape : Target lam W → Type
| .skip _ => Unit
| .start c => c.Tape

instance finite : (b : Target lam W) → Fintype b.Tape
| .skip _ => inferInstanceAs (Fintype Unit)
| .start c => inferInstanceAs (Fintype c.Tape)

instance inhabitedTape : (b : Target lam W) → Nonempty b.Tape
| .skip _ => ⟨()⟩
| .start c => inferInstanceAs (Nonempty c.Tape)

def run : (b : Target lam W) → Side → b.Tape → W
| .skip w, _ => fun _ => w
| .start c, side => c.run side

def started : Target lam W → ℝ
| .skip _ => 0
| .start _ => 1

theorem conditional (b : Target lam W) (test : W → Prop) [DecidablePred test] :
    |System.frequency (b.run .real) test - System.frequency (b.run .ideal) test| ≤
      b.started * (1 / (2:ℝ)^lam) := by
  cases b with
  | skip w => simp [Target.run, started]
  | start c =>
    rw [started, one_mul, abs_sub_comm]
    exact System.frequencyBound c.deterministic test

end Target

/-- Every outside tape may be weighted. The support and weights of the
remaining randomness can depend on the prefix. -/
structure Lottery where
  Sample : Type
  [finite : Fintype Sample]
  weight : Sample → ℝ
  nonnegative : ∀ a, 0 ≤ weight a
  normalized : ∑ a, weight a = 1

attribute [instance] Lottery.finite

namespace Lottery
variable (μ : Lottery)

def mean (f : μ.Sample → ℝ) : ℝ := ∑ a, μ.weight a * f a

theorem constant (x : ℝ) : μ.mean (fun _ => x) = x := by
  rw [mean, ← sum_mul, μ.normalized, one_mul]

theorem multiply (f : μ.Sample → ℝ) (x : ℝ) :
    μ.mean (fun a => f a * x) = μ.mean f * x := by
  simp only [mean, sum_mul, mul_assoc]

theorem monotone {f g : μ.Sample → ℝ} (h : ∀ a, f a ≤ g a) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nonnegative a)

theorem compare {f g error : μ.Sample → ℝ}
    (h : ∀ a, |f a - g a| ≤ error a) :
    |μ.mean f - μ.mean g| ≤ μ.mean error := by
  unfold mean
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  rw [← mul_sub, abs_mul, abs_of_nonneg (μ.nonnegative a)]
  exact mul_le_mul_of_nonneg_left (h a) (μ.nonnegative a)

end Lottery

/-- An adjacent replacement. The second lottery may depend on the
entire start prefix. It samples outside tapes, never the future realized
transcript, schedule or stopping time. -/
structure Replacement (lam : ℕ) (W : Type) where
  history : Lottery
  outside : history.Sample → Lottery
  target : (p : history.Sample) → (outside p).Sample → Target lam W

namespace Replacement
variable (r : Replacement lam W)

def probability (side : Side) (test : W → Prop) [DecidablePred test] : ℝ :=
  r.history.mean fun p => (r.outside p).mean fun u =>
    System.frequency ((r.target p u).run side) test

def startMass : ℝ :=
  r.history.mean fun p => (r.outside p).mean fun u => (r.target p u).started

theorem startMass_le : r.startMass ≤ 1 := by
  refine (r.history.monotone (g := fun _ => 1) ?_).trans_eq (r.history.constant _)
  intro p
  refine ((r.outside p).monotone (g := fun _ => 1) ?_).trans_eq ((r.outside p).constant _)
  intro u
  cases r.target p u <;> simp [Target.started]

/-- Only contexts in which the target actually starts incur error. -/
theorem context (test : W → Prop) [DecidablePred test] :
    |r.probability .real test - r.probability .ideal test| ≤
      r.startMass * (1 / (2:ℝ)^lam) := by
  unfold probability startMass
  rw [← Lottery.multiply]
  apply Lottery.compare
  intro p
  rw [← Lottery.multiply]
  exact Lottery.compare _ fun u => (r.target p u).conditional test

/-- The joint random state. The type of the inner tape can depend on
both outer choices, including the number of parties and circuit size. -/
abbrev Atom := (p : r.history.Sample) × (u : (r.outside p).Sample) × (r.target p u).Tape

def weight (z : r.Atom) : ℝ :=
  r.history.weight z.1 * ((r.outside z.1).weight z.2.1 *
    (1 / (Fintype.card (r.target z.1 z.2.1).Tape : ℝ)))

def observe (side : Side) (z : r.Atom) : W :=
  (r.target z.1 z.2.1).run side z.2.2

theorem weight_nonneg (z : r.Atom) : 0 ≤ r.weight z :=
  mul_nonneg (r.history.nonnegative _)
    (mul_nonneg ((r.outside z.1).nonnegative _) (by positivity))

theorem weight_sum : ∑ z : r.Atom, r.weight z = 1 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ r.history.normalized
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_sigma]
  refine Eq.trans (b := r.history.weight p * ∑ u, (r.outside p).weight u) ?_
    (by rw [(r.outside p).normalized, mul_one])
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have pos : 0 < (Fintype.card (r.target p u).Tape : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := (r.target p u).Tape))
  change (∑ _w : (r.target p u).Tape, r.history.weight p *
    ((r.outside p).weight u * (1 / (Fintype.card (r.target p u).Tape : ℝ)))) = _
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem uniform_sum {Ω : Type} [Fintype Ω] (f : Ω → W)
    (test : W → Prop) [DecidablePred test] :
    System.frequency f test =
      ∑ w, (1 / (Fintype.card Ω : ℝ)) * (if test (f w) then 1 else 0) := by
  rw [← mul_sum, sum_boole, System.frequency]
  ring

theorem expand (side : Side) (test : W → Prop) [DecidablePred test] :
    r.probability side test =
      ∑ z : r.Atom, r.weight z * (if test (r.observe side z) then 1 else 0) := by
  simp only [probability, Lottery.mean, uniform_sum, Atom, Fintype.sum_sigma,
    weight, observe, mul_sum, mul_assoc]
  rfl

end Replacement

/-- A hybrid as a possibly nonuniform distribution over finite random
states. Its observation may contain the entire external trace. -/
structure Hybrid (W : Type) where
  coins : Lottery
  observation : coins.Sample → W

def Hybrid.probability (h : Hybrid W) (test : W → Prop) [DecidablePred test] : ℝ :=
  h.coins.mean fun a => if test (h.observation a) then 1 else 0

open scoped Classical in
/-- Realizing the random states of a hybrid by first sampling the outside
and then sampling the target. Unused random choices may be forgotten,
so a fiber may contain more than one atom. -/
structure Factorization (r : Replacement lam W) (side : Side) (h : Hybrid W) where
  realize : r.Atom → h.coins.Sample
  weight : ∀ a, (∑ z with realize z = a, r.weight z) = h.coins.weight a
  observation : ∀ z, h.observation (realize z) = r.observe side z

namespace Factorization
variable {r : Replacement lam W} {side : Side} {h : Hybrid W}

/-- In the common case using a permutation of independent tapes,
the fiber obligations reduce to individual weight equalities. -/
def ofEquiv (e : r.Atom ≃ h.coins.Sample)
    (weights : ∀ z, r.weight z = h.coins.weight (e z))
    (observation : ∀ z, h.observation (e z) = r.observe side z) :
    Factorization r side h := by
  classical
  refine ⟨e, ?_, observation⟩
  intro a
  have eq (z : r.Atom) : e z = a ↔ z = e.symm a := e.eq_symm_apply.symm
  have fiber : (univ.filter fun z => e z = a) = {e.symm a} := by
    ext z
    simp [eq]
  rw [fiber, sum_singleton, weights, e.apply_symm_apply]

theorem probability (f : Factorization r side h) (test : W → Prop) [DecidablePred test] :
    h.probability test = r.probability side test := by
  classical
  rw [Hybrid.probability, Lottery.mean, r.expand, ← Finset.sum_fiberwise univ f.realize]
  apply sum_congr rfl
  intro a _
  rw [← f.weight a, sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [← (mem_filter.mp hz).2, f.observation]

end Factorization

/-- Adjacent hybrids share a prefix law, the conditional outside laws,
the same session parameters and input on each branch, and a common
readout. Their global random states need not have the same type. -/
structure Chain (lam m : ℕ) (W : Type) where
  world : Fin (m+1) → Hybrid W
  replace : Fin m → Replacement lam W
  real : ∀ i, Factorization (replace i) .real (world i.castSucc)
  ideal : ∀ i, Factorization (replace i) .ideal (world i.succ)

namespace Chain
variable (h : Chain lam m W)

theorem adjacent (i : Fin m) (test : W → Prop) [DecidablePred test] :
    |(h.world i.castSucc).probability test - (h.world i.succ).probability test| ≤
      (h.replace i).startMass * (1 / (2:ℝ)^lam) := by
  rw [(h.real i).probability, (h.ideal i).probability]
  exact (h.replace i).context test

private theorem telescope (f : Fin (m+1) → ℝ) (b : Fin m → ℝ)
    (step : ∀ i, |f i.castSucc - f i.succ| ≤ b i) :
    |f 0 - f (Fin.last m)| ≤ ∑ i, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    apply (abs_sub_le _ (f (Fin.succ 0)) _).trans
    refine add_le_add (step 0) ?_
    exact ih (fun i => f i.succ) (fun i => b i.succ) (fun i => step i.succ)

/-- The mass of branches that never start a session contributes zero. -/
theorem byStarts (test : W → Prop) [DecidablePred test] :
    |(h.world 0).probability test - (h.world (Fin.last m)).probability test| ≤
      (∑ i, (h.replace i).startMass) * (1 / (2:ℝ)^lam) := by
  rw [sum_mul]
  exact telescope (fun j => (h.world j).probability test) _ fun i => h.adjacent i test

/-- Statistical distance for m successive replacements. All security
bounds originate from the message evidence of the started sessions. -/
theorem composition (test : W → Prop) [DecidablePred test] :
    |(h.world 0).probability test - (h.world (Fin.last m)).probability test| ≤
      (m:ℝ) * (1 / (2:ℝ)^lam) := by
  apply (h.byStarts test).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (sum_le_sum (fun i _ => (h.replace i).startMass_le)).trans_eq (by simp)

end Chain

section Independent

/-- A finite uniform law. Excluding an empty support ensures that the
normalization is a probability distribution. -/
def Lottery.uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Lottery where
  Sample := Ω
  weight _ := 1 / (Fintype.card Ω : ℝ)
  nonnegative _ := by positivity
  normalized := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    field_simp

/-- Reorder a uniform tape to expose an outside part and an independent
fresh part. Neither part is assumed uniform after seeing any replies. -/
theorem splitFrequency {Ω I U : Type} [Fintype Ω] [Fintype I] [Nonempty I] [Fintype U]
    (e : Ω ≃ I × U) (f : Ω → W) (test : W → Prop) [DecidablePred test] :
    System.frequency f test = (Lottery.uniform I).mean fun i =>
      System.frequency (fun u : U => f (e.symm (i,u))) test := by
  rw [Replacement.uniform_sum, ← e.symm.sum_comp, Fintype.sum_prod_type,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  simp only [Lottery.mean, Lottery.uniform, Replacement.uniform_sum, mul_sum, one_div,
    mul_inv, mul_assoc]
  rfl

/-- An allocated random tape is a fresh target tape with possibly unused
padding. Its interpretation may depend on the other sessions. -/
structure Allocation (lam : ℕ) (W Ω : Type) where
  target : Target lam W
  unused : Type
  [finite : Fintype unused]
  [nonempty : Nonempty unused]
  split : Ω ≃ unused × target.Tape

attribute [local instance] Allocation.finite Allocation.nonempty

namespace Allocation
variable {Ω : Type}

/-- In a skipped session the entire allocation remains unused. -/
def skipped [Fintype Ω] [Nonempty Ω] (w : W) : Allocation lam W Ω where
  target := .skip w
  unused := Ω
  split := (Equiv.prodPUnit _).symm

/-- No padding is necessary when the target tape already occupies
the entire slot. -/
def full (s : Session lam W) : Allocation lam W s.Tape where
  target := .start s
  unused := Unit
  split := (Equiv.punitProd _).symm

def run (a : Allocation lam W Ω) (side : Side) (w : Ω) : W :=
  a.target.run side (a.split w).2

theorem frequency [Fintype Ω] (a : Allocation lam W Ω) (side : Side)
    (test : W → Prop) [DecidablePred test] :
    System.frequency (a.run side) test = System.frequency (a.target.run side) test := by
  rw [splitFrequency a.split]
  simp only [run, Equiv.apply_symm_apply, Lottery.constant]

theorem bound [Fintype Ω] (a : Allocation lam W Ω)
    (test : W → Prop) [DecidablePred test] :
    |System.frequency (a.run .real) test - System.frequency (a.run .ideal) test| ≤
      1 / (2:ℝ)^lam := by
  rw [a.frequency, a.frequency]
  apply (a.target.conditional test).trans
  have h : a.target.started ≤ 1 := by cases a.target <;> simp [Target.started]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(2:ℝ)^lam)).trans_eq (one_mul _)

end Allocation

/-- In the comparison at index i, earlier sessions have been replaced.
The assignment of the target session itself is the only varying bit. -/
def profile (i : Fin m) (selected : Side) (j : Fin m) : Side :=
  if j = i then selected else if j.val < i.val then .ideal else .real

/-- A direct product model with one independent tape per possible start.
The deterministic outside state includes the environment and adversary
tapes. The two executions at a given index must implement the same
interaction with the selected target. This condition is pointwise
on tapes and includes no probability estimates. -/
structure Concurrent (lam m : ℕ) (W : Type) where
  external : Lottery
  slot : Fin m → Type
  [finite : ∀ i, Fintype (slot i)]
  [nonempty : ∀ i, Nonempty (slot i)]
  execute : (Fin m → Side) → external.Sample → ((j : Fin m) → slot j) → W
  isolate : (i : Fin m) → external.Sample →
    ((j : {j // j ≠ i}) → slot j.val) → Allocation lam W (slot i)
  response : ∀ i side c w, execute (profile i side) c w =
    (isolate i c (fun j => w j.val)).run side (w i)

attribute [local instance] Concurrent.finite Concurrent.nonempty

namespace Concurrent
variable (h : Concurrent lam m W)

/-- Average over actual full executions, using the joint product count. -/
def probability (mode : Fin m → Side) (test : W → Prop) [DecidablePred test] : ℝ :=
  h.external.mean fun c => System.frequency (h.execute mode c) test

/-- Only tape projection and the deterministic response equation are
needed to recover the correct conditional distribution. In particular
no independence from a realized start time or transcript is required. -/
theorem isolateFrequency (i : Fin m) (side : Side) (c : h.external.Sample)
    (test : W → Prop) [DecidablePred test] :
    System.frequency (h.execute (profile i side) c) test =
      (Lottery.uniform ((j : {j // j ≠ i}) → h.slot j.val)).mean fun outside =>
        System.frequency ((h.isolate i c outside).run side) test := by
  let e := (Equiv.piSplitAt i h.slot).trans (Equiv.prodComm _ _)
  rw [splitFrequency e]
  apply congrArg (Lottery.mean _)
  funext outside
  apply congrArg (fun f => System.frequency f test)
  funext u
  rw [h.response]
  change (h.isolate i c (e (e.symm (outside,u))).1).run side (e (e.symm (outside,u))).2 = _
  rw [e.apply_symm_apply]

theorem adjacent (i : Fin m) (test : W → Prop) [DecidablePred test] :
    |h.probability (profile i .real) test - h.probability (profile i .ideal) test| ≤
      1 / (2:ℝ)^lam := by
  unfold probability
  refine (h.external.compare (error := fun _ => 1 / (2:ℝ)^lam) ?_).trans_eq
    (h.external.constant _)
  intro c
  rw [h.isolateFrequency, h.isolateFrequency]
  let rest := Lottery.uniform ((j : {j // j ≠ i}) → h.slot j.val)
  refine (rest.compare (error := fun _ => 1 / (2:ℝ)^lam) ?_).trans_eq (rest.constant _)
  exact fun z => (h.isolate i c z).bound test

def sequence (k : Fin (m+1)) (j : Fin m) : Side :=
  if j.val < k.val then .ideal else .real

theorem sequence_real (i : Fin m) : sequence i.castSucc = profile i .real := by
  funext j
  by_cases h : j = i
  · simp [sequence, profile, h]
  · simp [sequence, profile, h]

theorem sequence_ideal (i : Fin m) : sequence i.succ = profile i .ideal := by
  funext j
  by_cases h : j = i
  · simp [sequence, profile, h]
  have ne : j.val ≠ i.val := fun eq => h (Fin.ext eq)
  have e : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp [sequence, profile, h, e]

/-- The all-real and all-ideal profiles are close for every test.
All random-state factorization facts used here follow from the product
of independent allocations and the bijections discarding their padding. -/
theorem composition (test : W → Prop) [DecidablePred test] :
    |h.probability (fun _ => .real) test - h.probability (fun _ => .ideal) test| ≤
      (m:ℝ) * (1 / (2:ℝ)^lam) := by
  have step (i : Fin m) :
      |h.probability (sequence i.castSucc) test - h.probability (sequence i.succ) test| ≤
        1 / (2:ℝ)^lam := by
    rw [sequence_real, sequence_ideal]
    exact h.adjacent i test
  have th := Chain.telescope (fun k => h.probability (sequence k) test)
    (fun _ => 1 / (2:ℝ)^lam) step
  have first : sequence (0 : Fin (m+1)) = fun _ => .real := by
    funext i
    simp [sequence]
  have last : sequence (Fin.last m) = fun _ => .ideal := by
    funext i
    simp [sequence, i.isLt]
  rw [first, last, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at th
  exact th

end Concurrent
end Independent
end CRTActive.Composition
