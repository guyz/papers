module
public import Adaptive.Signals

/-!
# From the circuit transcript to the field equations and outputs

Each instruction has the same pair of factors and output wire at every
phase. Its stage only determines which entries the transcript exposes.
This lets us check the list fixed before the challenge and then reason
about the release stage using the same field equations.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Signals
open Circuit Gates Checks

variable {K : Type} {p a : ℕ} {z c : Row K} {de : Diff K}
  {x x' x₀ : Wires} {v v' : K → Tape} {os : Code K} {y : List ℤ}
  {D D' : ℤ} {u : Phase K}

def cell (z c : Row K) (u : Phase K) (v : K → Tape) (o : Instruction K) : Cell :=
  ⟨⟨o.left, o.right, z o.key, c o.key, stage o.key u, terminalAt o.publish u⟩, v o.key⟩

theorem load_cons (o : Instruction K) :
    load (layout z c u (o :: os)) v = cell z c u v o :: load (layout z c (tail u) os) v :=
  rfl

def gate (z c : Row K) (v : K → Tape) (x : Wires) (o : Instruction K) : Gate :=
  ⟨(factors o x).x, (factors o x).y, output (z o.key) (v o.key),
   (v o.key).a, (v o.key).b, auxOutput (c o.key) (v o.key)⟩

theorem fixed_cons (o : Instruction K) :
    fixed z c v x (o :: os) = gate z c v x o :: fixed z c v (next z v o x) os :=
  rfl

/-- The gate data are independent of the phase, including any
correction values recorded for released wires. -/
theorem layoutFixed (u : Phase K) (os : Code K) :
    gateList x (load (layout z c u os) v) = fixed z c v x os := by
  induction os generalizing u x with
  | nil => rfl
  | cons o os ih =>
    change gate z c v x o :: gateList (next z v o x) (load (layout z c (tail u) os) v) =
      gate z c v x o :: fixed z c v (next z v o x) os
    rw [ih]

/-- Exactly the two phases after the preliminary check require its
congruences for replay. -/
def Phase.ready (p : ℕ) (z : Row K) (v : K → Tape) (x : Wires) (os : Code K) :
    Phase K → Prop
| .early | .coin _ => True
| .test a de | .release a de _ => prelim p de os (pending a z v x os)

theorem layoutAuthenticated (ready : u.ready p z v x os) :
    Circuit.authenticated p x (load (layout z c u os) v) := by
  induction os generalizing u x with
  | nil => trivial
  | cons o os ih =>
    rw [load_cons, Circuit.authenticated]
    refine ⟨?_, ih (u := tail u) (x := next z v o x) ?_⟩
    · cases u with
      | early | coin => trivial
      | test | release =>
        simp only [Phase.ready, pending, prelim] at ready
        exact ⟨ready.1, ready.2.1⟩
    · cases u with
      | early | coin => trivial
      | test | release =>
        simp only [Phase.ready, pending, prelim] at ready
        exact ready.2.2

theorem authenticatedEarly :
    Circuit.authenticated p x (load (layout z c .early os) v) :=
  layoutAuthenticated trivial

theorem authenticatedCoin :
    Circuit.authenticated p x (load (layout z c (.coin a) os) v) :=
  layoutAuthenticated trivial

theorem authenticatedTest (h : prelim p de os (pending a z v x os)) :
    Circuit.authenticated p x (load (layout z c (.test a de) os) v) :=
  layoutAuthenticated h

theorem authenticatedRelease (h : prelim p de os (pending a z v x os)) :
    Circuit.authenticated p x (load (layout z c (.release a de y) os) v) :=
  layoutAuthenticated h

theorem identityGate (o : Instruction K)
    (hd : (de o.key).1 ≡ sx a (factors o x) (v o.key) [ZMOD (p:ℤ)])
    (he : (de o.key).2 ≡ sy (factors o x) (v o.key) [ZMOD (p:ℤ)])
    (hz : (verification a (de o.key).1 (de o.key).2 (z o.key) (c o.key) (v o.key) :
      ZMod p) = 0) :
    IdentityAt p (gate z c v x o) a := by
  have d := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hd
  have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr he
  unfold sx at d
  unfold sy at e
  unfold verification check at hz
  push_cast at d e hz
  rw [d, e] at hz
  exact hz

/-- A successful residual and its two preliminary equations imply
the challenge identity on the original gates. -/
theorem identities (hp : prelim p de os (pending a z v x os))
    (hz : passed p (residuals de a z c v os)) :
    ∀ g ∈ fixed z c v x os, IdentityAt p g a := by
  induction os generalizing x with
  | nil => simp [fixed, layout, load, gateList]
  | cons o os ih =>
    rw [pending, prelim] at hp
    simp only [passed, residuals, List.map_cons, List.forall_mem_cons] at hz
    rw [fixed_cons, List.forall_mem_cons]
    exact ⟨identityGate o hp.1 hp.2.1 hz.1, ih hp.2.2 hz.2⟩

theorem layoutCorrect (u : Phase K)
    (good : ∀ g ∈ fixed z c v x os, (g.z : ZMod p) = (g.x : ZMod p) * (g.y : ZMod p)) :
    Circuit.correct p x (load (layout z c u os) v) := by
  apply Checks.circuitCorrect
  rw [layoutFixed]
  exact good

theorem correctRelease
    (good : ∀ g ∈ fixed z c v x os, (g.z : ZMod p) = (g.x : ZMod p) * (g.y : ZMod p)) :
    Circuit.correct p x (load (layout z c (.release a de y) os) v) :=
  layoutCorrect _ good

/-- A difference equal to zero in the field has zero correction for
every D. This case needs no modular inverse. -/
theorem signedZero (D : ℤ) {b e : ℤ} (h : b ≡ e [ZMOD (p:ℤ)]) :
    Masks.signedLift p D (b - e) = 0 := by
  have div : (p:ℤ) ∣ Int.gcdA D p * (b - e) := dvd_mul_of_dvd_right h.symm.dvd _
  unfold Masks.signedLift Masks.centered
  rw [Int.emod_eq_zero_of_dvd div]
  split
  · exact mul_zero _
  · have hp : (p:ℤ) = 0 := by omega
    rw [hp, sub_zero, mul_zero]

/-- Agreement of the input wires for a gate gives agreement of
its product with the clear evaluation. -/
theorem factorsAgree (o : Instruction K) (hx : agrees p x x₀) :
    product (factors o x) ≡ product (factors o x₀) [ZMOD (p:ℤ)] :=
  (readEq hx o.left).mul (readEq hx o.right)

/-- On the true assignment every output correction is exactly zero,
and the original output wires reduce to the requested answers. -/
theorem realOutputs (D : ℤ)
    (hc : Circuit.correct p x (load (layout z c (.release a de y) os) v))
    (hx : agrees p x x₀) (hy : y = clear p x₀ os) :
    returned p D y z v x os = Signals.actual z v os ∧
    (Signals.actual z v os).map (· % (p:ℤ)) = y := by
  induction os generalizing x x₀ y with
  | nil =>
    subst y
    exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rw [clear] at hy
    subst y
    rw [load_cons, Circuit.correct] at hc
    have wire : output (z o.key) (v o.key) ≡ product (factors o x) [ZMOD (p:ℤ)] := hc.1
    have direct := factorsAgree o hx
    let val := product (factors o x₀)
    have canon : val % (p:ℤ) ≡ val [ZMOD (p:ℤ)] := Int.emod_emod _ _
    have step := pushEq hx (wire.trans (direct.trans canon.symm))
    obtain ⟨tail₁,tail₂⟩ := ih (x := next z v o x) (x₀ := push (val % (p:ℤ)) x₀)
      (y := clear p (push (val % (p:ℤ)) x₀) os) hc.2 step rfl
    simp only [returned, Signals.actual, List.map_cons]
    refine ⟨congrArg₂ List.cons ?_ tail₁, congrArg₂ List.cons ?_ tail₂⟩
    · by_cases flag : o.publish = true
      · simp only [flag, ite_true, List.headD_cons]
        exact add_eq_left.mpr (signedZero D (canon.trans direct.symm))
      · simp [flag]
    · by_cases flag : o.publish = true
      · simp only [flag, ite_true]
        exact wire.trans direct
      · simp [flag]

theorem returnedActual
    (hc : Circuit.correct p x (load (layout z c (.release a de y) os) v))
    (hx : agrees p x x₀) (hy : y = clear p x₀ os) :
    returned p D y z v x os = Signals.actual z v os :=
  (realOutputs D hc hx hy).1

theorem returnedRealMod
    (hc : Circuit.correct p x (load (layout z c (.release a de y) os) v))
    (hx : agrees p x x₀) (hy : y = clear p x₀ os) :
    (returned p D y z v x os).map (· % (p:ℤ)) = y := by
  obtain ⟨eq, modEq⟩ := realOutputs D hc hx hy
  rw [eq, modEq]

theorem correctedWire {out prod : ℤ} (cop : IsCoprime (p:ℤ) D)
    (ok : out ≡ prod [ZMOD (p:ℤ)]) (val : ℤ) :
    (out + Masks.signedLift p D (val % (p:ℤ) - prod)) % (p:ℤ) = val % (p:ℤ) := by
  have h := ok.add (Masks.liftMod cop (val % (p:ℤ) - prod))
  rw [add_sub_cancel] at h
  exact Eq.trans h (Int.emod_emod _ _)

/-- In the simulated release the target outputs can come from an
unrelated ideal assignment. Coprimality lets the correction replace
the residue of each published wire. -/
theorem returnedIdealMod (cop : IsCoprime (p:ℤ) D)
    (hc : Circuit.correct p x (load (layout z c (.release a de y) os) v))
    (hy : y = clear p x₀ os) :
    (returned p D y z v x os).map (· % (p:ℤ)) = y := by
  induction os generalizing x x₀ y with
  | nil => subst y; rfl
  | cons o os ih =>
    rw [clear] at hy
    subst y
    rw [load_cons, Circuit.correct] at hc
    have wire : output (z o.key) (v o.key) ≡ product (factors o x) [ZMOD (p:ℤ)] := hc.1
    let x₁ := push (product (factors o x₀) % (p:ℤ)) x₀
    rw [returned, List.map_cons]
    refine congrArg₂ List.cons ?_
      (ih (x := next z v o x) (x₀ := x₁) (y := clear p x₁ os) hc.2 rfl)
    by_cases flag : o.publish = true
    · simp only [flag, ite_true, List.headD_cons]
      exact correctedWire cop wire _
    · simp [flag]

/-! ## Recovering the signals from the opening rows

A row starts with the auxiliary and main messages. After the challenge
the next two entries are the pending differences. A checked row adds
the residual. Published rows add the output at release. Reading zero
from a missing last column implements the unpublished output slots.
-/

def Phase.coinValue : Phase K → Option ℕ
| .early => none
| .coin a | .test a _ | .release a _ _ => some a

def Phase.checkData : Phase K → Option (ℕ × Diff K)
| .early | .coin _ => none
| .test a de | .release a de _ => some (a, de)

def entry (i : ℕ) (row : List ℤ) : ℤ := row[i]?.getD 0

def difference (row : List ℤ) : ℤ × ℤ := (entry 2 row, entry 3 row)

theorem projectAux :
    (openings p D x (load (layout z c u os) v)).map (entry 0) = aux v os := by
  induction os generalizing u x with
  | nil => rfl
  | cons o os ih =>
    rw [load_cons, openings, List.map_cons]
    exact congrArg (List.cons (auxMessage (v o.key))) (ih (x := next z v o x) (u := tail u))

theorem projectMain :
    (openings p D x (load (layout z c u os) v)).map (entry 1) = main z v x os := by
  induction os generalizing u x with
  | nil => rfl
  | cons o os ih =>
    have head : entry 1 (raw p D x (cell z c u v o)) =
        mainMessage (factors o x) (v o.key) := by cases u <;> rfl
    rw [load_cons, openings, List.map_cons, main]
    exact congrArg₂ List.cons head (ih (x := next z v o x) (u := tail u))

theorem projectPending (hu : u.coinValue = some a) :
    (openings p D x (load (layout z c u os) v)).map difference = pending a z v x os := by
  induction os generalizing u x with
  | nil => rfl
  | cons o os ih =>
    have ht : (tail u).coinValue = some a := by cases u <;> exact hu
    have head : difference (raw p D x (cell z c u v o)) =
        (sx a (factors o x) (v o.key), sy (factors o x) (v o.key)) := by
      cases u <;> cases hu <;> rfl
    rw [load_cons, openings, List.map_cons, pending]
    exact congrArg₂ List.cons head (ih (x := next z v o x) ht)

theorem projectResiduals (hu : u.checkData = some (a, de)) :
    (openings p D x (load (layout z c u os) v)).map (entry 4) = residuals de a z c v os := by
  induction os generalizing u x with
  | nil => rfl
  | cons o os ih =>
    have ht : (tail u).checkData = some (a, de) := by cases u <;> exact hu
    have head : entry 4 (raw p D x (cell z c u v o)) =
        verification a (de o.key).1 (de o.key).2 (z o.key) (c o.key) (v o.key) := by
      cases u <;> cases hu <;> rfl
    rw [load_cons, openings, List.map_cons]
    exact congrArg₂ List.cons head (ih (x := next z v o x) ht)

theorem projectReturned :
    (openings p D x (load (layout z c (.release a de y) os) v)).map (entry 5) =
      returned p D y z v x os := by
  induction os generalizing x y with
  | nil => rfl
  | cons o os ih =>
    have head : entry 5 (raw p D x (cell z c (.release a de y) v o)) =
        if o.publish then output (z o.key) (v o.key) +
          Masks.signedLift p D (y.headD 0 - product (factors o x)) else 0 := by
      cases o with
      | mk k left right publish => cases publish <;> rfl
    rw [load_cons, openings, List.map_cons, returned]
    exact congrArg₂ List.cons head (ih (x := next z v o x) (y := y.tail))

theorem auxEq (h : openings p D x (load (layout z c u os) v) =
    openings p D' x' (load (layout z c u os) v')) :
    aux v os = aux v' os := by
  simpa only [projectAux] using congrArg (List.map (entry 0)) h

theorem mainEq (h : openings p D x (load (layout z c u os) v) =
    openings p D' x' (load (layout z c u os) v')) :
    main z v x os = main z v' x' os := by
  simpa only [projectMain] using congrArg (List.map (entry 1)) h

theorem pendingEq (hu : u.coinValue = some a)
    (h : openings p D x (load (layout z c u os) v) =
      openings p D' x' (load (layout z c u os) v')) :
    pending a z v x os = pending a z v' x' os := by
  simpa only [projectPending hu] using congrArg (List.map difference) h

theorem residualsEq (hu : u.checkData = some (a, de))
    (h : openings p D x (load (layout z c u os) v) =
      openings p D' x' (load (layout z c u os) v')) :
    residuals de a z c v os = residuals de a z c v' os := by
  simpa only [projectResiduals hu] using congrArg (List.map (entry 4)) h

theorem returnedEq (h : openings p D x (load (layout z c (.release a de y) os) v) =
    openings p D' x' (load (layout z c (.release a de y) os) v')) :
    returned p D y z v x os = returned p D' y z v' x' os := by
  simpa only [projectReturned] using congrArg (List.map (entry 5)) h

end CRTActive.Signals
