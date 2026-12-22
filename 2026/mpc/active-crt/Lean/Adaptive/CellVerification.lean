module
public import Adaptive.Challenge
public import Adaptive.Layout

/-!
# From the two frozen zero tests to verified circuit cells

The preliminary and final invocations may have different honest rosters.
Each zero observation includes the actual batch and its received verdict.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Run
open Finset HybridCalls Circuit Gates

variable {q : ℕ → ℕ} {n h p : ℕ} {R L : ℤ} {pre final : Frozen n}

def CellSizes (R L : ℤ) (cs : List Cell) : Prop :=
  ∀ c ∈ cs, |c.tape.u| ≤ R * L^15 ∧ |c.tape.uAux| ≤ R * L^24 ∧
    |c.op.reply| ≤ L^4 ∧ |c.op.auxReply| ≤ L^4

def CellTests (pre final : Frozen n) (q : ℕ → ℕ) (p h a : ℕ) (x : Wires) :
    List Cell → Prop
  | [] => True
  | c::cs => (∃ d e, c.op.stage = .checked a d e ∧
      HybridCost.ZeroPassed pre q p h (sx a (args c.op x) c.tape - d) ∧
      HybridCost.ZeroPassed pre q p h (sy (args c.op x) c.tape - e) ∧
      HybridCost.ZeroPassed final q p h
        (verification a d e c.op.reply c.op.auxReply c.tape)) ∧
    CellTests pre final q p h a (extend c x) cs

theorem cellIdentity (valid : Checks.Valid q (range n)) (hr : 1 ≤ R) (hl : 4 ≤ L)
    (gp : R*L^128 < (Checks.modulus q pre.honest : ℤ))
    (gf : R*L^128 < (Checks.modulus q final.honest : ℤ))
    (a : ℕ) (x : Wires) (cs : List Cell) (hb : Circuit.bounded R L x cs)
    (sizes : CellSizes R L cs) (tests : CellTests pre final q p h a x cs) :
    Circuit.authenticated p x cs ∧ ∀ g ∈ Checks.gateList x cs, Checks.IdentityAt p g a := by
  induction cs generalizing x with
  | nil => simp [Circuit.authenticated,Checks.gateList]
  | cons c cs ih =>
    rw [Circuit.bounded] at hb
    rw [CellTests] at tests
    obtain ⟨d,e,stage,left,right,last⟩ := tests.1
    obtain ⟨hu,hv,hz,hc⟩ := sizes c List.mem_cons_self
    have ctrl := hb.1
    rw [stage] at ctrl
    obtain ⟨⟨hx,hy⟩,⟨ha,hb'⟩,hα,hd,he⟩ := ctrl
    have growth : Parameters.Growth R L (args c.op x) c.tape a d e c.op.reply c.op.auxReply :=
      Parameters.growthTable hr (by omega) hx hy hu ha hb' hv hα hd he hz hc
    have auth := HybridCost.serviceAuth (valid.mono pre.subset) hr hl gp growth left right
    have zero := HybridCost.serviceResidual (valid.mono final.subset) hr hl gf growth auth last
    have tail := ih (extend c x) hb.2 (fun z hz => sizes z (List.mem_cons_of_mem _ hz)) tests.2
    rw [Circuit.authenticated,stage,Checks.gateList,List.forall_mem_cons]
    refine ⟨⟨auth,tail.1⟩,?_,tail.2⟩
    rw [Checks.IdentityAt,residual]
    simpa only [Checks.gateOf,Circuit.wire,Int.cast_natCast] using zero

/-- A public challenge outside the exceptional set of the gate list
turns these identities into correctness of the checked circuit. -/
theorem goodCells (valid : Checks.Valid q (range n)) (hr : 1 ≤ R) (hl : 4 ≤ L)
    (gp : R*L^128 < (Checks.modulus q pre.honest : ℤ))
    (gf : R*L^128 < (Checks.modulus q final.honest : ℤ))
    (a : ℕ) (x : Wires) (cs : List Cell) (hb : Circuit.bounded R L x cs)
    (sizes : CellSizes R L cs) (tests : CellTests pre final q p h a x cs)
    (good : (∀ g ∈ Checks.gateList x cs, Checks.IdentityAt p g a) →
      ∀ g ∈ Checks.gateList x cs, (g.z : ZMod p) = (g.x : ZMod p)*(g.y : ZMod p)) :
    Circuit.authenticated p x cs ∧ Circuit.correct p x cs := by
  obtain ⟨auth,id⟩ := cellIdentity valid hr hl gp gf a x cs hb sizes tests
  exact ⟨auth,Checks.circuitCorrect _ _ (good id)⟩

end CRTActive.Run
