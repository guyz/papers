module
public import Adaptive.Cut
public import Adaptive.Checks

@[expose] public section
noncomputable section
namespace CRTActive.Protocol.Cut
open Branch Circuit Replay Distribution

variable {γ δ Rest : Type} {d : Sizes δ} {s D : ℕ} (f : Cut γ d)

/-- After commitment of an output the sacrifice is complete. A branch
that never reached release imposes no correctness condition on products. -/
def committed := ∃ item ∈ f.sched.layout, item.1.release ≠ none

def coherent (a : Wires) (w : Space γ Rest d) : Prop :=
  f.committed → correct f.cfg.p (wires f.sched a (deck w))
    (load f.sched.layout (table f.cfg (deck w)))

def finished (w : Space γ Rest d) : Prop :=
  f.committed → ∀ z ∈ load f.sched.layout (table f.cfg (deck w)), z.op.stage ≠ .unused

def releaseRecord (w : Space γ Rest d)
    (raw : Fin (D+10) → Checks.RawCall (Space γ Rest d) s)
    (passed : Fin (D+10) → Space γ Rest d → Prop) : Prop :=
  f.finished w ∧ (f.committed →
    ∃ i, ∃ call : Checks.SacrificeCall (Space γ Rest d) s,
      passed i w ∧ raw i = .sacrifice call ∧ f.cfg.p = call.p ∧
      call.gates (call.split w).1 = Checks.gateList (wires f.sched f.before (deck w))
        (load f.sched.layout (table f.cfg (deck w))))

theorem releaseSource {w : Space γ Rest d}
    {raw : Fin (D+10) → Checks.RawCall (Space γ Rest d) s}
    {passed : Fin (D+10) → Space γ Rest d → Prop}
    (h : f.releaseRecord w raw passed) (ok : ∀ i, passed i w → (raw i).correct w) :
    f.coherent f.before w := by
  intro release
  obtain ⟨i,call,hi,kind,hp,layout⟩ := h.2 release
  have e := ok i hi
  rw [kind] at e
  rw [hp]
  apply Checks.circuitCorrect
  rw [← layout]
  exact e

variable [DecidableEq γ] [DecidableEq δ] [Fintype γ] [Fintype δ] [Fintype Rest]

/-- Once outputs are committed, field correctness persists on the
translated tape even before any target-side recheck. -/
theorem releaseTarget {w : Space γ Rest d} (h : f.OK w)
    (he : w ∉ Boxed.edge (rad d) Rest d.B) (hf : f.finished w)
    (hc : f.coherent f.before w) : f.coherent f.after (f.forward w) := by
  intro release
  rw [f.readback w h he]
  unfold changed
  have xy := Branch.project h.1
  rw [xy.1,xy.2,readCells]
  exact Circuit.transfer h.1.geom.cop h.1.cop h.1.nested (same _ _ _ _) _
    h.1.auth (hc release) (hf release)

end CRTActive.Protocol.Cut
