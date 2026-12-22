module
public import Adaptive.Office

/-!
# Observations retained by a disclosure

The forward map changes the random tape before the next disclosure.
Only the old parties' views need to remain fixed. The frame rebuilt
from the new tape still contains the same saved input quotients, so
the simulator can invert this step using the recorded clock alone.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Spec
open Finset Protocol Replay Concrete

variable {γ : Type} {d : Sizes Empty} {t s : ℕ}
variable {c : Spec γ d t s} {x : Circuit.Wires} {T U : Roster d}
  {h : Clock γ d t} {w : Coins γ d s} {sub : T ⊆ U} {small : T.card ≤ t}

variable [DecidableEq γ] [Fintype γ]

theorem retainedFrame
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.frame h.data (deck ((c.window x T U h w sub small).forward w)) = c.frame h.data (deck w) := by
  rw [Cut.readback _ _ ok outside]
  unfold frame
  congr 1
  funext i
  by_cases hi : c.owner i ∈ h.data.frozen
  · have prior : (c.owner i).val ∈ roster T := mem_roster.mpr (ex hi)
    simp only [hi,ite_true]
    exact oldInputs ok prior
  · simp only [hi,ite_false]

theorem retainedWindow
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.window x T U h ((c.window x T U h w sub small).forward w) sub small =
    c.window x T U h w sub small := by
  have saved := retainedFrame ok ex outside
  unfold window
  congr 1

theorem retainedInverse
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.translate x true T U h ((c.window x T U h w sub small).forward w) = w := by
  have legal : T ⊆ U ∧ T.card ≤ t := ⟨sub,small⟩
  simp only [translate,dite_eq_left legal,ite_true,retainedWindow ok ex outside]
  exact Cut.invert _ _ ok outside

theorem retainedInputs
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (deal : h.data.mask.senders ⊆ roster T)
    (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.inputs x U h.data (deck ((c.window x T U h w sub small).forward w)) =
      planned c.pub.p (c.pub.D (roster T)) (c.partialInput x T) (c.partialInput x U)
        (c.inputs x T h.data (deck w)) := by
  have exp : Concrete.Exposed (c.pub.setupFin T U sub small) (c.frame h.data (deck w)) :=
    c.exposed rfl deal ex (deck w)
  rw [Cut.readback _ _ ok outside]
  exact inputReadback ok exp (c.saved _ _)

omit [DecidableEq γ] [Fintype γ] in
theorem frameRows (c : Spec γ d t s) (b : Batch γ d t) (z v : Deck γ) :
    table (c.frame b z) d.n t c.pub.p v = c.masks b.mask v := rfl

theorem retainedCells
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (deal : h.data.mask.senders ⊆ roster T)
    (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    Circuit.load (c.plan x h w.1)
      (c.masks h.data.mask (deck ((c.window x T U h w sub small).forward w))) =
    Circuit.shift c.pub.p (c.pub.D (roster T)) (c.pub.D (roster T))
      (c.pub.setupFin T U sub small).nextD (c.inputs x T h.data (deck w))
      (planned c.pub.p (c.pub.D (roster T)) (c.partialInput x T) (c.partialInput x U)
        (c.inputs x T h.data (deck w)))
      (Circuit.load (c.plan x h w.1) (c.masks h.data.mask (deck w))) := by
  have exp : Concrete.Exposed (c.pub.setupFin T U sub small) (c.frame h.data (deck w)) :=
    c.exposed rfl deal ex (deck w)
  rw [Cut.readback _ _ ok outside]
  have cells := tableReadback ok exp (c.saved _ _)
  dsimp only [Concrete.cells] at cells
  rw [show (c.pub.setupFin T U sub small).p = c.pub.p by rfl,frameRows,frameRows] at cells
  exact cells


omit [Fintype γ] in
/-- Disclosures include the full presampled deck, even for a dealer
whose actual contribution was overwritten. -/
theorem retainedColumn (ok : (c.window x T U h w sub small).OK w)
    {j : Fin d.n} (hj : j ∈ T) (k : γ) (i : ℕ) (a : Fin 6) :
    Slots.point (Gates.distributions c.pub.p
      (((c.window x T U h w sub small).changed w).gate k) i) a % (c.pub.q j.val : ℤ) =
    Slots.point (Gates.distributions c.pub.p ((deck w).gate k) i) a % (c.pub.q j.val : ℤ) := by
  have div := oldResidue (c.pub.setupFin T U sub small) (i := j.val) (mem_roster.mpr hj)
  have z := Gates.dealersInvisible div ok.1.geom.cop ((Branch.legal ok.1).gate k)
    ((deck w).gate k) i
  obtain ⟨hu,hv,ha,hb,hs,ht⟩ := z
  fin_cases a
  · exact hu.symm
  · exact hv.symm
  · exact ha.symm
  · exact hb.symm
  · exact hs.symm
  · exact ht.symm

omit [Fintype γ] in
theorem retainedSlot (ok : (c.window x T U h w sub small).OK w)
    {j : Fin d.n} (hj : j ∈ T) (i : ℕ) :
    (c.partialInput x U i + c.pub.p*((c.window x T U h w sub small).changed w).input i) %
      (c.pub.q j.val : ℤ) =
    (c.partialInput x T i + c.pub.p*(deck w).input i) % (c.pub.q j.val : ℤ) := by
  have div := oldResidue (c.pub.setupFin T U sub small) (i := j.val) (mem_roster.mpr hj)
  exact (Masks.inputInvisible ok.1.geom.cop (div.trans (dvd_mul_right _ _))
    (c.partialInput x T i) (c.partialInput x U i) ((deck w).input i)).symm

theorem retainedDisclosures
    (ok : (c.window x T U h w sub small).OK w)
    (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B) :
    c.disclosedAt x U (deck ((c.window x T U h w sub small).forward w)) T =
      c.disclosedAt x T (deck w) T := by
  rw [Cut.readback _ _ ok outside]
  funext j
  by_cases hj : j ∈ T
  · have prior : j.val ∈ roster T := mem_roster.mpr hj
    simp only [disclosedAt,hj,ite_true,Option.some.injEq]
    congr 1
    · funext k
      exact oldDealers ok k prior
    · funext i
      by_cases hi : c.owner i = j
      · have mem : (c.owner i).val ∈ roster T := hi.symm ▸ prior
        have inputs := (c.assignment x h.data (deck w) T U sub small).frozen i mem
        have coins := oldInputs ok (i := i) mem
        simp only [hi,ite_true,inputs,Option.some.injEq,Prod.mk.injEq,true_and]
        exact coins
      · simp only [hi,ite_false]
    · funext k i a
      exact retainedColumn ok hj k i a
    · funext i
      exact retainedSlot ok hj i
  · simp only [disclosedAt,hj,ite_false]


omit [Fintype γ] in
theorem translateForward (c : Spec γ d t s) (x : Circuit.Wires) (h : Clock γ d t)
    (w : Coins γ d s) (sub : T ⊆ U) (small : T.card ≤ t) :
    c.translate x false T U h w = (c.window x T U h w sub small).forward w := by
  have legal : T ⊆ U ∧ T.card ≤ t := ⟨sub,small⟩
  simp only [translate,dite_eq_left legal,Bool.false_eq_true,ite_false]

/-- Once the arithmetic transcript has been matched, these equalities
give both clauses required at the endpoint of an interaction. -/
theorem retainedEndpoint
    (ok : (c.window x T U h w sub small).OK w)
    (ex : h.data.frozen ⊆ T) (outside : w ∉ Boxed.edge (rad d) (Coin.Bits s) d.B)
    (messages : c.trace x U (deck ((c.window x T U h w sub small).forward w)) w.1 h =
      c.trace x T (deck w) w.1 h) :
    let v := (c.kernel x).shift T U h w
    (c.kernel x).read U v T h = (c.kernel x).read T w T h ∧
      (c.kernel x).undo T U h v = w := by
  dsimp only [kernel]
  rw [translateForward c x h w sub small]
  exact ⟨Prod.ext (retainedDisclosures ok outside) messages,retainedInverse ok ex outside⟩

end CRTActive.Hybrid.Spec
