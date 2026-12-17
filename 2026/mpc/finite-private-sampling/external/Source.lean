import FiniteSampling
import PCP4Undecidable

/-! Convert the list of four binary pairs in the external theorem into
the function on Fin 4 used by the geometric reduction. On other input
lengths the conversion is total, and no correctness claim is needed. -/

namespace Finite29

private def asTiles (p : PCP4.BinaryInstance) : Graph.Tiles :=
  fun i => p.getD i.val ([], [])

private theorem asTiles_primrec : Primrec asTiles :=
  Primrec.fin_curry.mpr ((Primrec.list_getD _).comp Primrec.fst
    (Primrec.fin_val.comp Primrec.snd))

private theorem asTiles_correct (p : PCP4.BinaryInstance) (n : ℕ) (hn : p.length = n) :
    PCP4.IndexedBinaryMatch p ↔
      ∃ w : List (Fin n), w ≠ [] ∧
        w.flatMap (fun i => (p.getD i.val ([], [])).1) =
        w.flatMap (fun i => (p.getD i.val ([], [])).2) := by
  subst n
  have he : ∀ i : Fin p.length, p.getD i.val ([], []) = p.get i :=
    fun i => List.getD_eq_getElem _ _ i.isLt
  simp only [he, PCP4.IndexedBinaryMatch]

theorem source : ¬ ComputablePred Graph.Solvable := by
  intro h
  apply PCP4.no_computable_promise_solver
  refine ⟨Graph.Solvable ∘ asTiles,
    ComputablePred.computable_of_manyOneReducible
      ⟨asTiles, asTiles_primrec.to_comp, fun _ => Iff.rfl⟩ h, ?_⟩
  exact fun p hp => (asTiles_correct p 4 hp.1).symm.trans
    (PCP4.ordinaryMatch_iff_indexed p).symm

#print axioms source
end Finite29
