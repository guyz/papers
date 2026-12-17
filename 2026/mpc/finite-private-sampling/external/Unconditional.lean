import Source

open Finite29 Finite29.Reduction

/-- Even on the positive, rank-one promise, there is no computable
decision predicate for existence of a finite private protocol. -/
theorem finite_private_sampling_undecidable :
    ¬ ∃ D : Tape → Prop, ComputablePred D ∧
      ∀ c, Protocol.Valid (unpack c) →
        (D c ↔ Views.Tapes (Protocol.castTable (unpack c))) :=
  impossible source

#print axioms finite_private_sampling_undecidable
