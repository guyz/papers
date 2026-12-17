# Scope of verification

The unconditional endpoint is [finite_private_sampling_undecidable](external/Unconditional.lean). Its negated existential ranges over total computable predicates that are correct on the promise. The predicate can answer arbitrarily on invalid tables. The input is a vector of triples of natural numbers with a fixed entry order. A triple (a,b,c) represents (a−b)/(c+1).

## Dependency map

All names below the source theorem refer to [FiniteSampling.lean](Lean/FiniteSampling.lean) under Finite29.

| Claim | Declarations and precise scope |
| --- | --- |
| Binary word matching | [Source.lean](external/Source.lean) proves Finite29.source from PCP4.no_computable_promise_solver. The four pairs are indexed by Fin 4. The sought sequence is nonempty with repetitions allowed. The import reduces from the halting problem. |
| Graph | Graph.yes produces finite split membership. Graph.no produces a separately convex witness excluding every point above zero in the first coordinate. Graph.Rows.pure and Graph.Safe.same_x, same_y handle the potentially spurious mixtures. |
| Fixed example | Slice.iff_mem, Slice.strict and Slice.closed characterize the exact curve. Slice.not_semialgebraic rules out every finite Boolean combination of real polynomial sign tests on the coordinates. |
| Weights | Pad.signed and Pad.no handle the three isolated supplemental labels. Reserve.moment, positive, yes and no apply the two auxiliary distributions and the distinguished label. All 15,180 labels are retained. |
| Protocol | Protocol.equivalence relates marked trees to likelihood flows. Views.realizes_iff includes local kernels with arbitrary zero transitions. Views.tapes_iff covers independent finite tapes with arbitrary real distributions, public leaf labels and simulators of the local tape, transcript and output at each input and output. |
| Computability | Reduction.sizes, valid, tapes_iff and encode give the dimensions, table promise, equivalence and primitive recursive production of the entire rational vector. Reduction.impossible has the source impossibility as its sole mathematical premise. The last module applies it to Finite29.source. |

The external build uses Halava and Salo's [PCP4](https://github.com/vosalo/PCP4/tree/15e38c39a5ce707abebb2a83b83517276df372f1) and Halava's [PCP5 source](https://doi.org/10.5281/zenodo.24778217). The script verifies the two archive digests and adapts four PCP5 proof sites for Lean 4.36, three induction case names and the arguments of a strengthened natural-logarithm lemma. These are compiled from source. The proof distribution does not rely on an imported opaque undecidability assumption. The permitted foundations are propext, Classical.choice and Quot.sound.

The paper explains the finite contingent-plan representation for unrestricted private tapes, binary serialization, rationality of constructive splits, the bounded-round countable extension and decision at fixed depth. These statements have no separate Lean theorem. The Python examples check coefficients independently. They do not establish the general result.
