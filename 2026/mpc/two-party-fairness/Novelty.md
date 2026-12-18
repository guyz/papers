# Relation to prior work

The question concerns ordered plain-model sends, static corruption of either party, full security with one irrevocable substitute and finite tables fixed independently of security level. The new claim is sufficiency of the general obstruction for distinct outputs, including rational joint laws.

* [Gordon, Hazay, Katz and Lindell](https://www.cs.umd.edu/~jkatz/papers/fair2party.pdf#page=6) supply the full-security model and special-round precedent. Their comparison retains both the adversary output and the honest answer.
* [Asharov, Beimel, Makriyannis and Omri](https://doi.org/10.1137/18M1232656) characterize the shared Boolean setting. The [full version](https://eprint.iacr.org/2014/1000.pdf#page=14) distinguishes this case from asymmetric outputs.
* [Daza and Makriyannis](https://eprint.iacr.org/2017/098.pdf#page=13) give the general semi-balance test for deterministic functions. Subtraction of reference scores in Section 2 identifies the tests. Theorem 4.1 relies on an auxiliary realization. Their [Section 6 example](https://eprint.iacr.org/2017/098.pdf#page=32) has been compared row by row. The paper supplies its substitute distributions with odds 1/10. The score obstruction itself belongs to the earlier literature.
* [Alon, Saldman and Omri](https://eprint.iacr.org/2025/522.pdf#page=42) analyze particular special-round protocols in the course of a solitary-output study. Their hypotheses do not give the two substitute identities for arbitrary finite output tables.
* The reduction relies on [Ishai, Prabhakaran and Sahai](https://www.cse.iitb.ac.in/~mp/pub/mpc-ot.pdf#page=24) and [Lindell](https://eprint.iacr.org/2016/046.pdf#page=38) for secure computation and sequential composition. These tools are prior work.

The literature check through December 15, 2026 covered complete fairness, full security, semi-balance, distinct outputs, randomized functionalities, the named five-by-five candidate and citations of the earlier results. No matching general sufficiency theorem was found in the material examined. This is a search conclusion with normal indexing and priority uncertainty.

## Growing tables

[Asharov, Beimel, Makriyannis and Omri](https://doi.org/10.1137/18M1232656) ask about polynomial-size Boolean domains in Section 6. The new criterion requires one polynomial bound and one negligible residual across the whole family. It applies to explicitly listed deterministic tables with possibly distinct outputs. For randomized tables the construction additionally assumes a common inverse-polynomial floor on positive reference marginals.
