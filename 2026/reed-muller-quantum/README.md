# Reed–Muller Codes for Block Decoding and Privacy Amplification with Quantum Side Information

**Guy Zyskind** · University of Miami

First posted on [December 28, 2026](https://hexagonmath.org/abs/2612.10641v1). The [current revision](https://hexagonmath.org/abs/2612.10641v2) appeared on January 1, 2027. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](main.pdf) · [LaTeX](main.tex) · [Checks](checks/) · [AI disclosure policy](../../AGENTS.md#statement-on-ai-use)

Theorems 1.1 and 1.2 give block decoding and deterministic extraction at a fixed positive rate gap for fixed finite-dimensional systems. Both bounds are in terms of the whole block. Sections 7 and 8 give quantum transmission results. Section 8 uses a fixed auxiliary code supplied by the direct theorem. The collective decoder and the choice of amplitudes have no efficiency guarantee.

The January 1, 2027 revision makes the fixed rate gap, fixed weight parameter, independent source copies and linearity assumptions explicit. It also compares the results with prior decoding and privacy amplification bounds.

## Reproduction

Run from this directory. The Python tests need NumPy and use double precision. The null space of a rank-deficient Gram matrix is treated at a machine-precision cutoff, and the square root is checked by squaring it.

```sh
tectonic main.tex
python3 -B checks/check_block.py
python3 -B checks/check_dual.py
cd checks
lake exe cache get
lake env lean -DwarningAsError=true Block.lean
```

The first test uses three noncommuting mixed-state channels. It compares the weighted matrix calculations, hyperplane estimators, grouped measurement, list and reservation analysis. The second compares the Gram and coherent-measurement calculations with direct finite linear algebra. It checks four source pairs, the trace-norm inequalities, the slice multipliers and all eight phase choices in a three-bit coherent measurement example.

The Lean project pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Appendix A states the hypotheses and coverage. In particular, the numerical tests and the eight local Lean results do not establish the capacity or extraction theorems by themselves.
