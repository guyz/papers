# How Long Must Perfectly Private Sampling Take?

**Guy Zyskind** · University of Miami

Published on December 28, 2026, as [Hexagon 2612.10642v1](https://hexagonmath.org/abs/2612.10642v1). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](main.pdf) · [LaTeX](main.tex) · [Construction](checks/check.py) · [AI disclosure policy](../../../AGENTS.md#statement-on-ai-use)

Theorem 1.1 gives a positive rational sampling task for every positive rational power-law exponent. Taking exponent one forces infinite expected communication on every input while permitting a computable, almost surely terminating protocol. Theorem 1.2 concerns a separate family of fixed-size tables and permits arbitrary real local probabilities except where a computable presentation is required.

## Generate a table and verify the construction

Run from this directory. The Python script uses the standard library and exact arithmetic.

```sh
tectonic main.tex
python3 -B checks/check.py
python3 -B checks/check.py --power 7/4 --export table.json
cd checks
lake exe cache get
lake env lean -DwarningAsError=true Delay.lean
```

Each exported row is a triple of a prior mass, an Alice posterior and a Bob posterior, represented by rational strings. For input indices `i,j` the probability of this output is `64 × 13 × mass × Alice[i] × Bob[j]`. The script checks all 832 normalizations for the requested power, the terminal list and incidence conditions, and the dyadic counter inequalities. The 500 numerical deadline tests concern the inverse-linear case.

The Lean project pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Appendix A lists the twelve checked declarations. The stopping argument, reduction from trees, cost compactness and complexity classifications rely on the written proof. No simulation of a noncomputable protocol is asserted.
