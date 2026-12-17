# Finite Private Sampling Is Undecidable

Given a common-output table, can two parties sample it privately using some finite number of bits in the worst case? The answer cannot be decided algorithmically even with fixed alphabets of sizes 68, 13 and 15,180 and strictly positive rank-one output matrices. A second theorem gives one finite rational configuration whose separately convex hull is not semialgebraic.

Read the [paper](Finite_Private_Sampling.pdf) or its [standalone LaTeX source](Finite_Private_Sampling.tex). See [the theorem map](Verification.md), [prior work](Novelty.md) and the [AI-use policy](Policy.md).

Run `sh check.sh` with Python 3.10 or later, Elan and the Lean 4.36.0 tools including leanchecker, leanexport and nanoda_bin. The script obtains the pinned Mathlib cache if needed, compiles [the main module](Lean/FiniteSampling.lean), then verifies the upstream source theorem and the [unconditional reduction](external/Unconditional.lean). It downloads two hash-pinned source archives. For an offline run with cached dependencies, set PCP4_SOURCE and PCP5_SOURCE to absolute paths to the corresponding ZIP files listed in [replay.py](external/replay.py). All generated proof files are temporary. Run `python3 tests.py` for the smaller rational examples alone.
