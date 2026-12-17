# Random OT Extension by Binary Tensor Packing

For polynomial batches of at least λ(log₂ λ)⁴ random transfers, the protocol uses o(Nλ/log λ) bits with polynomial work. The gain in the logarithmic exponent is log₇(24/23). This is an asymptotic communication result. No implementation benchmark is claimed.

The experiment uses a local batch of ideal string transfers and a classical programmable random oracle. It allows one static malicious corruption with abort and charges oracle queries through the end of the test, including after delivery.

Read the [manuscript](Random_OT_Extension.pdf), [standalone source](Random_OT_Extension.tex), [formal coverage](Verification.md), [comparison with prior work](Novelty.md) and [AI-use policy](Policy.md).

## Reproduction

With Python 3.10 or later and Elan installed, run `sh check.sh`. The toolchain is Lean 4.36.0, including leanchecker, leanexport and nanoda_bin. The project manifest pins Mathlib. The script uses the ordinary dependency cache, creates a fresh build of [RandomOT.lean](Lean/RandomOT.lean), checks 77 named declarations for their assumptions, replays the module, exports the proof dependencies and checks that export in both kernels. The source file imports only Mathlib.

Run `python3 -B tests.py` for the small independent calculations. To build the manuscript, run pdfLaTeX twice on the included TeX file. No other manuscript files are needed.
