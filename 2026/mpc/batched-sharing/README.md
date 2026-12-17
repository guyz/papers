# Multilinear Secret Sharing with Singly Exponential Secret Length

Guy Zyskind, University of Miami

[Paper](Vector_Secret_Sharing.pdf) · [LaTeX](Vector_Secret_Sharing.tex) · [Lean source](Lean/VectorSharing.lean) · [Verification guide](Verification.md) · [Prior work](Novelty.md)

For every fixed finite field, one secret length $d_n=2^{O(n)}$ works simultaneously for all monotone access structures on $n$ players. Total share length divided by $d_n$ is at most $2^{0.34533n+O(1)}$. The dimension tradeoff gives a constant improvement over $1/2$ under every positive exponential dimension budget. The proof is existential. The constants permit very large dimensions.

## Reproduce

Compile the LaTeX file with pdfLaTeX three times. No auxiliary bibliography, figures or shell escape are needed. For the formal proof, install [Elan](https://github.com/leanprover/elan), Git, Python 3.10 or later and NumPy. Run the following from this directory.

```sh
sh check.sh
```

The script runs the finite examples, builds one Lean module in a temporary directory, audits the axioms, replays the module and checks the exported proof dependencies with the Lean kernel and Nanoda. The first run may download the toolchain and the Mathlib cache. The version and full dependency manifest are in [Lean](Lean/lakefile.toml). For just the elaboration step, use `cd Lean && lake exe cache get && lake build`. The paper's second page describes the use of AI. The [Mathworks policy](Policy.md) covers attribution and verification.
