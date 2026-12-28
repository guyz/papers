# Arbitrary Repetition Thresholds for Perfectly Private Sampling

**Guy Zyskind** · University of Miami

Published on December 28, 2026, as [Hexagon 2612.10643v1](https://hexagonmath.org/abs/2612.10643v1). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](main.pdf) · [LaTeX](main.tex) · [Exact certificates](checks/flows.json) · [AI disclosure policy](../../../AGENTS.md#statement-on-ai-use)

For every integer threshold `r ≥ 2`, one positive rational table with ten common outputs admits exactly the repetition counts `k ≥ r`. The parties keep the same two private inputs for every draw. Both observe the entire tuple. Six alternating messages and linear communication suffice. The negative direction allows almost-sure termination with unbounded cost.

## Generate a table and check the proofs

Use Python 3 with assertions enabled. No third-party packages are needed. The last argument to `threshold.py` is the desired threshold. Its four output rows list the neutral probability first, followed by the nine answers in row-major order on `(-2,-1,2)` for each index.

```sh
tectonic main.tex
cd checks
python3 -B check_sampling.py
python3 -B threshold.py 5
python3 -B emit_threshold.py
lean Draws.lean
lean Threshold.lean
```

The first checker constructs the two speaking-order protocols and verifies all 81 pairs and 729 triples on all four input pairs. The second checks each coefficient, stage probability, one-message transport and transpose identity in Section 6. Its rational formula works without solving a new linear program. The third verifies that the stored integer couplings in Lean match the rational targets. Passing `--write` to it rebuilds the generated Lean source.

The Lean files import only the Lean 4.36.0 standard library. Appendix A specifies the nine formal results. The general posterior representation, statistical separation, completion argument and proof for every threshold are mathematical arguments.
