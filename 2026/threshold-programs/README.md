# Parallel Evaluation of Threshold Programs with One Integer Register

**Guy Zyskind** · University of Miami

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean](Lean/) · [Reference implementations](code/) · [Run the checks](verify.sh)

Suppose each instruction compares the current integer with its own threshold and conditionally adds a signed amount. Computing the next decision seems to require knowing the answer to every earlier test. Can we recover the entire execution in parallel?

The key is what happens when two nearby inputs finally disagree. As long as they follow the same path, their distance cannot grow. At the first disagreement both states are near a known threshold. The algorithm stores paths valid on short intervals around thresholds at several resolutions. To extend a path across a block boundary, it reuses the last part of that path at a coarser resolution. This avoids tabulating every possible register value.

## Results

Let $n$ be the number of instructions and $w$ the bit width of the input magnitudes. Write $L=\max(2,\lceil\log_2 n\rceil)$ and $B=w+L$. Each branch can translate, reflect or reset the register and jump forward.

| Task | Bound |
|---|---|
| Recover the trace, visited states and final value | $O(nBL)$ word operations in $O(B)$ rounds, with concurrent reads and combining OR writes |
| Evaluate the same problem with fixed wiring | $O(nB^2L^2)$ gates and $O(B(L+\log B))$ depth |
| Query a fixed program for one final value | $O(B)$ word operations with a precomputed index of $O(nB)$ words |
| Evaluate $Q$ new final values in a circuit after preprocessing | $O((n+QL)B^2)$ gates, including all reads |

The paper gives further tradeoffs for unbalanced blocks, faster queries, and updates involving rounding. It also gives a boundary for ordinary transfers. With two balances and a fixed total, tracking one balance suffices. With three balances, deciding whether the last transfer succeeds is $\mathsf{SC}^k$-complete at the width specified in the paper, even if the total fits in one register.

A fixed circuit can hide data-dependent addresses from an encrypted evaluator. The bounds above measure parallel work and circuit complexity. They do not give an encrypted latency or throughput estimate.

## Reproduction

Run `./verify.sh` in this directory with Lean 4.37.1, a C++20 compiler supporting signed 128-bit integers and Python 3. The script builds in temporary directories. Only the standard libraries are required. To build the paper run `tectonic main.tex` or run pdfLaTeX twice.

- [cells.cpp](code/cells.cpp) checks the balanced interval algorithm against serial evaluation. It tests path robustness, support coverage, the coarser suffixes used in joins, and trace recovery. It retains explicit paths for checking. The run covered 1,185 programs and 70,137 starting states.
- [check.sh](code/check.sh) exercises the preliminary point-grid algorithm and two variants. It checks exhaustive small signed instances, larger inputs, a sorting-network implementation and repeated queries. The record counts printed by these variants describe those implementations.
- [extension_tests.py](code/extension_tests.py) checks rounded path actions, simulations of Boolean gates and margin tests. [conserved_tests.py](code/conserved_tests.py) checks the transfer simulation.
- [Anchors.lean](Lean/Anchors.lean), [Cells.lean](Lean/Cells.lean) and [Transfers.lean](Lean/Transfers.lean) prove local lemmas about stability, interval coverage, common prefixes and transfer arithmetic. Appendix A specifies the exact hypotheses and conclusions. The complete construction, its complexity and the reductions are mathematical proofs in the text. The executable checks operate on plaintext.

The [Statement on AI Use](main.pdf#page=2) describes the author's role and the work done by GPT-6 in Codex.
