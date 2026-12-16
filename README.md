# Research papers

**Guy Zyskind** · University of Miami

## 2026

### Improved Constants for Elliptic Curve Discrete Logarithms

[Paper](2026/ecdlp/Improved_Constants_for_ECDLP.pdf) · [LaTeX](2026/ecdlp/Improved_Constants_for_ECDLP.tex) · [Figure 1](2026/ecdlp/Cost_Comparison.pdf) · [Lean proofs and checks](2026/ecdlp/#verification)

For curves with a suitable short Frobenius relation, the leading constant in [Kaiyi Zhang's time bound](https://hexagonmath.org/pdf/2612.02490v1) falls from $\sqrt{12}$ to $\sqrt{6}$. The paper examines how much work the leading term leaves out at 256 bits and proves lower bounds for two specific ways of evaluating the sums.

### Doubly-Efficient Multi-Server PIR with $2^{O((\log\log n)^2)}$ Communication

[Paper](2026/doubly-efficient-pir/Multi_Server_DE_PIR.pdf) · [LaTeX](2026/doubly-efficient-pir/Multi_Server_DE_PIR.tex) · [Lean proofs and tests](2026/doubly-efficient-pir/) · [Verification scope](2026/doubly-efficient-pir/Verification.md)

Can fast private retrieval match the communication cost of ordinary two-server PIR? For two servers, this paper reduces the exponent in [Ragavan's doubly-efficient protocol](https://hexagonmath.org/2612.01006v2) from cubic to quadratic in $\log\log n$. The bound holds for every fixed number of servers, even when all but one collude. After polynomial preprocessing, each server answers in $O(n^\varepsilon)$ time for any fixed $\varepsilon>0$. The storage exponent depends on the number of servers and on $\varepsilon$.

### Quasi-Polylogarithmic Multi-Server PIR at the Cost of Two

[Hexagon 2612.02062v1](https://hexagonmath.org/2612.02062v1) · [Paper](2026/multi-server-pir/PIR_Honest_Majority_DPFs.pdf) · [LaTeX](2026/multi-server-pir/main.tex)

Without preprocessing, the same communication bound holds in one round with perfect privacy against all but one server. The construction also gives information-theoretic distributed point functions with quasi-polylogarithmic keys for an honest majority.

Each paper describes the author's collaboration with AI models on page ii.
