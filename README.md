# Research papers

**Guy Zyskind** · University of Miami

## 2026

### Collection of heavily AI-assisted solutions to open MPC problems, and more

I worked with AI models on a list of open problems in secure multiparty computation (MPC). I chose which results to pursue and asked the models to look for mistakes in one another’s proofs. The models did most of the mathematical work, wrote the papers and formalized many of the arguments in Lean. This is a growing list and I welcome people to collaborate on it and help turn these results into human readable ones, or improve on them together.

| Paper | Problem and significance | What we proved | Hexagon |
|---|---|---|---|
| [The Exponential Cost of Strong Multiplication in Secret Sharing](https://github.com/guyz/papers/tree/main/2026/mpc/strong-multiplication) | With everyone present, adding multiplication to an eligible linear sharing scheme [costs at most twice the storage](https://www.iacr.org/archive/eurocrypt2000/1807/18070321-new.pdf#page=8). [Cramer (2002)](https://drops.dagstuhl.de/storage/15dagstuhl-seminar-reports/2002/DagSemRep.355/DagSemRep.355.pdf#page=19) asked how much more it costs to tolerate dropouts. | For some access rules, ordinary sharing takes $O(n)$ field elements in total. Strong multiplication requires **$2^{\Theta(n)}$ per secret**, even with batching. | [2612.03588v1](https://hexagonmath.org/2612.03588v1) |
| [Finite Private Sampling Is Undecidable](https://github.com/guyz/papers/tree/main/2026/mpc/finite-private-sampling) | Can two people privately sample a common random answer? [Basu et al. (2022)](https://www.cs.purdue.edu/homes/hmaji/papers/BKMN22.pdf#page=3) showed how to test any fixed communication budget. | **No algorithm can decide whether any finite budget works**, even when the numbers of inputs and outputs are fixed. | [2612.03589v1](https://hexagonmath.org/2612.03589v1) |
| [Undecidability of Private Randomized Two-Party Computation](https://github.com/guyz/papers/tree/main/2026/mpc/eventual-private-sampling) | What if we let the protocol run as long as it needs, provided it finishes with probability one? [Data and Prabhakaran (2018)](https://opencryptology.org/2017/692) settled special cases. | Feasibility remains undecidable even for mixtures of seven fixed tasks. Whenever a solution exists in this family, one protocol averages **under 1.35 bits** for each input. | [2612.03590v1](https://hexagonmath.org/2612.03590v1) |
| [Complete Fairness for Finite Two-Party Functionalities](https://github.com/guyz/papers/tree/main/2026/mpc/two-party-fairness) | When can we prevent one party from learning its answer and then denying the other theirs? [Daza and Makriyannis (2017)](https://opencryptology.org/2017/098) left even the case of two different Boolean outputs open. | A linear algebra test characterizes fairness for finite rational output distributions, including different randomized outputs. The model uses ordered messages and the construction assumes malicious-secure OT. | [2612.03613v1](https://hexagonmath.org/2612.03613v1) |
| [Multilinear Secret Sharing with Singly Exponential Secret Length](https://github.com/guyz/papers/tree/main/2026/mpc/batched-sharing) | How much storage can we save per secret by sharing many at once? [Nir (2026)](https://opencryptology.org/2026/1667/text) showed that batching can beat the best single-symbol linear schemes. | The upper exponent per secret falls from **0.494 to 0.34533** over any fixed finite field. For almost all access rules, beating 0.5 by a constant requires exponentially long batches. | [2612.03614v1](https://hexagonmath.org/2612.03614v1) |
| [Perfect One-Bit Secret Sharing with Exponent 0.464](https://github.com/guyz/papers/tree/main/2026/mpc/one-bit-sharing) | [Beimel (1996)](https://www.cs.bgu.ac.il/~beimel/Papers/thesis.pdf#page=14) conjectured that some access rules require exponentially large shares, even for a single secret bit. This remains a central open problem in secret sharing. | We improve the general upper bound on total share length from [Nir’s](https://eccc.weizmann.ac.il/report/2026/146/) $2^{0.494n+o(n)}$ to **$2^{0.464n+o(n)}$** bits. The conjecture remains open. | — |
| [An Exponential Price for Multiparty Coin Flipping](https://github.com/guyz/papers/tree/main/2026/mpc/coin-flipping) | How fair can a coin flip be when all but one participant collude? [Zhou (2026)](https://opencryptology.org/2026/2916) achieved bias proportional to $1/r$ in $r$ rounds, with a factor exponential in the number of parties. | In broadcast without setup, **an exponential factor is unavoidable** for a guarantee covering all round counts. The proof uses $r<2^n$. | — |
| [A Finite Set with a Nonsemialgebraic Rank-One Convex Hull](https://github.com/guyz/papers/tree/main/2026/mpc/rank-one-hull) | [Sturmfels’ conjecture, recorded in 2023](https://publications.mfo.de/bitstream/handle/mfo/4031/OWR_2023_15.pdf?isAllowed=y&sequence=4#page=20), says the rank-one convex hull of any finite set of matrices can be described by a finite combination of polynomial inequalities. | **We disprove the conjecture** with 24 rational $2\times13$ matrices. The $2\times2$ case remains open. | — |
| [Random OT Extension by Binary Tensor Packing](https://github.com/guyz/papers/tree/main/2026/mpc/random-ot) | Many MPC protocols need large numbers of oblivious transfers. Can we improve on the communication cost of [Roy’s SoftSpokenOT (2022)](https://opencryptology.org/2022/192) while keeping the work polynomial? | For large polynomial batches of $N$ random transfers, we achieve **$o(N\lambda/\log\lambda)$** bits of communication with ideal base transfers and a programmable random oracle. | — |
| [The One-Sided AND Complexity of Binary Inner Product](https://github.com/guyz/papers/tree/main/2026/mpc/inner-product) | Can interaction reduce the number of private AND calls needed for binary inner product? [Aggarwal et al. (2026)](https://opencryptology.org/2026/3038) left a gap between 1.29 and 1.71 calls per bit. | The optimal leading constant is **1.70951… calls per bit**, even with interaction. One parallel layer achieves it up to a logarithmic additive term. | — |

[Ten preprints and proofs](2026/mpc/) · [Download the collection](https://github.com/guyz/papers/releases/download/mpc-v1/MPC-Preprints-v1.zip) · [Three open problems](2026/mpc/#three-open-problems)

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
