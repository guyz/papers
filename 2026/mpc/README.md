# Secure computation and a question in geometry

**Guy Zyskind · University of Miami**  
[Download all ten preprints, LaTeX sources and Lean proofs](https://github.com/guyz/papers/releases/download/mpc-v1/MPC-Preprints-v1.zip) · [Papers and proofs](#papers-and-proofs) · [Open problems](#three-open-problems)

## Can we decide whether a private protocol exists?

Alice and Bob each have a private input. A table of rational probabilities gives the odds of each possible shared answer. They must draw that answer without learning anything extra about each other. They have independent private randomness and no setup. Each follows the protocol and can inspect everything they see.

| Question about the table | Answer |
| --- | --- |
| Can they do it within 100 bits, a trillion bits, or any other **specified** limit? | [Decidable, by Basu, Khorasgani, Maji and Nguyen](https://www.cs.purdue.edu/homes/hmaji/papers/BKMN22.pdf#page=3) |
| Does **some** finite worst-case limit work? | [Undecidable](finite-private-sampling/Finite_Private_Sampling.pdf) |
| What if they need only finish with probability one? | [Undecidable](eventual-private-sampling/Private_Sampling.pdf) |

The fixed-budget algorithm lets us test one budget after another. If a finite protocol exists, the search eventually finds a sufficient budget. The second result says there is no algorithm that can always tell us when to give up. Even the numbers of inputs and outputs can be fixed. All the variability lies in the probabilities.

The third result uses a different family. Whenever exact sampling is possible in that family, it costs **less than 1.35 bits on average on every input**, yet no finite limit covers every run.

## Papers and proofs

The paper titles link to PDFs. The rank-one convex hull paper grew out of the private sampling work. Each source directory includes a verification guide distinguishing formal theorems, imported results, model assumptions and arguments in the paper. The scope differs across papers. Page ii of each preprint describes my role and the AI models' contributions to the mathematics, proofs and writing.

| Paper | Main result | Files |
| --- | --- | --- |
| [Finite Private Sampling Is Undecidable](finite-private-sampling/Finite_Private_Sampling.pdf) | Existence of a perfectly private protocol with a finite communication bound is undecidable even with 68 and 13 inputs and 15,180 outputs. | [Source](finite-private-sampling/) · [Proof scope](finite-private-sampling/Verification.md) |
| [Undecidability of Private Randomized Two-Party Computation](eventual-private-sampling/Private_Sampling.pdf) | For mixtures of seven fixed tasks, no algorithm distinguishes exact private sampling from a strictly positive infimum of simulation error, even allowing almost-sure termination. | [Source](eventual-private-sampling/) · [Proof scope](eventual-private-sampling/Verification.md) |
| [The Exponential Cost of Strong Multiplication in Secret Sharing](strong-multiplication/Strong_Multiplication.pdf) | For explicit access rules, ordinary linear sharing costs $O(n)$. Exact linear recovery from surviving local products after allowed erasures costs $2^{\Theta(n)}$ per secret element, even with batching. | [Source](strong-multiplication/) · [Proof scope](strong-multiplication/Verification.md) |
| [Complete Fairness for Finite Two-Party Functionalities](two-party-fairness/Two_Party_Fairness.pdf) | A linear algebra test characterizes complete fairness for fixed finite rational output laws, including distinct answers. Necessity uses ordered messages. Sufficiency assumes malicious-secure oblivious transfer. | [Source](two-party-fairness/) · [Proof scope](two-party-fairness/Verification.md) |
| [Multilinear Secret Sharing with Singly Exponential Secret Length](batched-sharing/Vector_Secret_Sharing.pdf) | Over any fixed finite field, the share exponent per secret element falls to 0.34533 with exponentially long batches. Almost all policies require exponential batch length for any fixed improvement over 0.5 in the linear model. | [Source](batched-sharing/) · [Proof scope](batched-sharing/Verification.md) |
| [A Finite Set with a Nonsemialgebraic Rank-One Convex Hull](rank-one-hull/Rank_One_Hull.pdf) | The rank-one convex hull of 24 rational $2\times13$ matrices has no finite description by polynomial inequalities, disproving a conjecture of Sturmfels. | [Source](rank-one-hull/) · [Proof scope](rank-one-hull/Verification.md) |
| [An Exponential Price for Multiparty Coin Flipping](coin-flipping/Coin_Flipping.pdf) | In synchronous broadcast without setup, a uniform $F(n)/r$ bias guarantee against up to $n-1$ static rushing colluders forces $F(n)=\Omega(2^{2n/35})$. The proof uses $r<2^n$. | [Source](coin-flipping/) · [Proof scope](coin-flipping/Verification.md) |
| [Perfect One-Bit Secret Sharing with Exponent 0.464](one-bit-sharing/One_Bit_Sharing.pdf) | Every monotone access structure on $n$ players that excludes the empty set admits perfect sharing of one bit with at most $2^{0.464n+o(n)}$ total share bits. | [Source](one-bit-sharing/) · [Proof scope](one-bit-sharing/Verification.md) |
| [Random OT Extension by Binary Tensor Packing](random-ot/Random_OT_Extension.pdf) | For sufficiently large polynomial batches, total communication falls below order $N\lambda/\log\lambda$ with polynomial work in the classical programmable random oracle model with ideal base transfers and security with abort against one static malicious corruption. | [Source](random-ot/) · [Proof scope](random-ot/Verification.md) |
| [The One-Sided AND Complexity of Binary Inner Product](inner-product/Inner_Product.pdf) | The leading cost of perfectly private binary inner product is about 1.70951 one-sided AND calls per input bit, even with arbitrary interaction. | [Source](inner-product/) · [Proof scope](inner-product/Verification.md) |

## Three open problems

I welcome collaborators on the following questions. [Open an issue](https://github.com/guyz/papers/issues/new) with a construction, a counterexample, or a specific step you want to work on. For a proof correction, please include the paper, theorem and step. For a prior result, please include a reference and the assumptions it needs.

1. **How much storage does one secret bit need?** Give a perfect scheme using $2^{o(n)}$ bits in total for every monotone access rule on $n$ players, or prove an exponential worst-case lower bound. The [one-bit construction](one-bit-sharing/One_Bit_Sharing.pdf) gives an exponent of 0.464. Can several unwanted terms cancel together while every unauthorized group still learns nothing? [Discuss](https://github.com/guyz/papers/issues/new?title=Subexponential%20one-bit%20secret%20sharing%20-%20)
2. **Can communication track circuit size alone after setup?** Seek constant total communication per gate even for deep, narrow circuits over a fixed finite field. Require statistical security and guaranteed output against $t$ malicious parties among $3t+1$. Can successive layers share the cost of checking their work? [Discuss](https://github.com/guyz/papers/issues/new?title=Communication%20for%20deep%20circuits%20-%20)
3. **Which three-party tasks can be fair?** Given a finite table with a common Boolean answer, decide whether up to two colluders can be prevented from learning the answer and then withholding it from the honest players. Assume malicious-secure oblivious transfer. The [two-party criterion](two-party-fairness/Two_Party_Fairness.pdf) is a starting point. A first test case is $z\land(x\oplus y)$. [Discuss](https://github.com/guyz/papers/issues/new?title=Three-party%20fairness%20-%20)
