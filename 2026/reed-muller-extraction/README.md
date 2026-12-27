# Reed–Muller Hashing Achieves the Shannon Rate for Bernoulli Sources

**Guy Zyskind** · University of Miami

Submitted to Hexagon on December 27, 2026, as `2612.09654`. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean proofs](Lean/) · [Verification guide](Verification.md)

How many nearly uniform bits can one extract with a fixed Reed–Muller parity-check matrix? For independent Bernoulli$(p)$ bits, [Pathegama and Barg](https://arxiv.org/pdf/2405.04406v2#page=8) proved vanishing relative entropy for output rates below $4p(1-p)$. They [asked](https://arxiv.org/pdf/2405.04406v2#page=9) whether the same family reaches binary entropy.

Theorem 1.1 gives **every rate below $h_2(p)$**. When the probability of a one is 0.1, the previous sufficient threshold is 0.36 and the Shannon limit is about 0.469. For instance, a sequence with 45 output bits per 100 input bits in the limit has total entropy deficit tending to zero.

The source law is fixed and memoryless. There is no side information. The matrix is deterministic and needs no seed. At length $n=2^m$ the full transform uses $mn/2$ XORs and $n$ bits of storage. The guarantee is asymptotic at a fixed positive gap to the limit. It gives no recommended block length for a particular error target.

## Proof and consequences

The proof adapts the [restriction and amplification strategy of Abbe and Sandon](https://arxiv.org/abs/2304.02509) to the distribution of a syndrome. First we control tests for a shift by a single column. A second-moment calculation under the output law then gives a bound on the distance to uniform. A final argument with signed measures on parallel slices makes this bound strong enough to control the entropy deficit of the entire output.

Section 5 derives strong secrecy for the nested Reed–Muller construction on the binary symmetric wiretap channel and vanishing block error on binary pure-state channels. The efficient running time above is for the extraction transform. The channel results use maximum-likelihood decoding and collective quantum measurements, respectively.

## Reproduction

Compile twice with `pdflatex main.tex` or run `tectonic main.tex`. The single-file source contains its bibliography. Page ii describes the author’s and model’s contributions under the [research paper guidelines](../../AGENTS.md). The question was identified through [CryptoFrontierAtlas](https://github.com/lhsxb8/CryptoFrontierAtlas/blob/main/data/questions/problems/reed-muller-shannon-intrinsic-randomness.json).

Run `./check.sh` for the 31 Lean theorems and the exact finite tests. The [verification guide](Verification.md) and Appendix A specify the statements that still depend on the mathematical proof in the paper.
