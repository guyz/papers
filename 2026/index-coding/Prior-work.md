# Comparison with prior work

This comparison records the scope of the literature search as of December 30, 2026. The question is which results already apply with the same side information, encoder degree, field, block length, decoding freedom and error criterion.

## What changes in each theorem

| Result | Closest source | Common ingredients | Additional conclusion in this paper |
| --- | --- | --- | --- |
| Ordinary graphs, Theorem 1.1 | [Mergen, Theorem 1 and pp. 5–6](https://github.com/gokhanmergen/gokhanmergen.github.io/blob/b80d82f7d14a859c49655d44a8ff724b40134bff/agentic-information-theory/papers/linear-nonlinear-coding-gaps.pdf) | Modular graphs and an affine binomial filter valid in every competing characteristic. Mergen also mentions small average error for linear codes. | The encoder can be polynomial of degree up to a constant times the logarithm of the number of vertices. The lower bound holds at every sufficiently large size for any fixed average symbol error below one half. |
| Binary degree hierarchy, Theorem 1.2 | [Li, Theorem 2.4 and Proposition 3.1](https://hexagonmath.org/pdf/2612.10899v1) | An odd-cycle quadratic identity and a common hidden offset in each block | Recursion propagates one offset through overlapping restrictions. The degree bound counts unions of leaf supports. This gives matching exponents at powers of two and separates cubic from quartic encoding with arbitrary decoding. |
| Linear length, Theorems 1.3 and 5.1 | [Li, Proposition 4.1 and §6](https://hexagonmath.org/pdf/2612.10899v1#page=10) | The same binary instance, perturbations invisible to a receiver and a linear encoder mixing copies over any field | The dimension count improves the previous lower bound by an asymptotic factor of two. A single-copy schedule improves the previous upper bound by a factor asymptotic to $k$. The two bounds agree to relative error $O(1/k)$. |

Mergen's public preview identifies itself as pages 1–8 of a 19-page paper plus the references. The link above pins a publicly accessible copy. The comparison uses the theorem statement, proof material and descriptions of later remarks available there. The remaining pages were unavailable for review.

## Related models and methods

* [Lubetzky and Stav](https://arxiv.org/abs/0806.1919) use modular intersections to separate nonlinear encoding from scalar linear coding. [Blasiak, Kleinberg and Lubetzky](https://arxiv.org/abs/1108.2489) amplify linear gaps with lexicographic products. [Sharififar, Sadeghi and Aboutorab](https://arxiv.org/abs/2102.01526) give an optimal-rate separation on 36 messages. Their linear restrictions do not impose a converse on every higher-degree encoder.
* [Riis and Gadouleau, §5.2](https://doi.org/10.1016/j.ic.2019.03.004) study polynomial functions in a term model, with degree bounds on coding and decoding as fields grow. Theorem 1.1 permits arbitrary decoders and holds on a fixed binary alphabet as well as over every other finite field.
* [Lee, Dimakis and Heath](https://arxiv.org/abs/1501.00077) and [Byrne and Calderini](https://arxiv.org/abs/1506.00785) give linear characterizations for coded side information. A minrank expression still leaves the task of estimating it for a particular family.
* [Ellis](https://arxiv.org/abs/1003.2960) considers irredundant Boolean subcubes allowing all choices of fixed positions. Our positions must be cyclic intervals. [Edgar's closed syncmers](https://peerj.com/articles/10805.pdf#page=6) supply the rule for finding a sparse set of short boundary words. The window construction needs many completions with one marked start, followed by an assignment of every label to a translated group.
* [Ben Daniel](https://hexagonmath.org/abs/2612.02324) studies joint success in lossy index coding. [Nunley](https://hexagonmath.org/abs/2612.05482) studies finite attainment at rate three. [Bergamo](https://hexagonmath.org/abs/2612.11198) treats a different graph on folded cubes. These criteria and instances differ from the polynomial degree constraint and the cyclic restriction family.

## Search scope and open questions

The search covered web and arXiv results, references in the closest papers, and a snapshot of 14,081 distinct Hexagon records screened by title and abstract. Search terms combined index coding and network coding with polynomial degree, algebraic degree, quadratic and cubic encoding, arbitrary decoders, vector-linear rate, small error, modular intersections, coded side information, cyclic windows, private points and irredundant subcubes. Candidate papers were compared at the level of the stated results and, where available, their proofs.

The search found no earlier statement of the three extensions under the hypotheses above. This is evidence for novelty, subject to the preview limitation and the possibility of unindexed or differently phrased results. The exact finite value in Li's first question, his second question on unrestricted encoding and the cubic exponent with arbitrary decoders remain open in this paper.
