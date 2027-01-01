# Exact Arithmetic PIR and Additive Point Functions over Fixed Finite Abelian Groups

**Guy Zyskind** · University of Miami · [Manuscript](main.pdf) · [LaTeX](main.tex) · [Lean](Arithmetic.lean) · [Hexagon 2701.00950v1](https://hexagonmath.org/abs/2701.00950v1)

A client retrieves a record from a replicated database over any fixed finite abelian group. The servers form integer linear combinations of records. The client reconstructs by adding integer multiples of the answers. This linear decoder also gives additive distributed point functions. Retrieving the bits separately would require the client to handle carries.

Write $n=\max(4,\lceil\log_2 N\rceil)$ for $N$ records. For every fixed $k\ge2$ servers the protocol is one-round, exact and perfectly private against any $k-1$ servers. Upload and download are each polynomial in $n$ per request. The polynomial degrees can depend on the group and the other fixed parameters.

| Result | Work per server or holder |
|---|---|
| Theorem 1.1, first family | $2^{O(n/\log n)}$ bit operations per unit answer or $O(N/\log n)$ word operations for one packed scan without preprocessing. Up to $2^{c n/\log n}$ requests share this scan. |
| Theorem 1.1, second family | $O(N^\epsilon)$ online bit operations for one request with polynomial storage and setup for any fixed $\epsilon>0$. |
| Both families | For some $\nu>0$, a batch of $N^\nu$ requests costs $O(N)$ word operations on the original data or $O(N/n)$ on a linear encoding of $O(N)$ bits, with $O(N^\tau)$ scratch for prescribed $\tau>0$. |
| Theorem 1.2 | For a fixed corruption family where no two allowed sets cover all parties, additive point functions have polylogarithmic keys, subpolynomial point evaluation and $O(N/\log n)$ word operations for full-domain output. |
| Theorem A.1, two servers | A separate construction answers up to $N^{1/18}$ requests in $O(N)$ random-access word operations on raw records or $O(N/n)$ in one sequential read of a linear encoding, with $O(N^{2/3})$ scratch. |

## Relation to prior work

[Li](https://hexagonmath.org/abs/2612.03534v1) obtains quasi-polylogarithmic additive keys at fixed parameters and treats the dependence on group size separately. [Wang](https://hexagonmath.org/abs/2612.01306v1) treats uniform arithmetic circuits across finite fields. [Integer decoding](https://hexagonmath.org/abs/2612.11611v1) works with a single reply element per server and universal queries. Here the arithmetic is exact and the communication is polylogarithmic for each fixed group. Neither a bound uniform in the exponent of the group nor a practical speedup is claimed.

The proof uses [Bogner's masks](https://hexagonmath.org/abs/2612.13370v1), Li's prime-field lemma and divisibility argument, and the [binary PIR paper](https://github.com/guyz/papers/blob/ad63fc9c7d5016e9f689a59d12cb8a586ac93de3/2027/polylog-pir/main.pdf). A pair of masks that agree modulo $p$ support different exact calculations over $\mathbb Z/p^a\mathbb Z$. Each correction can be computed at a single server and contributes a factor of $p$. A surviving term therefore changes mask tables at most $a-1$ times. For components of smaller order, reduce every stored linear transform to the component precision.

## Reproduction

Use pdfLaTeX three times on the self-contained main.tex. The [verification script](verify.sh) requires Python 3.11 or newer, NumPy, Elan and the pinned Mathlib. With a fresh project run

~~~sh
lake exe cache get
sh verify.sh
~~~

An existing Lake project at the pinned versions can supply the dependencies via `sh verify.sh /absolute/path/to/project`. [Run log](verification.txt) · [Checksums](SHA256SUMS)

- [Local algebra](check.py) and [stress tests](stress.py) check absorption, fusion, majority, coupled shifts, signs and ordered composition.
- [Independent checks](independent.py) test 6,048 instances of simultaneous absorption with an existing deferred polynomial and 672 signed recoveries.
- [Restart example](restart.py) follows marked terms through a fresh two-slot walk over six rings. The 144 recombined coefficients include 57 nonzero marked contributions. The test uses a projection valid for two copies and evaluates the unmarked branch directly.
- [Small protocol](toy.py) checks 1,280 unit identities, database answers and four-holder point evaluations on four-bit addresses across five rings. This example needs no restart.
- [Lean](Arithmetic.lean) verifies the local commutative-ring statements in Appendix B. Privacy, the full algorithm, the circuit restrictions, interpolation and resource estimates rely on the written proofs. The tests are finite checks of parts of the construction.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
