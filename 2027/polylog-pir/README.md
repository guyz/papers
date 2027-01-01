# Polylogarithmic Multi-Server PIR with and without Preprocessing

**Guy Zyskind** · University of Miami · [Paper](main.pdf) · [LaTeX](main.tex) · [Hexagon 2701.00951v1](https://hexagonmath.org/abs/2701.00951v1)

A client can retrieve one bit from replicated databases in a single round with perfect correctness and perfect privacy against every coalition of up to $p-1$ of the $p$ servers. The paper gives several ways to keep both client work and communication polylogarithmic while controlling how much work the servers do.

## One query with four server algorithms

Write $N$ for the database length in bits and $n=\max(4,\lceil\log_2 N\rceil)$. Fix $p\ge2$ servers and $0<\epsilon,\tau\le 1$. Put $\nu=\min\{\tau/12,1/(6(p+1))\}$ and $\nu_0=\tau/(6(p+1))$. In Theorems 1.1 and G.1 the following algorithms all give the same reply for each query.

| Server input and access | Setup work | Requests per batch | Online work per server for the whole batch |
|---|---|---|---|
| Original bits, random access | None | $q\le N^\nu$ | $O(N)$ word operations |
| Original bits, one sequential read | None | $q\le N^{\nu_0}$ | $O(N)$ word operations |
| $O(N)$-bit linear encoding, one sequential read | $O(N)$ word operations | $q\le N^\nu$ | $O(N/n)$ word operations |
| Polynomial-size linear encoding, nonadaptive bit probes | Polynomial in $N$ | One | $O(N^\epsilon)$ including address generation |

A word has $\Theta(n)$ bits. The three scans use $O(N^\tau)$ auxiliary bits. Building the linear encoding uses random access. Fresh independent requests have polynomial upload, download, randomness and client work in $n$ per request. Each request gets a separate reply, even when indices coincide. The query family can depend on $\epsilon,\tau$.

**What changed in this revision.** The [first GitHub version](https://github.com/guyz/papers/blob/ad63fc9c7d5016e9f689a59d12cb8a586ac93de3/2027/polylog-pir/main.pdf) gave an unspecified positive batch exponent for queries that also support polynomial storage. Appendix G gives a fixed batch range as the online exponent $\epsilon$ decreases. At $\tau=2/3$ one read of the linear encoding answers up to $N^{1/18}$ requests at two servers, $N^{1/24}$ at three and $N^{1/30}$ at four. Each formal term has two parts of the address at a common server. Keeping their contributions separate creates the matrix product for all requests. Packing the remaining sparse lists by the order of their original block positions keeps the query polynomial in $n$.

Sections 5–7 give the earlier interval proof, which also works on subcubes with scattered free bits. The simpler single-request bit bound there uses [Williams, Lemma 4.3 and Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=16).

## Point evaluation and explicit communication bounds

- **Theorem G.2, printed page 50.** A second choice of queries keeps all three scan bounds of G.1 and adds $2^{O_{p,\tau}(n/\log n)}$ bit operations for one unit answer. The polynomial-storage guarantee applies to G.1.
- **Theorem F.1, printed page 36.** A separate protocol uses $O_p(N/\log n)$ word operations in one sequential read of the packed original database for $2^{c n/\log n}$ requests and $2^{O_p(n/\log n)}$ extra bits. It retains subpolynomial unit-answer time. A linear encoding built in that time gives $O_p(N/n)$ online word operations. Its two-server communication is $O(n^{24.572})$ bits up and $O(n^{6.523})$ down, or $O(n^{37})$ up and $O(n^6)$ down, across both servers per request.
- **Theorem F.3, printed page 43.** For two servers the three scan rows also hold with a query independent of $\tau$ and explicit communication of $O(n^{157})$ bits up and $O(n^{48})$ down. This earlier route uses three address parts. The general result in G.1 gives no comparable explicit communication degrees.

## Distributed point functions

Section 8 gives XOR reconstruction under the $Q^2$ condition, meaning no two allowed coalitions cover all parties. The packed full-domain evaluation now covers the sum of up to $2^{c n/\log n}$ independently shared weighted points within the same total cost as one. Corollary G.3 gives three holders private against one the full vector of $q\le N^{1/24}$ weighted points in $O(N)$ word operations per holder with $O(N^{2/3})$ temporary bits beyond random-access output. It uses $q\,n^{O(1)}$ key bits. With four holders and privacy against one, F.3 allows the larger exponent $1/18$ at the same space bound.


## Comparison with earlier work

- [Bogner, Theorem 1](https://hexagonmath.org/pdf/2612.13370v1#page=1) gives two servers $O(n^6\log^4 n)$ total communication with no stated local computation bound. His communication exponent remains better than the explicit ones here. His masks and majority decoder are central to the new proof.
- [Quasi-Polylogarithmic Multi-Server PIR at the Cost of Two](https://hexagonmath.org/pdf/2612.02062v1#page=3) gives $2^{O_{p,\epsilon}((\log n)^2)}$ communication and client time. The general scan costs $O_{p,\epsilon}(N^{1+\epsilon})$, with a separate $N^{1+o(1)}$ two-server result. The new method combines polynomial communication in $n$ with a linear word count and batching at every fixed $p$.
- [Doubly-Efficient Multi-Server PIR, version 2](https://hexagonmath.org/pdf/2612.02388v2#page=3) gives the same quasi-polylogarithmic communication and client bound with polynomial storage and $O(N^\epsilon)$ online work. Theorem 1.1 here improves communication and client work for each fixed $\epsilon$. The earlier Theorem 1.2 retains a separate advantage for two servers. Its query and answer maps are independent of $\epsilon$, and it quantifies how the storage exponent grows. This paper makes neither guarantee.
- [Li](https://hexagonmath.org/pdf/2612.03534v1#page=6), [Liu](https://hexagonmath.org/pdf/2612.03547v2) and [Jo](https://hexagonmath.org/pdf/2612.04410v1) optimize point evaluation, upload or work after preprocessing under different response lengths or privacy assumptions. The scans use a binary specialization of [Lee's sparse tensor](https://arxiv.org/pdf/2612.07975#page=7). The simultaneous-read observation behind Appendix F goes back to Rosenberg, as explained by [Yao and Rivest](https://people.csail.mit.edu/rivest/pubs/YR78.pdf#page=2).

## Practical assessment

The results are asymptotic. At $N=2^{40}$ bits, the elementary two-server square-table protocol sends 256 KiB and receives 256 KiB in total without preprocessing. The explicit packed protocol in Appendix F falls back to a 128 GiB download there. Even $N^{1/18}$ permits only four requests at that size. These calculations give no practical speedup or communication saving.

## Reproduction

Run `./verify.sh` from this directory with Python 3.10 or later and Lean 4.37.1. The script uses the Python standard library and Lean's `Std`. Run `tectonic main.tex` to build the manuscript. See [the complete check output](verification.txt) and Appendix H for the exact scope of formal verification.

| Check | Coverage |
|---|---|
| [Batches.lean](Batches.lean) | Repeated owner, inheritance under irregular packet ordering, window changes, offset encoding, charged group bound and exponent slack |
| [test_batches.py](test_batches.py) | 296,674 owner assignments, 37,738 decoded slots, 4,000 passes with a prescribed cut, 87,296 cyclic entries and 31,800 rational exponent checks |
| [preliminary_test.py](preliminary_test.py) | 24 ordered one-mask expansions with a prescribed cut, including repeated incoming names, 1,864 transfers and 51,936 correction terms |
| [Batch.lean](Batch.lean) | Convolution for arbitrary finite lists of Laurent factors satisfying the stated support gap |
| [Tensor.lean](Tensor.lean) | The five-product identity on every tensor length subject to the two weight equalities |
| [Cut.lean](Cut.lean) | Pair identity, split shares, weighted arrivals, concatenation and the dot product identity for arbitrary lists of one-sided segments |
| [radix_test.py](radix_test.py) | Seven exact rational weight checks, small dyadic splits, cumulative degree and contraction exponents for the final schedule |
| [schedule_test.py](schedule_test.py) | Earlier two-shift schedule, 1,024 packed-mask cases and separate tensor counts |
| [trace_test.py](trace_test.py), [ordered_test.py](ordered_test.py) | 8,234 checkpoint lists over small interleaved machines, plus 128 two-producer vectors checked against direct expansion |
| [wide_test.py](wide_test.py) | Global coloring, 36 rotated contractions, 3,072 outputs using the same packed encoding three times, 758,352 address visits and parameter checks through dimension 100,000 |
| [Earlier proofs](earlier/) | Three unchanged modules from the earlier doubly efficient PIR work, rechecked for abstract privacy, contraction and retrieval statements |
| [fast_test.py](fast_test.py) | 3,948 batches, 21,057 coefficient comparisons, sparse lists, the forced majority choice and the endpoint collision |
| [forest_test.py](forest_test.py) | 5,120 comparisons on every database in a small domain, testing interpolation, projection and overlapping supports for an Alice branch |
| [cuts_test.py](cuts_test.py) | 240 generated support sequences with omitted and repeated batches, plus 289 layer-count checks |
| [circuit_test.py](circuit_test.py) | 1,873,152 scalar output comparisons across three circuit orientations, with 64 simultaneous binary instances and multiple answer destinations |
| [check.py](check.py), [stream_test.py](stream_test.py), [bounds_test.py](bounds_test.py) | Earlier finite identities, toy PIR and DPF privacy, stream composition and parameter bounds |
| [independent_handoff.py](independent_handoff.py), [independent_majority.py](independent_majority.py), [independent_grid.py](independent_grid.py) | Two-pass terms, tensor maps, exponent grids and packed coefficient comparisons |

The finite tests exercise individual components. Lean checks the statements listed in Appendix H. The overall protocol, asymptotic parameter choices and cost bounds rely on the written proofs.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
