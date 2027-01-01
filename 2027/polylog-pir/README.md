# Polylogarithmic Multi-Server PIR with and without Preprocessing

**Guy Zyskind** · University of Miami · [Paper](main.pdf) · [LaTeX](main.tex)

A client can retrieve one bit from replicated databases in a single round with perfect correctness and perfect privacy against every coalition of up to $p-1$ of the $p$ servers. The paper gives several ways to keep both client work and communication polylogarithmic while controlling how much work the servers do.

## One query with three server algorithms

Write $N$ for the database length in bits and $n=\max(4,\lceil\log_2 N\rceil)$. Fix the number $p\ge2$ of servers. Upload, download, client time and client randomness are each polynomial in $n$ per request. For the first protocol, Theorem 1.1, the following options give the same reply at fixed parameters.

| Server input | Setup work | Online work per server | Scope |
|---|---|---|---|
| Original database | None | $O(N)$ operations on $\Theta(n)$-bit words | One sequential read for up to $N^\nu$ independent requests in total |
| $O(N)$-bit linear encoding | $O(N)$ word operations | $O(N/n)$ word operations | One sequential read for the same batch |
| $N^{O(1)}$-bit linear encoding | Polynomial in $N$ | $O(N^\epsilon)$, including address generation | One request, nonadaptive random bit probes and fixed XORs |

Here $\epsilon,\tau>0$ are chosen before fixing the query. The first two options use $O(N^\tau)$ temporary bits. The batch exponent $\nu>0$ depends on the parameters and can be extremely small. Communication grows with the number of requests. On the original database the bound allows constant work per bit. Reading the bits alone costs only $O(N/n)$ word operations. A single raw request also has a quasilinear bit-time proof via [Williams, Lemma 4.3 and Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=16), independent of the new circuit.

## Point evaluation and packed scans

**Theorem F.1, printed page 36.** The second protocol handles one unit vector in $2^{O_p(n/\log n)}$ bit operations. It also handles an entire batch of $2^{c n/\log n}$ requests in one sequential read of the original packed database. This takes $O_p(N/\log n)$ word operations and $2^{O_p(n/\log n)}$ extra bits. A linear encoding built in that time costs $O_p(N/n)$ word operations online. The same queries support the two scan bounds of the first protocol for a larger $N^\nu$ batch. Only the first protocol has the polynomial-storage $O(N^\epsilon)$ online guarantee.

For two servers the second protocol uses **$O(n^{24.572})$ bits up and $O(n^{6.523})$ down** across both servers per request. A second option uses $O(n^{37})$ up and $O(n^6)$ down. The schedule in Section F.5 uses a single mask space across seven shifts. It counts small and large powers differently and sets aside high incoming powers during early grouping. The complete coverage of its exponent checks is in [radix_test.py](radix_test.py).

## How many requests can share one scan?

**Theorem F.3, printed page 43.** With two servers, a third protocol gives an explicit tradeoff. For fixed $0<\tau\le1$, use $O(N^\tau)$ temporary bits per server and put $\nu=\min(\tau/12,1/18)$. A batch returns a separate answer to every request, even if several requests ask for the same bit.

| Representation | Access per batch | Requests per batch | Word operations per server for the whole batch |
|---|---|---|---|
| Original bits | Random access | Up to $N^\nu$ | $O(N)$ |
| Original bits | One sequential read | Up to $N^{\tau/18}$ | $O(N)$ |
| $O(N)$-bit binary linear encoding | One sequential read | Up to $N^\nu$ | $O(N/n)$ |

Building the encoding costs $O(N)$ word operations with random access. At $\tau=2/3$ a single read of the encoding suffices for $N^{1/18}$ requests. The server stores the linear transform of each database matrix once. Different requests occupy different columns of the other input to the same matrix product. The costs of the larger query dictionaries are substantial. Per request the bounds are $O(n^{157})$ bits up and $O(n^{48})$ down.

Section 8 gives XOR distributed point functions for adversary structures in which no two allowed coalitions cover all parties. Theorem F.3 also gives a four-party scheme private against one holder. It evaluates the XOR of $q\le N^\nu$ weighted points over the entire domain in $O(N)$ word operations per holder, with random access to its output array.

## Comparison with earlier work

- [Bogner, Theorem 1](https://hexagonmath.org/pdf/2612.13370v1#page=1) gives two servers $O(n^6\log^4 n)$ total communication with no stated local computation bound. His communication exponent remains better than the explicit ones here. His masks and majority decoder are central to the new proof.
- [Quasi-Polylogarithmic Multi-Server PIR at the Cost of Two](https://hexagonmath.org/pdf/2612.02062v1#page=3) gives $2^{O_{p,\epsilon}((\log n)^2)}$ communication and client time. The general scan costs $O_{p,\epsilon}(N^{1+\epsilon})$, with a separate $N^{1+o(1)}$ two-server result. The new method combines polynomial communication in $n$ with a linear word count and batching at every fixed $p$.
- [Doubly-Efficient Multi-Server PIR, version 2](https://hexagonmath.org/pdf/2612.02388v2#page=3) gives the same quasi-polylogarithmic communication and client bound with polynomial storage and $O(N^\epsilon)$ online work. Theorem 1.1 here improves communication and client work for each fixed $\epsilon$. The earlier Theorem 1.2 retains a separate advantage for two servers. Its query and answer maps are independent of $\epsilon$, and it quantifies how the storage exponent grows. This paper makes neither guarantee.
- [Li](https://hexagonmath.org/pdf/2612.03534v1#page=6), [Liu](https://hexagonmath.org/pdf/2612.03547v2) and [Jo](https://hexagonmath.org/pdf/2612.04410v1) optimize point evaluation, upload or work after preprocessing under different response lengths or privacy assumptions. The scans use a binary specialization of [Lee's sparse tensor](https://arxiv.org/pdf/2612.07975#page=7). The simultaneous-read observation behind Appendix F goes back to Rosenberg, as explained by [Yao and Rivest](https://people.csail.mit.edu/rivest/pubs/YR78.pdf#page=2).

## Practical assessment

The results are asymptotic. At $N=2^{40}$ bits, the elementary two-server square-table protocol sends 256 KiB and receives 256 KiB in total without preprocessing. The explicit packed protocol in Appendix F falls back to a 128 GiB download there. Even $N^{1/18}$ permits only four requests at that size. These calculations give no practical speedup or communication saving.

## Reproduction

Run `./verify.sh` from this directory with Python 3.10 or later and Lean 4.37.1. The script uses the Python standard library and Lean's `Std`. Run `tectonic main.tex` to build the manuscript. See [the complete check output](verification.txt) and Appendix G for the exact scope of formal verification.

| Check | Coverage |
|---|---|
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

The finite tests exercise individual components. Lean checks the statements listed in Appendix G. The overall protocol, asymptotic parameter choices and cost bounds rely on the written proofs.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
