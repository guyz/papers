# Comparison in the one-bit model

The measure is the sum of binary share lengths, with a one-bit secret, exact recovery and perfect privacy against every unauthorized coalition. The policy and all auxiliary tables are public and may be arbitrarily large.

* [Applebaum, Beimel, Farràs, Nir and Peter](https://eprint.iacr.org/2019/231) and [Applebaum and Nir](https://eprint.iacr.org/2021/470) develop earlier general constructions. The latter give the $1.5^{n+o(n)}$ bound.
* [Nir, ECCC TR26-146, revision 1](https://eccc.weizmann.ac.il/report/2026/146/) gives the closest comparison in Theorem 1.5. His unrestricted one-bit exponent is 0.494. His scalar linear upper bound has exponent 0.5. His Section 1.3 discusses a conditional improvement below 0.491 from optimal low upslices. The present theorem uses no such assumption.
* The [first version](https://github.com/guyz/papers/tree/mpc-v1/2026/mpc/one-bit-sharing) proved 0.464. One random bit now protects all accessible entries of a forbidden coalition. This lets a single function per right column combine the keys for all syndromes. The new upper exponent is $\log_2(9/7)<0.362571$.
* [Applebaum and Arkis](https://eprint.iacr.org/2018/001) study amortization over long secrets. [Beimel and Nir](https://eccc.weizmann.ac.il/report/2026/213/) charge for a monotone formula. The single-bit model here permits arbitrary public tables, with no assertion about the cost of representing or evaluating them.
* [Grolmusz](https://www.cs.utexas.edu/~danama/courses/codes/grolmusz.pdf) is precedent for the modular intersection tests used in the conditional sampling argument.
