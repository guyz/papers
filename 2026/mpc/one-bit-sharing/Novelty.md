# Comparison in the one-bit model

The measure is the sum of binary share lengths, with a one-bit secret, exact recovery and perfect privacy against every unauthorized coalition. The policy and all auxiliary tables are public and may be arbitrarily large.

* [Applebaum, Beimel, Farràs, Nir and Peter](https://eprint.iacr.org/2019/231) and [Applebaum and Nir](https://eprint.iacr.org/2021/470) develop earlier general constructions. The latter give the $1.5^{n+o(n)}$ bound.
* [Nir, ECCC TR26-146, revision 1](https://eccc.weizmann.ac.il/report/2026/146/) gives the closest comparison in Theorem 1.5. His unrestricted one-bit exponent is 0.494. His scalar linear upper bound has exponent 0.5. His Section 1.3 discusses a conditional improvement below 0.491 from optimal low upslices. The present theorem uses no such assumption. The leading base-two logarithm in the unconditional upper bound falls by $0.030n$.
* [Applebaum and Arkis](https://eprint.iacr.org/2018/001) study amortization. A normalized bound for a long vector leaves open the cost of a single bit.
* [Beimel and Nir](https://eccc.weizmann.ac.il/report/2026/213/) study multislice gates in monotone computation. The selector here carries arbitrary child distributions and is charged for transmitted alphabets and random seed masses. It supplies no small public circuit or formula for those distributions.
* [Grolmusz](https://www.cs.utexas.edu/~danama/courses/codes/grolmusz.pdf) is precedent for modular intersection tests. [Blackwell](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-p.pdf) is precedent for steering two cumulative costs by a quadratic potential.

The contribution is exact conditional selection via a change of measure indexed by acyclic sets, combined with a recursive cover and projection cost analysis for all monotone policies. Searches through December 15, 2026 checked general and nonlinear sharing, small secrets, upslices, projection and matching-vector techniques, and work citing the recent upper bound. No equal or stronger bound in this model was located in the sources examined. Priority is subject to normal search and indexing limitations.
