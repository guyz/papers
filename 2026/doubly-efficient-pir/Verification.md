# What the verification establishes

The formal results check individual steps of the proof in the paper. The main theorem still depends on mathematical arguments in the paper. In particular, the Lean files do not implement a procedure that compiles the entire PIR protocol from a database length and a time exponent.

## Ordered construction and individual passes

- **Ordered.orderedGap** proves the coefficient identity for arbitrary ordered blocks. It assumes the leading coefficients below the requested accuracy, a zero block at index zero, weakly increasing positions, and vanishing under the right padding of either branch of each difference. Each term uses the cut determined by its own index.
- **Majority.accuracy** proves the single-bit construction on every string of \(2k-1\) pairs of omission flags and arbitrary pads. The response replaces the constant and linear parts of a Boolean function in one position by their products with \(u\) and \(v\), respectively. A coefficient is evaluated by setting an omitted position to zero and summing over a retained position. The induction proves the result for any function constant on the required Hamming ball and then applies it to majority.
- **Short.shortGap** supplies the actual single-bit blocks to the ordered theorem, with arbitrary absolute pad positions. **Short.fits** proves the length bound \(d+2h-2\) for every legal index vector.
- **Pass.inversion** gives Boolean inversion on arbitrary lists of bits. **Pass.separate** cancels all coefficients of degree above \(s-h\) for a response with the stated accuracy. The proof does not assume distinct values of the input bits.
- **Intervals.coefficients** starts from a sum of products of actual masked majority responses. It proves the factorization of coefficients on two consecutive intervals, right padding, and the correspondence between absolute positions and Boolean omission flags. At each step it uses \(d+2h-2\le s\) to verify that the first interval and the remaining suffix fit. **Intervals.maskedSplit** proves the pass identity for this response for arbitrary bits, pad functions and positive accuracy. The paper gives the efficient enumeration of its words and the implementation of the two outputs by separate servers.

## Privacy

**PadTape.tapePermutation** proves that translating each successive bit of the tape by a function of the preceding state is invertible at every fixed length. **Coalition.sameView** constructs an inverse pair of maps matching random tapes across two executions with the same initial view.

**Coalition.identicalLaw** counts arbitrary tests on the final visible states over all pad tapes and all equally likely initial samples, with multiplicity. The hypothesis is equality of the initial view distributions as sums against every natural-valued test. The public list of steps may change the visible endpoints from step to step. At each step the visible update must use only the current view and the visible output bits. If both endpoints are visible, the current view must determine the shift. The proof in Section 5 establishes the initial distribution from the inner PIR and uniform XOR sharing. The paper identifies the actual query updates with these abstract steps.

## Evaluation and decoding

**Slots.exactContraction** equates the full distributive expansion and the upward calculation in a finite tree. It uses the additive and distributive laws listed in Slots.Ops. A fork passes the same parent name to all its children. Terminal query bits and empty products are different constructors. The argument for the size of a root’s record support is on paper.

**Lookup.retrieve** proves the fixed XOR calculation on a duplicate-free list containing the requested address. It assumes the weighted kernels have the desired point coefficients. **Decode.decode** expands the inner block identities and the XOR shares. It assumes that each expanded term on each record equals its weighted lookup sum. The identity for all passes and the efficient assignment to servers are proved in the text.

**Decode.onePass** proves retrieval for one masked majority separation per expanded term. It derives the term identity under the fit condition, for any positive accuracy and arbitrary pads. It expands each block into separate answer and coefficient-share bits. Each term contributes two functions on records. It proves the XOR of their database sums is the requested bit. This algebraic calculation permits a general record-dependent kernel and a singleton address space. The paper establishes which server can evaluate each contribution, how records select addresses and how to do so at the claimed cost.

## The recursion in Theorem 3.2

**Budget.total** checks the summation step by a discrete potential. The scale at height \(j\) is \(S=2^j\). A leaf has scale 1 and costs at most its budget. A node of scale \(2s\) with budget \(t\), combined child budget \(m\), and local charge \(x\) satisfies

\[
 8sm\le (8s+1)t,\qquad 2sx\le t.
\]

For a forest of scale \(S\), budget \(t\) and total cost \(y\), the invariant is \(Sy+3t\le4St\). Thus \(y\le4t\). Shorter branches can be raised to the same scale at zero local cost.

To relate this to the text, assign height \(j\) to a node on a longest downward path of \(j\) edges to a leaf. The internal ratio there exceeds \(R_0^{(10/9)^{j-1}}\). With \(R_0\) sufficiently large, the factor \(2r^{-1/10}\) is at most \(1/(4\cdot2^j)\) uniformly in \(j\). The local logarithmic charge per unit of budget is \(O(r^{-1/10}\log(2r))=O(2^{-j})\). Scale the budgets by one common integer to absorb this constant and the linear leaf charges. As in the paper, the logarithms at leaves are charged to their parents. A root that is a leaf is handled separately. These local estimates and the separate work induction are proved on paper.

## The cutoff in Appendix A

For arbitrary predicates on the slots, **Cutoff.existsCut** and **Cutoff.unique** show that each feasible positive rank determines exactly one active detecting slot. **Cutoff.inPrefix** shows that cutting at this index takes precisely the first \(r\) such slots. **Cutoff.noFrozen** excludes an inactive slot. This checks the local rule for one split. The global correspondence between histories and records uses the other arguments in Appendix A.

## Independent Lean proofs

Claude Fable 5.2 wrote Review.lean during its mathematical review. It uses only Lean’s standard library.

- **Review.Layer.layers** proves the symmetric identity in Appendix A for any Boolean coefficient function and positive cutoff. **pascal_binomial**, **aw_binomial**, **bw_binomial**, **aw_range** and **bw_range** in the same namespace give the weight formulas and their supports.
- **Review.Digits.complement**, **low_high**, **gap_low**, **high_only** and **degree_fits** give the bit-weight and degree calculations used in Lemma 3.1 and Appendix B. These are integer calculations. The finite-field construction and interpolation remain mathematical arguments in the paper.
- **Review.Arith.split** proves the split inequalities and the contraction in Appendix A. **Review.Arith.firstPass** proves the length and shrinkage inequalities in Section 5.2. **Review.Arith.treeCost_closed** solves the recurrence for the sum in Lemma 6.2.
- **Review.Views.coupling** works with each server’s string of bits and a fixed schedule of local appends and pairwise masks. Given two states agreeing on the visible servers, it builds a bijection of random tapes preserving all their final strings. This separately checks the privacy step in a concrete state model. The setup from the inner PIR and the choice of public schedule are justified in the paper.

## Reproduction

Run **sh check.sh** in the extracted directory with the pinned Lean toolchain and Python 3.10 or newer. The script compiles the modules in a fresh temporary directory and replays their declarations with Lean's kernel. It then exports every named theorem in these files together with the dependencies of its proof. The Lean kernel and Nanoda check the export. Nanoda permits only propext, Classical.choice and Quot.sound and rejects other axioms. The count in its output includes standard-library dependencies. The Python programs check finite examples, including the row polynomial. The independent enumerator in review/checks.py retains repeated words. The enumerator in verify.py cancels equal pairs. The comparison program checks agreement after cancellation for 48 choices of parameters. In the four-position example, nine occurrences give seven surviving words.
