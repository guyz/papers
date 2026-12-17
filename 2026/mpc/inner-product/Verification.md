# What the verification establishes

[InnerProduct.lean](Lean/InnerProduct.lean) proves the finite bounds and the two limits in Theorem 1.1 of [the paper](Inner_Product.pdf). The results concern the worst-case number of one-sided AND calls with perfect passive security. They give existence of the protocols without a bound on the time needed to find the matrices or evaluate local functions.

Run the checks from the distribution root.

```sh
sh check.sh
```

The proof imports `Mathlib` with Lean 4.36.0 and Mathlib revision [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The theorem names below are in the namespace `OneSided`. The axiom checks for the main statements report only `propext`, `Classical.choice` and `Quot.sound`.

The package omits the build cache. The first run uses Lake to obtain the pinned dependencies and Mathlib cache. Use the standard Lean distribution with `leanchecker`, `leanexport` and `nanoda_bin`, and Python 3.10 or newer with assertions enabled.

The script runs the finite examples, builds the proof in a fresh temporary directory with warnings treated as errors, and verifies the axiom reports for the 28 named declarations at the end of the source. It replays the module with `leanchecker -v`. It then exports the 28 declarations together with their transitive dependencies and checks the export with `leanchecker --from-export` and the independent Nanoda kernel. Nanoda rejects any axiom outside the three listed above.

## Main statements

For $m\ge1$ and $C=\log_2(3/2)$ the checked bounds are

$$
\frac{\log_2(2^m+1)-1}{C}
\le T(m)\le L(m)\le
\frac{m+\tfrac32\log_2 m+20}{C}+3.
$$

| Mathematical quantity or statement | Lean declaration |
| --- | --- |
| The minimum $T(m)$ over the worst-case costs of secure programs | `worstCost`, `worstCost_attained`, `worstCost_minimum` |
| The minimum $L(m)$ over single layers | `layerCost`, `layerCost_attained`, `layerCost_minimum` |
| Finite lower and upper bounds on $T(m)$ | `worstCost_bounds` |
| Comparison $T(m)\le L(m)$ | `worstCost_sandwich` and `treeCost_sandwich` |
| Finite upper bound on $L(m)$ | `cost_bounds` |
| Limits of $T(m)/m$ and $L(m)/m$ at infinity | `worstCost_limit` and `layerCost_limit` |

The finite formulas use equivalent natural logarithms. The limits use `1 / Real.logb 2 (3/2)`. The attainment theorems also cover zero input length. No protocol, code, covering map or numerical certificate is assumed in the bounds or limits.

## Model and execution

`Tree` is an inductive type of finite protocols. A public message node specifies the sender and a local Boolean function. An AND node takes one local bit from each party and appends their product only to Alice's state. A leaf gives Alice's output. The public path specifies senders, message bits, call positions and termination. All histories available to a party can influence its next action. There is no common bound on the number of public bits across all protocols.

Lean begins with this binary syntax. The interpretation of arbitrary finite messages by binary strings is the usual model convention. At fixed input length, finite tapes and termination give only finitely many reachable messages. Each can be encoded at the corresponding node with a distinct fixed-length bit string. This preserves the views up to deterministic recoding and leaves the AND count unchanged.

`Protocol.Secure` uses independent finite private tape supports, each with positive normalized real weights. Correctness holds on every input and tape pair. The binary answer is represented by the sign $(-1)^{x^\top y}$ in `Geometry.W`. At each fixed Alice record, `privateA` requires equality of probabilities of every transcript and answer vector when the inner product agrees. At each fixed Bob record, `privateB` requires equality of transcript probabilities for all Alice inputs. A record is the party's input and tape.

The proof works through a broader public-transcript description, `Protocol`. Two local checks and the AND equations must characterize execution, and Alice's gate inputs are causal in the earlier answers. `Tree.causal` and `Tree.execution_iff` derive these properties for concrete programs. `Tree.lower` states the lower bound directly with tape laws, correctness and privacy as hypotheses.

A tree may contain unreachable paths that exceed the actual cost. `Tree.Uses` bounds the count `Tree.calls` only for paths returned by `Tree.execute`. `Tree.restore_run` recovers padded answers from the shorter vector. `Tree.shorter_execution` verifies the shortened execution law and `Tree.clip_secure` verifies preservation of security. Thus `Tree.lower_of_uses` proves $2^m+1\le2(3/2)^q$ for every secure tree using at most $q$ calls on each record pair. In particular, the proof applies even when different inputs terminate at different depths.

The four minima obey

$$
\texttt{andCost}\le\texttt{worstCost}\le\texttt{treeCost}\le\texttt{layerCost}.
$$

Here `andCost` minimizes over the broader transcript representation, and `treeCost` minimizes the syntactic call budget. `Tree.execute_layer`, `Tree.decode_layer` and `Tree.layer_secure` realize the layer as an actual sequence of tree operations. The comparison and limits use these inequalities without assuming equality of the four finite costs.

## Section 3 · Lower bound

1. `Marks.sumR`, `Marks.sumL` and `Marks.sumK` normalize the mark distribution and the two predictions. `Protocol.replay_iff` proves that passing the two local tests is equivalent to the actual run and a nonzero mark probability. `Protocol.unique_answers` proves uniqueness of the reconstructed answer vector. `Protocol.cost` proves the squared likelihood identity in Equation (3.2).
2. `Geometry.ortho`, `Geometry.energy` and `Geometry.rectangle` prove the input area bound by character orthogonality. The paper uses the equivalent dimension argument. `Protocol.dimension` applies the result to every marked description using replay and correctness.
3. `Geometry.fiber` accounts for the zero row. `Protocol.left_view_cover` and `Protocol.right_view_cover` compare the surviving records with full views. `Protocol.alice_bound` and `Protocol.bob_bound` derive both inequalities in Equation (3.3) from fixed-tape privacy.
4. `finite_box` and `Protocol.description_bound` prove Lemma 3.4, including the case of zero surviving mass. The formal sums run over every mark string. Impossible descriptions carry zero true mass but may have positive predictions. Consequently `Protocol.marked_total`, `Protocol.budgetA_total` and `Protocol.budgetB_total` each give exactly $2^m(2^m+1)$. The paper restricts the prediction sums to realizable descriptions and uses inequalities. `Protocol.lower` combines the sums by Cauchy–Schwarz and `Feasible.lower_log` takes logarithms.

## Section 4 · Upper bound

1. `Upper.fixed_count` and `Upper.many_good` prove the lower bound on the number of good supports for some binary matrix. Lean counts maps satisfying the sum constraint and uses translations of two columns to enforce independence. The paper draws independent columns and prescribes the last one. Both yield at least $\binom qk/(2\cdot 2^k)$ good sets.
2. `Upper.onto_of_many` proves the translation covering argument, including the surjective linear map from a quotient. It assumes $q>0$ and at least $q2^m$ distinct points.
3. `Upper.absorb` and `Upper.protocol_of_code` verify the construction. For two Bob inputs giving the same inner product, the difference of the unmasked forms vanishes on the kernel restricted to Alice's chosen coordinates. It therefore factors through the mask map there. Translating Bob's seed by this factor matches every answer vector. The paper expresses the same property as uniformity subject to parity. `Upper.seed_card` counts the uniform seeds, and `Protocol.oneLayer_secure` converts a seed permutation into fixed-tape privacy.
4. `Upper.finite_upper` proves the sufficient binomial inequality in Equation (4.1). `Upper.binomial_mass`, `Upper.enough`, `Upper.logarithmic` and `Upper.layer_upper` give the explicit bounds for all positive input lengths. The statements are existential and use no time bound.

Important Mathlib inputs include `Fintype.prod_sum`, `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `AddSubgroup.card_ker_mul_card_of_surjective`, `Submodule.finrank_quotient_add_finrank`, `LinearMap.exists_leftInverse_of_injective`, `LinearMap.liftOfSurjective`, `LinearMap.exists_extend`, `Real.log_le_log`, `Nat.sInf_mem`, `Nat.sInf_le` and `Real.isLittleO_log_id_atTop`.

## Finite examples

[tests.py](tests.py) runs separately with Python 3.10 or newer. It enumerates the input and tape pairs and all possible mark strings using exact rational arithmetic.

| Protocol | Executions | Distinct descriptions | Marked executions |
| --- | ---: | ---: | ---: |
| A single call | 4 | 3 | 6 |
| Four calls with an adaptive public message | 64 | 92 | 256 |
| A six-call layer for three-bit inputs | 128 | 446 | 2,048 |

The tests check correctness, both view laws, the Cartesian supports, mark probabilities, the view inequalities and the final estimate. They use normalized probabilities. These examples illustrate the arguments. The proofs for all input lengths are in Lean.
