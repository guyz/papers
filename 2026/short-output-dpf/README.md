# Two-Party Distributed Point Functions with Short Output Shares

Guy Zyskind · University of Miami

[Paper](main.pdf) · [LaTeX](main.tex) · [Hexagon 2612.03749v2](https://hexagonmath.org/abs/2612.03749v2) · [Lean proofs](lean/) · [Numerical checks](checks/)

A dealer shares a point function between two parties. Either key alone perfectly hides the point and the payload bit. On a public input, each party sends a string and the decoder tests equality. This allows short outputs without requiring the additive reconstruction used for summing shares against a database.

## Results

Write $w=\lceil\log_2(N+1)\rceil$ for a domain of $N$ points and one hidden zero function. Lengths are per party.

| Output length | Key length | Result |
| --- | --- | --- |
| One bit on either side | At least $N$ bits on both sides | Theorem 1.2 |
| Three symbols | $O(w\log w)$ bits | Theorem 1.1 |
| $r\ge 2$ bits | $O(w+(w/r)\log(2w))$ bits | Theorem 1.1 |
| $C\log w\le r\le w/\log w$ bits | $w+O((w/r)\log(2+w/r^2))$ bits | Theorem 1.3 |
| $O(w/\log w)$ bits | $w+1$ bits, optimal when $N+1=2^w$ for the stated range of budgets | Theorems 1.4 and 6.3 |

The last two rows are asymptotic. The dense construction in Section 6 also permits $w$ bits per key when the number of targets leaves enough unused addresses. Its indexing table is polynomial in $w$ but can be large. The bounds concern communication. No practical speedup over sharing the address by XOR is claimed.

Theorem 1.5 relates constant expected output length at every input and logarithmic keys to the existence of polynomially many induced matchings of linear size in a Ruzsa–Szemerédi graph. It allows unrestricted public tables. It does not settle the graph question or give a fixed alphabet with logarithmic keys.

Compared with the [December 2026 version](https://hexagonmath.org/2612.03749v1), this revision adds Theorems 1.3–1.5 and Sections 5–8. The bounds for three symbols and a binary alphabet retain their original theorem numbers.

## Reproduction

From this directory run pdfLaTeX three times with shell escape disabled. The manuscript is self-contained.

~~~sh
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
~~~

Install Lean through elan, Git and Python 3. Run the following from this directory.

~~~sh
(cd lean && lake exe cache get)
python3 lean/check.py
for p in check offset_check dense_check slots_check repair_check parameters_check; do
    python3 -B "checks/$p.py" || exit 1
done
~~~

The [manifest](lean/lake-manifest.json) pins Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with Lean 4.36.0. An existing Lake project with the same revisions can provide dependencies by passing its directory to the checker. The checker compiles the modules to a fresh temporary directory, treats warnings as errors and checks 79 axiom reports against propext, Classical.choice and Quot.sound. See the [replay log](Lean-checks.txt). Each Python check uses only the standard library and has a matching text log.

## Verification scope

| Source | Checked statements |
| --- | --- |
| [Point](lean/Point/) | Code distance, key permutations, payload privacy, finite tradeoff, binary-output lower bound, induced cells and optional relabeling |
| [Cyclic](lean/Cyclic.lean) | Unwrapping coordinates, score identity, exact equality decoding, uniform marginal and a large induced class |
| [Dense](lean/Dense.lean) | Offset recovery, dense decoder on the main digits, sparse differences, Vandermonde separation and support bound |
| [Slots](lean/Slots.lean) | Correctness of list tests, substitution, local recoloring and uniform marginals for a bijection |
| [Reroute](lean/Reroute.lean) | Simultaneous recoloring under the role, distance and proper-coloring hypotheses in Appendix A.3 |

The written proofs supply the concentration estimates, existence and separation of the chosen reservations, table sizes, sampling arguments, runtime bounds and asymptotics. The finite list tests use additional reserve components. A separate [repair test](checks/repair_check.py) uses connected graphs with repeated holes, reserving edges inside the given graph. A separate [parameter check](checks/parameters_check.py) tests rounding and communication formulas with integer arithmetic, including at very large symbolic sizes.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
