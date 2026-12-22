# Active CRT-Based MPC over Prime Fields of $O(n\log n)$ Bits

Guy Zyskind · University of Miami

[Paper](Active_CRT.pdf) · [LaTeX](Active_CRT.tex) · [Lean](Lean/) · [Verification guide](Verification.md) · [Mathworks policy](Policy.md)

How large a prime is sufficient for active multiparty computation with one CRT sharing per wire? The prime bit length in [Bienstock, Escudero and Polychroniadou](https://eprint.iacr.org/2026/1270) has an $n^2\log n$ term. **The construction here reduces that term to $n\log n$**. The proof uses $(n-1)!$ to clear every required interpolation denominator and one overlapping-window test per layer. [Hegde, Pham and Wang](https://eprint.iacr.org/2026/2891) obtained this field-length scale for adaptive passive security.

For fixed $\varepsilon>0$, the protocol tolerates $t<(1/2-\varepsilon)n$ adaptive active corruptions with common abort. It covers one synchronous execution with fixed inputs, public outputs and no erasures. For $b\ge c(n\log n+\lambda+\log N)$ bits, total communication including preprocessing is

$$O_\varepsilon\big((N+(D+1)(n+\lambda+\log N)+no)b\big).$$

Here $N$ counts inputs, gates and outputs plus one, $D$ denotes depth and $o$ counts public outputs. The depth term can dominate on narrow circuits. The comparison concerns sufficient field sizes. It establishes no impossibility for other protocols.

## Verification

Lean proves the statistical distance bound for a forward execution with a typed ideal service under explicit message and schedule conditions. The [verification guide](Verification.md) explains the assumptions and the application to the channel protocol that remains on paper.

With Elan and Python 3.10 or later, run the following commands from this directory.

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The script builds the project, audits the named theorems, exports their dependencies and checks the export with Lean and Nanoda. Use `sh check.sh --audit-only` to omit the export and second check. Run `tectonic Active_CRT.tex` to build the paper, or run pdfLaTeX until the references stabilize.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
