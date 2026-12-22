# Reducing the Prime Bit Length from $n^2\log n$ to $n\log n$ for Actively Secure CRT-Based MPC with Abort

Guy Zyskind · University of Miami

[Paper](Active_CRT.pdf) · [LaTeX](Active_CRT.tex) · [Lean](Lean/) · [Verification guide](Verification.md) · [Mathworks policy](Policy.md)

We reduce the party-dependent term in the prime bit length sufficient for an $n$-party CRT sharing to occupy $O(\log p)$ bits in total. The parameters of [Bienstock, Escudero and Polychroniadou](https://eprint.iacr.org/2026/1270) include an $n^2\log n$ term for active MPC with abort. **Here $n\log n$ suffices.** We clear the interpolation denominators with $(n-1)!$ and use one public seed to check a layer. [Hegde, Pham and Wang](https://eprint.iacr.org/2026/2891) obtained this prime length for adaptive passive security.

Our theorem gives statistical stand-alone security with common abort against $t<(1/2-\varepsilon)n$ adaptive active corruptions for fixed $\varepsilon>0$. It covers one synchronous execution with fixed inputs, public outputs and no erasures. The earlier security theorem gives universal composability in a hybrid model.

For a prime of $b\ge c(n\log n+\lambda+\log N)$ bits, the total communication including preprocessing is

$$O_\varepsilon\big((N+(D+1)(n+\lambda+\log N)+no)b\big).$$

Here $N$ is one plus the number of inputs, gates and outputs, $D$ is the depth, $o$ counts public outputs and the statistical error is at most $2^{-\lambda}$. The depth term can dominate on narrow circuits.

**Comparison at the same prime.** Consider a complete execution with a fixed corrupt set. Take $N$ polynomial in $n$, $\Theta(N)$ multiplication gates, $n(D+1)+no=O(N)$ and $\lambda=\Theta(n)$. For $b=\Theta(n\log n)$ with a sufficiently large constant, Corollary 1.2 gives $O_\varepsilon(Nn\log n)$ bits in total. With the fixed-length residues in the earlier parameter choice, opening masked products alone costs $\Theta_\varepsilon(Nn^2\log n)$ bits. This compares two protocols and gives no lower bound for MPC in general.

## Verification

Lean proves the statistical distance bound for a forward execution with a typed ideal service under explicit message and schedule conditions. The [verification guide](Verification.md) explains the assumptions and the application to the channel protocol that remains on paper.

With Elan and Python 3.10 or later, run the following commands from this directory.

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The script builds the project, audits the named theorems, exports their dependencies and checks the export with Lean and Nanoda. Use `sh check.sh --audit-only` to omit the export and second check. Run `tectonic Active_CRT.tex` to build the paper, or run pdfLaTeX until the references stabilize.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
