# Linear Communication for Actively Secure MPC with Abort — From $n^2\log n$-Bit to $n\log n$-Bit Prime Fields via CRT

Guy Zyskind · University of Miami

[Paper](Active_CRT.pdf) · [LaTeX](Active_CRT.tex) · [Lean](Lean/) · [Verification guide](Verification.md) · [Mathworks policy](Policy.md)

We study how many bits a prime field element needs for $n$ parties to evaluate an arithmetic circuit $C$ with active security, abort and communication linear in the number of gates, measured in field elements. **The sufficient prime length falls from $n^2\log n$ to $n\log n$ bits.** Both protocols evaluate ordinary additions and multiplications over $\mathbb F_p$. They use the Chinese remainder theorem (CRT) to share the wires.

### What linear communication counts

[Bienstock, Escudero and Polychroniadou](https://eprint.iacr.org/2026/1270) state their bound as $O(|C|b)$ bits for $b=\lceil\log|\mathbb F|\rceil=\Omega(n^2\log n)$, suppressing security-parameter and logarithmic factors. With polynomial-size circuits, a linear number of multiplications and $1\le\lambda\le n$, their sharing occupies $\Theta_\varepsilon(b+n^2\log n)$ bits across all parties. The field size absorbs the second term. Our sharing takes $\Theta_\varepsilon(b+n\log n)$ bits by using $(n-1)!$ to clear the interpolation denominators. [Hegde, Pham and Wang](https://eprint.iacr.org/2026/2891) obtained the latter scale for adaptive passive security.

### Costs for general arithmetic circuits

Let $C$ have polynomially many binary gates in $n$, $I$ inputs, $o\ge1$ public outputs and depth $D$. Assume $I+no=O(|C|)$, $1\le\lambda\le n$ and $b=\lceil\log p\rceil\ge c\,n\log n$ with $c$ sufficiently large. Corollary 1.2 bounds total communication including preprocessing.

- With static active corruption, the protocol uses $O_\varepsilon((\lambda+1)|C|b)$ bits at any depth.
- With adaptive active corruption, it uses $O_\varepsilon((|C|+nD)b)$ bits. If $nD=O(|C|)$, this is $O_\varepsilon(|C|)$ field elements.

Both bounds give quasilinear total bit work in the corresponding quantities. Theorem 1.1 gives the general bounds with all depth and output costs.

**Comparison at the same prime.** Fix the corrupt set and consider a full execution with $b=\Theta(n\log n)$, $\Theta(|C|)$ multiplication gates and $nD=O(|C|)$. Our adaptive protocol uses $O_\varepsilon(|C|n\log n)$ bits in total. With the earlier fixed-length residues, opening the masked products alone costs $\Theta_\varepsilon(|C|n^2\log n)$ bits. At $b=\Omega(n^2\log n)$ both protocols already share a wire in $O_\varepsilon(b)$ bits.

The theorem gives statistical stand-alone security with common abort against $t<(1/2-\varepsilon)n$ corruptions for fixed $\varepsilon>0$ and error at most $2^{-\lambda}$. The model covers one synchronous execution with fixed inputs, public outputs and no erasures. The earlier theorem gives universal composability in a hybrid model.

## Verification

Lean proves the statistical distance bound for a forward execution with a typed ideal service under explicit message and schedule conditions. The [verification guide](Verification.md) explains the assumptions and the application to the channel protocol that remains on paper.

With Elan and Python 3.10 or later, run the following commands from this directory.

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The script builds the project, audits the named theorems, exports their dependencies and checks the export with Lean and Nanoda. Use `sh check.sh --audit-only` to omit the export and second check. Run `tectonic Active_CRT.tex` to build the paper, or run pdfLaTeX until the references stabilize.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
