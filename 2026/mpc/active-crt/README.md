# Actively Secure MPC with Linear Communication and Quasilinear Computation in the UC Hybrid Model — From $n^2\log n$-Bit to $n\log n$-Bit Prime Fields via CRT

Guy Zyskind · University of Miami

[Paper](Active_CRT.pdf) · [LaTeX](Active_CRT.tex) · [Lean](Lean/) · [Verification guide](Verification.md) · [Mathworks policy](Policy.md)

For $n$ parties computing an ordinary arithmetic circuit $C$ with active security and abort, we reduce the sufficient prime length from $n^2\log n$ to $n\log n$ bits. **Both the communication and the computation bounds hold at arbitrary depth in the three-service hybrid.** The Chinese remainder theorem (CRT) is used internally to share the wire values.

## What the bounds count

Write $b=\lceil\log p\rceil$. For a polynomial-size circuit over $\mathbb F_p$ with $I$ inputs, $|C|$ binary gates and $o\ge1$ common outputs, assume $I+no=O(|C|)$, $1\le\lambda\le n$ and $b\ge c\,n\log n$ for a sufficiently large constant. For fixed $\varepsilon>0$, the hybrid protocol uses

- $O_\varepsilon(|C|b)$ bits of total communication
- $\widetilde O_\varepsilon(|C|b)$ total bit operations
- $O(D+1)$ rounds for depth $D$.

The work bound hides powers of $\log b$. With the convention of [Bienstock, Escudero and Polychroniadou, Theorem 1 and footnote 4](https://eprint.iacr.org/2026/1270), both costs are $O(|C|)$ in field units. Their CRT parameters allocate $\Theta_\varepsilon(b+n^2\log n)$ bits per sharing in the comparison regime. We use $(n-1)!$ to clear the interpolation denominators and allocate $\Theta_\varepsilon(b+n\log n)$ bits. With $\Theta(|C|)$ multiplication gates at the same $b=\Theta(n\log n)$, their masked product openings alone cost $\Theta_\varepsilon(|C|n^2\log n)$ bits. [Hegde, Pham and Wang](https://eprint.iacr.org/2026/2891) obtained the smaller field scale for adaptive passive security.

## Security and resources

The manuscript proves statistical UC security with common abort against $t<(1/2-\varepsilon)n$ adaptive active corruptions without erasures. Each session registers its inputs before sending protocol messages. Effective corrupt inputs become fixed when the input check accepts. The ideal adversary may see the result before deciding whether to abort. Section 6 specifies the synchronous delivery, session and corruption interfaces. The error is at most $2^{-\lambda}$ per session and $m2^{-\lambda}$ for $m$ starts with fresh tapes.

The hybrid uses the public coin, bound and zero services in Functionalities 1–3 of the earlier paper. We freeze the honest roster at each call and charge preprocessing, service traffic, leakage and centralized ideal computation. The bound does not pay for implementing those services over a network. In a separate protocol with private authenticated channels and reliable broadcast, the adaptive bit costs use $|C|+nD$ in place of $|C|$. For static corruption they use $(\lambda+1)|C|$ at any depth.

## Verification

[The main Lean theorem](Lean/Adaptive/Theorem.lean) proves statistical UC emulation in the synchronous three-service model for a finite menu of ordinary arithmetic programs, a common security parameter and up to $m$ starts. The experiment covers registration, adversarial channel choices, simultaneous corruption across sessions, adaptive scheduling and subsequent disclosures after a decision. Separate theorems check successful completion without corruptions, physical residue messages, the fixed ideal preview and the stated traffic formula.

The [verification guide](Verification.md) separates those results from the paper's bit-operation analysis, the expected bound for varying security parameters and the additional broadcast protocols.

With Elan and Python 3.10 or later, run the following commands from this directory.

~~~sh
(cd Lean && lake exe cache get)
sh check.sh
~~~

The script builds the project, audits the named theorems, exports their dependencies and checks the export with Lean and Nanoda. Use `sh check.sh --audit-only` to omit the export and second check. Run `tectonic Active_CRT.tex` to build the paper, or run pdfLaTeX until the references stabilize.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
