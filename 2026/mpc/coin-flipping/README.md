# An Exponential Price for Multiparty Coin Flipping

Guy Zyskind · University of Miami · guyzyskind@miami.edu

[Paper](Coin_Flipping.pdf) · [Source](Coin_Flipping.tex) · [Proof guide](Verification.md) · [Lean project](Lean/Coin13.lean) · [Check log](verification.txt)

In synchronous broadcast, suppose the bias of an $r$-round coin flip is at most $F(n)/r$ up to negligible terms against static rushing coalitions of up to $n-1$ parties. If the guarantee covers the sequence $n=\lfloor\log_2\lambda\rfloor$, $r=2^{\lfloor 2(n-5)/7\rfloor}$, the prefactor must satisfy $F(n)=\Omega(2^{2n/35})$. The sequence has $r<2^n$. The optimal exponent and the case restricted to $r\ge 2^n$ remain open.

The paper assumes independent private coins, no correlated setup, guaranteed bit output and negligible disagreement. The lower bound uses message suppression alone. For $n\ge r^\alpha$ with any fixed $\alpha>0$, the sampled construction forces bias $\Omega_\alpha(r^{-1/2})$.

## Verification

The [proof guide](Verification.md) records the hypotheses of the six principal results, their source files and the division between Lean and the paper. The main entries take security of two empirically selected runs and a mean fixed-cutoff disagreement bound. The proof of polynomial running time and the use of the cryptographic definition are in the paper.

Install elan, Git and Python 3.10 or later. In a fresh copy, fetch the pinned dependencies and the Mathlib cache. Network access is needed on the first setup.

    (cd Lean && lake exe cache get)
    sh check.sh

Use REPLAY_JOBS=4 before sh check.sh for parallel kernel replay if memory permits. The verifier runs the build with warnings treated as errors, checks the assumptions of all 504 named theorems and lemmas, and replays the 54 local modules containing declarations in separate processes. The import-only root and the audit script are elaborated separately. The final Python script checks selected finite identities with rational arithmetic. These checks are supplementary.

The [build record](build.txt) and [verification record](verification.txt) come from the bundled sources. To check an unpacked archive, run the following in its top directory.

    shasum -a 256 -c SHA256SUMS.txt

The manuscript is self-contained. Run pdfLaTeX three times on Coin_Flipping.tex to resolve the cross-references and bookmarks. The statement on AI use appears on page ii.
