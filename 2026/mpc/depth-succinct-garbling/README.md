# Depth-Succinct Distributed Garbling for Arbitrary Boolean Circuits

Guy Zyskind · University of Miami

[Paper](Depth_Succinct_Distributed_Garbling.pdf) · [LaTeX](Depth_Succinct_Distributed_Garbling.tex) · [Lean](Lean/) · [Verification](Verification.md) · [Mathworks policy](Policy.md)

Can a group prepare a computation, release one encoding of the chosen inputs and then leave a single evaluator to finish? [Lu, Cao, Wang and Ren](https://hexagonmath.org/2612.04352v1) give a leading communication term of $(1/4+o(1))G$ bits per garbler for general circuits with $G$ gates. They also obtain a sublinear leading term when wires go between adjacent levels.

For a public circuit of depth $D$ with $M$ external bits, **each of $n$ garblers sends at most $(D+M+1)P(\lambda,n)$ bits**, including one release, for a fixed polynomial $P$. Wires may skip levels. Each garbler and the evaluator use at most $\widetilde O(G\lambda)+(D+M+1)P(\lambda,n)$ bit operations. The garblers can do all the work proportional to the gate count before the input choice.

The evaluator authenticates a public computation on ciphertexts. Each layer requires a short public matrix applied to secret records. At the end, a private decoder produces a token for each owner to check. The interface allows one selection, static malicious corruption of all but one garbler and possibly the evaluator, and selective abort. The construction uses a specific growing-modulus Ring-LWE assumption, a pseudorandom generator, private authenticated channels, broadcast and oblivious transfer.

The communication is sublinear for families with $(D+M+1)P(\lambda,n)=o(G)$. The overhead is large. The theorem gives an asymptotic bound and makes no claim of a practical speedup.

## Reproduce

Run `sh check.sh` here with Elan, Python 3.10 or later and NumPy. The first run may download Lean 4.36.0, pinned Mathlib dependencies and the build cache. The script replays the proofs, checks their exports with Lean and Nanoda and runs the arithmetic and routing tests. See the [verification guide](Verification.md) for the parts proved formally and the arguments that remain in the paper.

Run Tectonic on the single LaTeX source, or run pdfLaTeX until the references stabilize.
