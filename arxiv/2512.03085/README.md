# Explicit Constants for Fejér-Type Smoothing on Finite Cyclic Groups (`arXiv:2512.03085v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Justin Grieshop, *Explicit constants for Fejér-type smoothing on finite cyclic groups* (`arXiv:2512.03085v1`).

## Source & Attribution

- **Title**: *Explicit constants for Fejer-type smoothing on finite cyclic groups*
- **Author(s)**: Justin Grieshop
- **Copyright**: Copyright © 2025 Justin Grieshop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03085 (`arXiv:2512.03085v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All numbered definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2512.03085v1`, together with the concrete parameter regime $N = 101$, $|A| = 50$, $r \in \{5, 10, 20\}$ from Section 6, are formalized and proved unconditionally under standard Lean axioms:

- **Section 2 (DFT and circular convolution on `ZMod N`)**: canonical embeddings `toL2` and `realToL2` into `EuclideanSpace ℂ (ZMod N)`, inner product and $\ell^2$ norm identities, exponential-sum formulas for the DFT (`ZMod.dft`), inverse DFT (`ZMod.dft.symm`), and Fourier inversion (`dft_inversion`), convolution theorem (`dft_cyclicConv_eq`), Parseval's identity, normalized cyclic average `cyclicMean`, and the mean-zero equivalence `IsMeanZero f ↔ 𝓕 f 0 = 0`.
- **Section 3 (Triangular Fejér-type kernel $F_r$)**: definition of $F_r(n) = \frac{1}{r} \max(0, 1 - |n|/r)$ for $1 \le r \le \lfloor N/2 \rfloor$ using the least-absolute-value representative `ZMod.valMinAbs`, support on $|n| \le r - 1$, even symmetry, unit mass $\sum_{n \in \mathbb{Z}/N\mathbb{Z}} F_r(n) = 1$, exact $\ell^2$ norm squared $\|F_r\|_2^2 = \frac{1}{r^2} + \frac{(r-1)(2r-1)}{3r^3} = \frac{2}{3r} + \frac{1}{3r^3}$, and explicit upper bounds $\|F_r\|_2^2 \le \frac{5}{3r}$ and $\|F_r\|_2 \le \sqrt{5/3}\, r^{-1/2}$.
- **Section 4 (Autocorrelation and Fourier symbol)**: representation $F_r(n) = \frac{1}{r^2} \sum_m g(m) g(n + m)$ for the boxcar window $g = \mathbf{1}_{\{0, \dots, r-1\}}$, closed-form Fourier symbol $\widehat{F_r}(k) = (\sin(\pi r k / N) / (r \sin(\pi k / N)))^2$ for $k \ne 0$ and $\widehat{F_r}(0) = 1$ (including combined piecewise form `dft_fejerKernelC_eq` and integer-representative invariance), spectral bounds $0 \le \widehat{F_r}(k) \le 1$, and self-adjoint positive semidefinite $\ell^2$ contraction of $f \mapsto f * F_r$.
- **Section 5 ($L^2 \to L^\infty$ estimate and smoothed discrepancy)**: pointwise and `WithLp ⊤ (ZMod N → ℂ)` ($\ell^\infty$) bounds $\|f * F_r\|_\infty \le \|f\|_2 \|F_r\|_2 \le \sqrt{5/3}\, r^{-1/2} \|f\|_2$, exact $\ell^2$ norm $\|f_A\|_2^2 = |A|(N - |A|)/N$ and uniform bound $\|f_A\|_2 \le \sqrt{N}/2$ for the mean-zero indicator deviation $f_A = \mathbf{1}_A - |A|/N$, and the smoothed discrepancy bound $|(f_A * F_r)(n)| \le \sqrt{5/12}\, r^{-1/2} N^{1/2}$.

## Module Map

- [`Papers/arxiv_2512_03085.lean`](Papers/arxiv_2512_03085/): Root export module re-exporting all formalization components.
- [`Papers/arxiv_2512_03085/Kernel.lean`](Papers/arxiv_2512_03085/Kernel.lean): Circular convolution, DFT normalization, Fourier inversion, Parseval identity, triangular Fejér-type kernel $F_r$, unit mass, and $\ell^2$ norm bounds (Sections 2–3).
- [`Papers/arxiv_2512_03085/Symbol.lean`](Papers/arxiv_2512_03085/Symbol.lean): Boxcar autocorrelation representation, closed-form Fourier symbol $\widehat{F_r}(k)$, $[0, 1]$ spectral bounds, and self-adjoint positive semidefinite $\ell^2$ contraction (Section 4).
- [`Papers/arxiv_2512_03085/Discrepancy.lean`](Papers/arxiv_2512_03085/Discrepancy.lean): Explicit $L^2 \to L^\infty$ smoothing bound, indicator deviation $f_A$, smoothed discrepancy bound, and concrete parameter instantiation (Sections 5–6).
- `## Formalization Notes`: Formalization notes log (`None.`).
