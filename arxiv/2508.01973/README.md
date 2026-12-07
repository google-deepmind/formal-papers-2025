# A New Class of Asymptotically Distribution-Free Smooth Tests (`arXiv:2508.01973`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiangyu Zhang and Sara Algeri, *A New Class of Asymptotically
Distribution-Free Smooth Tests* (`arXiv:2508.01973`).

## Formalization Notes

Formalization notes for Xiangyu Zhang and Sara Algeri, *A New Class of Asymptotically
Distribution-Free Smooth Tests* (`arXiv:2508.01973`, `main.tex`).

### 1. Inner-Product Subscript in the Mean-Centering Operator $K$ (`\eqref{eqn:Kop}`)

- **Location**: `main.tex`, Section 4.1, lines 540–541 (`\eqref{eqn:Kop}`),
  and Appendix, lines 837 and 855–866.
- **Note**: Equation `\eqref{eqn:Kop}` writes the Householder reflection $K$ on
  $L^2(G_{\boldsymbol{\beta}})$ with the reversed density-ratio subscript
  $l_{\boldsymbol{\beta}, \boldsymbol{\gamma}} = \sqrt{g_{\boldsymbol{\beta}} / f_{\boldsymbol{\gamma}}}$
  inside the inner product:
  \[
    K = I - \frac{l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} - \mathbf{1}}
      {1 - \langle l_{\boldsymbol{\gamma}, \boldsymbol{\beta}}, \mathbf{1} \rangle_{G_{\boldsymbol{\beta}}}}
      \langle l_{\boldsymbol{\beta}, \boldsymbol{\gamma}} - \mathbf{1}, \,\cdot\, \rangle_{G_{\boldsymbol{\beta}}}.
  \]
  In the proof of Proposition 3, the identity $K \mathbf{1} =
  l_{\boldsymbol{\gamma}, \boldsymbol{\beta}}$ and inner-product preservation require the
  symmetric reflection across $(\mathbb{R}(l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} - \mathbf{1}))^\perp$,
  namely with $\langle l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} - \mathbf{1}, \,\cdot\, \rangle_{G_{\boldsymbol{\beta}}}$
  in the numerator (as used in `\eqref{eqn:c1c2}`, line 843).
- **Counterexample**: In `Papers/arxiv_2508_01973/KhmaladzeOperators.lean`,
  `Papers.arxiv_2508_01973.kopPrintedRaw_counterexample_gaussian` evaluates the literally printed
  operator `Papers.arxiv_2508_01973.kopPrintedRaw` on the shifted standard Gaussian densities
  $f = \mathcal{N}(1, 1)$ and $g = \mathcal{N}(0, 1)$, proving that
  $1 - \int l_{f, g}\,\mathrm{d}G = 1 - e^{-1/8} > 0$, yet $K_{\mathrm{raw}}(\mathbf{1}) \ne l_{f, g}$
  $G$-almost everywhere (its expectation is $e^{3/8} \ne e^{-1/8}$) and
  $\int (K_{\mathrm{raw}}(\mathbf{1}))^2\,\mathrm{d}G \ne 1$.
- **Resolution**: `Papers.arxiv_2508_01973.khmaladze_center_operator_properties` (and
  `MeasureTheory.khmaladzeCenterOp` in `PaperLib/Statistics/GoodnessOfFit/KhmaladzeTransform.lean`)
  formalizes the reflection across $(\mathbb{R}(l_{F, G} - \mathbf{1}_G))^\perp$ and verifies
  unitarity, self-adjointness, involutivity, $K l_{F, G} = \mathbf{1}_G$, $K \mathbf{1}_G = l_{F, G}$,
  and zero-mean covariance preservation.

### 2. Ambient $L^2$ vs. Mean-Zero Subspace $\mathcal{L}$ for the K2 Orthonormal Basis

- **Location**: `main.tex`, Section 4, line 475, and Section 4.1, lines 573 and 638.
- **Note**: Line 475 introduces $\{\phi_{j\boldsymbol{\gamma}}\}_{j=1}^\infty$ as an
  orthonormal basis of $L^2(F_{\boldsymbol{\gamma}})$ whose elements lie in the mean-zero subspace
  $\mathcal{L}(F_{\boldsymbol{\gamma}}) = \{\phi \in L^2(F_{\boldsymbol{\gamma}}) : \langle \phi, \mathbf{1} \rangle_{F_{\boldsymbol{\gamma}}} = 0\}$,
  and Proposition 5 (`\label{prop:6}`, line 638) states that
  $\{\boldsymbol{U}_p K l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} \phi_{j\boldsymbol{\gamma}}\}_{j=1}^\infty$
  forms an orthonormal basis for $L^2(G_{\boldsymbol{\beta}})$ while satisfying
  $\langle \boldsymbol{U}_p K l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} \phi_{j\boldsymbol{\gamma}}, \mathbf{1} \rangle_{G_{\boldsymbol{\beta}}} = 0$
  (`\eqref{eqn:U_meanvar}`). Because the nonzero constant function $\mathbf{1}$ is orthogonal to every
  mean-zero function, no family of mean-zero functions can span the full ambient space $L^2(G_{\boldsymbol{\beta}})$;
  either the basis spans the mean-zero subspace $\mathcal{L}(G_{\boldsymbol{\beta}})$ (and spans
  $L^2(G_{\boldsymbol{\beta}})$ once $\mathbf{1}$ is adjoined), or it is an arbitrary orthonormal
  basis of $L^2(G_{\boldsymbol{\beta}})$ without requiring every basis element to have mean zero.
- **Counterexample**: In `Papers/arxiv_2508_01973/KhmaladzeBasis.lean`,
  `Papers.arxiv_2508_01973.not_exists_hilbertBasis_lp_of_zeroMean_gaussian` proves that on
  $G = \mathcal{N}(0, 1)$, no sequence $\{h_j\}_{j \in \mathbb{N}} \subset L^2_0(G)$ can form a
  `HilbertBasis ℕ ℝ (Lp ℝ 2 G)`.
- **Resolution**: Both consistent formulations are proved in `Papers/arxiv_2508_01973/KhmaladzeBasis.lean`:
  `Papers.arxiv_2508_01973.k2_zeroMean_basis_and_residuals` transports any Hilbert basis of
  $L^2_0(F)$ onto a Hilbert basis of $L^2_0(G)$ (whose augmentation by $\mathbf{1}_G$ forms a
  Hilbert basis of $L^2(G)$), while `Papers.arxiv_2508_01973.k2_lp_basis_and_residuals` transports
  any Hilbert basis of ambient $L^2(F)$ onto a Hilbert basis of ambient $L^2(G)$.

## Source & Attribution

- **Title**: *A New Class of Asymptotically Distribution-Free Smooth Tests*
- **Author(s)**: Xiangyu Zhang, Sara Algeri
- **Copyright**: Copyright © 2026 Xiangyu Zhang, Sara Algeri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.01973 (`arXiv:2508.01973v4`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, and proofs across Sections 1–4.1, the Appendix, and the
analytical formulas of Sections 3.1 and 4.2 of `main.tex` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical Monte
Carlo/bootstrap simulations and empirical X-ray astronomical data analyses (Sections 3.1, 4.2, and 5)
are outside scope. Two minor presentation discrepancies in the source preprint are documented with
compiling counterexamples and resolutions in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2508_01973.lean`](Papers/arxiv_2508_01973/): Top-level module re-exporting the
  formalization.
- [`Papers/arxiv_2508_01973/SmoothAlternatives.lean`](Papers/arxiv_2508_01973/SmoothAlternatives.lean): Barton's additive
  smooth alternative density (`\eqref{eqn:alter}`), expansion coefficients, composite smooth null
  hypothesis (`\eqref{eqn:h0h1}`), first-order shifted Legendre nonnegativity bounds, and
  function-parametric and classical empirical processes (`\eqref{eqn:2dv}`) with exact finite-sample
  first and second moments.
- [`Papers/arxiv_2508_01973/ScoreSelection.lean`](Papers/arxiv_2508_01973/ScoreSelection.lean): Parametric score gradients,
  Fisher information whitening, score residuals (`\eqref{eqn:tildeh}`), generalized score
  (`\eqref{eqn:gst}`) and penalized order-selection (`\eqref{eqn:ordersel}`) and subset-selection
  (`\eqref{eqn:subsetsel}`) test statistics, and the normalized shifted Legendre cumulative
  distribution basis (`\eqref{eqn:legendre}`).
- [`Papers/arxiv_2508_01973/ProjectedBootstrap.lean`](Papers/arxiv_2508_01973/ProjectedBootstrap.lean): Oblique Khmaladze
  projection operator $\Pi$ (`\eqref{eqn:pi}`), $L^2$ weak law of large numbers, differentiation
  under the integral sign, and asymptotic equivalence of estimated-parameter and
  projected empirical processes.
- [`Papers/arxiv_2508_01973/AsymmetricLaplace.lean`](Papers/arxiv_2508_01973/AsymmetricLaplace.lean): Asymmetric Laplace
  probability density function (`\eqref{eqn:den}`) and maximum-likelihood score equation
  (`\eqref{eq:solve}`).
- [`Papers/arxiv_2508_01973/KhmaladzeOperators.lean`](Papers/arxiv_2508_01973/KhmaladzeOperators.lean): Square-root
  density-ratio multiplication isometry (`\eqref{eqn:isometry}`), mean-centering Householder
  reflection $K$ (`\eqref{eqn:Kop}`), counterexample to
  the reversed inner-product subscript in `\eqref{eqn:Kop}`, and iterated Householder score
  alignment $\boldsymbol{U}_p$ (`\eqref{eqn:tildec}`, `\eqref{eqn:Ud}`).
- [`Papers/arxiv_2508_01973/KhmaladzeBasis.lean`](Papers/arxiv_2508_01973/KhmaladzeBasis.lean): Khmaladze-2 orthonormal
  bases in $L^2_0(G)$ and $L^2(G)$, non-existence of a mean-zero ambient Hilbert
  basis of $L^2(\mathcal{N}(0, 1))$, asymptotic multivariate Gaussian equivalence of empirical
  processes and smooth selection statistics across equivalent probability models, and
  lower-dimensional reference score extension.
- [`PaperLib/Statistics/GoodnessOfFit/KhmaladzeTransform.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/GoodnessOfFit/KhmaladzeTransform.lean):
  Reusable Hilbert-space and $L^2$ theory of Householder vector swaps, iterated orthonormal frame
  alignment, orthogonal residual intertwining, and the Khmaladze-2 unitary equivalence.
