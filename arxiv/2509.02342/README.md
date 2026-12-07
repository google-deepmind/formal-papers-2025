# Multi-stage PDE-based image processing techniques for noisy MRI scans (`arXiv:2509.02342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of
the analytical PDE, variational, finite-difference, optimization, clustering, smoothing,
enhancement, pipeline, and evaluation-metric theory from *Multi-stage PDE-based image processing
techniques for noisy MRI scans* by Ksenia Slepova, Ivan Etoku Oiye, and Martin B. van Gijzen
(`arXiv:2509.02342v1`).

## Formalization Notes

The notes below record three localized mathematical formula discrepancies identified while
formalizing *Multi-stage PDE-based image processing techniques for noisy MRI scans* by Ksenia
Slepova, Ivan Etoku Oiye, and Martin B. van Gijzen (`arXiv:2509.02342v1`, 2 September 2025,
`slepova_jcam.tex`), together with the corresponding Lean 4
counterexamples and amended theorems.

---

### 1. Lower Bound $0 < d_p$ in the Generalized Elastic Net Diffusivity Derivation

- **Source location**: `arXiv:2509.02342v1` (`slepova_jcam.tex`), Section 2.1.1, Eqs.–, lines 325–334.
- **Discrepancy description**: Line 325 poses the problem of determining the range of $(d_p, K)$
  for which $c_4(\|\nabla u\|) = \frac{d_p}{2} \|\nabla u\|^{d_p - 2} + K$ is
  nonnegative, monotonically decreasing in $\|\nabla u\|$, and (prior to $\varepsilon$-regularization)
  blows up as $\|\nabla u\| \to 0^+$. Lines 329–331 state only the upper bound $d_p < 2$ from the
  exponent $d_p - 2 < 0$. Because the power term carries the prefactor $\frac{d_p}{2}$, nonnegativity,
  decreasing monotonicity, and positive blow-up at $0^+$ also require $0 < d_p$ (which is satisfied
  by all experimental parameter choices $d_p \in [1.0, 1.9]$ in Appendix A, Table 1): for $d_p = 0$,
  the first term vanishes identically ($c_4 \equiv K$), while for $d_p < 0$ (e.g. $d_p = -1 < 2$),
  $\frac{d_p}{2} g^{d_p - 2}$ is strictly negative and strictly increasing on $(0, \infty)$, and the
  regularized coefficient at the paper's parameters $K = 0.1$,
  $\varepsilon = 10^{-4}$ is negative near $g = 0$ and strictly increasing on $[0, \infty)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_02342.strictMonoOn_elasticNetFirstTerm_neg_one`,
    `Papers.arxiv_2509_02342.not_antitoneOn_elasticNetFirstTerm_neg_one`,
    `Papers.arxiv_2509_02342.elasticNetFirstTerm_neg_one_neg`,
    `Papers.arxiv_2509_02342.tendsto_elasticNetDiffusivity_zero_nhdsGT_zero`,
    `Papers.arxiv_2509_02342.elasticNetRegDiffusivity_neg_one_zero_neg`, and
    `Papers.arxiv_2509_02342.not_antitoneOn_elasticNetRegDiffusivity_neg_one`
    (`Papers/arxiv_2509_02342/Diffusion.lean`).
- **Amended characterizations**:
  - `Papers.arxiv_2509_02342.strictAntiOn_elasticNetFirstTerm_iff` (`↔ 0 < dp ∧ dp < 2`),
    `Papers.arxiv_2509_02342.antitoneOn_elasticNetFirstTerm_iff` (`↔ 0 ≤ dp ∧ dp ≤ 2`),
    `Papers.arxiv_2509_02342.tendsto_elasticNetDiffusivity_nhdsGT_zero_atTop_iff`
    (`↔ 0 < dp ∧ dp < 2`),
    `Papers.arxiv_2509_02342.strictAntiOn_elasticNetRegDiffusivity_iff` (`↔ 0 < dp ∧ dp < 2`), and
    `Papers.arxiv_2509_02342.isPeronaMalikDiffusivity_elasticNetRegDiffusivity_iff`
    (`↔ 0 < dp ∧ dp < 2 ∧ K = 0`) (`Papers/arxiv_2509_02342/Diffusion.lean`).

---

### 2. Regularizer Factor $\frac{1}{2}$ and Squared-Gradient Argument $R'(\|\nabla u\|^2)$ in the Euler–Lagrange Equation

- **Source location**: `arXiv:2509.02342v1` (`slepova_jcam.tex`), Section 3.2,
  Eqs.– and Table 1, lines 392–417.
- **Discrepancy description**: Table 1 defines the regularizer density
  $R(s)$ as a function of the squared gradient magnitude $s = \|\nabla u\|^2$
  ($R(s) = 2\sqrt{s}$ for Total Variation with $R'(s) = 1 / \sqrt{s}$, and
  $R(s) = s^{d_p / 2} + K s$ for Generalized Elastic Net with
  $R'(s) = \frac{d_p}{2}(1 / s)^{1 - d_p / 2} + K$). Two typographical discrepancies appear when
  connecting Eq. to Eq. and Eq.:
  1. Differentiating $\int_\Omega R(\|\nabla(u + t\varphi)\|^2)\,dx$ at $t = 0$ brings down a chain-rule
     factor of $2$ from $\frac{d}{dt}\|\nabla u + t\nabla\varphi\|^2\big|_{t=0} = 2\langle\nabla u,\nabla\varphi\rangle$,
     yielding $2\nabla \cdot (R'(\|\nabla u\|^2)\nabla u) + \eta(u_0 - u) = 0$. Matching the
     stationary Nordström equation $\nabla \cdot (c(\|\nabla u\|)\nabla u) + \eta(u_0 - u) = 0$
     (`c(g) = R'(g^2)`) — and recovering the standard Rudin–Osher–Fatemi functional
     $\int_\Omega \|\nabla u\|\,dx = \frac{1}{2}\int_\Omega 2\sqrt{\|\nabla u\|^2}\,dx$ — requires a
     $\frac{1}{2}$ prefactor on the regularization integral,
     $\frac{\eta}{2}\int_\Omega (u_0 - u)^2\,dx + \frac{1}{2}\int_\Omega R(\|\nabla u\|^2)\,dx$.
  2. Inside the divergence term of Eq., $R'$ must be evaluated at the
     squared norm $\|\nabla u\|^2$ rather than the unsquared norm $\|\nabla u\|$ so that
     $R'(\|\nabla u\|^2) = c(\|\nabla u\|)$.
- **Lean counterexamples**:
  - On the bounded open Lipschitz square $\Omega = (0, \pi) \times (0, \pi) \subset \mathbb{R}^2$
    (`piSquare2D`) with exact Appendix A Table 1 parameters $d_p = 3 / 2 \in (0, 2)$,
    $K = 1 / 10 > 0$, $\eta = 10^4 > 0$, globally continuous data `cubicCosPrintedData`, and smooth
    homogeneous-Neumann profile $u^*(x_1, x_2) = \cos x_1 - \frac{1}{3}\cos^3 x_1$
    (`satisfiesNeumannBC_cubicCosProfile`, $\|\nabla u^*\| = \sin^3 x_1 > 0$ throughout $\Omega$),
    `Papers.arxiv_2509_02342.isMinOn_printedVariationalEnergy_cubicCosProfile` proves that $u^*$ is
    the global $C^1$ minimizer of the unhalved functional `printedVariationalEnergy`, while
    `Papers.arxiv_2509_02342.cubicCos_eulerLagrange_printed_ne_zero` and
    `Papers.arxiv_2509_02342.cubicCos_eulerLagrange_sq_ne_zero` prove that both the literally
    printed $R'(\|\nabla u^*\|)$ equation and the unscaled $R'(\|\nabla u^*\|^2)$ equation fail at the
    interior point $(\pi / 6, \pi / 2) \in \Omega$
    (`Papers/arxiv_2509_02342/VariationalCounterexample.lean`, together with
    `isMinOn_printedVariationalEnergy_errata2Profile`, `errata2_eulerLagrange_sq_ne_zero`,
    `errata2_eulerLagrange_unsq_ne_zero`, and `cubicCos_corrected_eulerLagrange_printed_ne_zero`).
- **Amended theorems**:
  - `Papers.arxiv_2509_02342.variationalEnergy_tvRegularizer`,
    `Papers.arxiv_2509_02342.hasDerivAt_variationalEnergy_testFunction`,
    `Papers.arxiv_2509_02342.hasDerivAt_printedVariationalEnergy_testFunction`,
    `Papers.arxiv_2509_02342.eulerLagrange_variationalEnergy_iff`, and
    `Papers.arxiv_2509_02342.eulerLagrange_elasticNetReg_iff`
    (`Papers/arxiv_2509_02342/Variational.lean`), plus
    `Papers.arxiv_2509_02342.isMinOn_variationalEnergy_cubicCosProfile` and
    `Papers.arxiv_2509_02342.satisfiesStationaryNordstrom_cubicCosProfile`
    (`Papers/arxiv_2509_02342/VariationalCounterexample.lean`).

---

### 3. Normalization Exponent in the Appendix B Gaussian Smoothing Kernel

- **Source location**: `arXiv:2509.02342v1` (`slepova_jcam.tex`), Appendix B, lines 1059–1069 (with $\sigma_f = 1.0$ in Appendix A, line 1057).
- **Discrepancy description**: Appendix B writes the $n$-dimensional ($n = 2$) Gaussian smoothing
  operator as
  $\mathcal{G}(x, y) = \frac{1}{(\sqrt{2\pi}\,\sigma_f)^{n/2}} \exp\!\left(-\frac{x^2 + y^2}{2\sigma_f^2}\right)$.
  Because the square root is already inside the base $\sqrt{2\pi}\,\sigma_f$, raising that base to
  $n / 2 = 1$ at $n = 2$ gives prefactor $(2\pi\sigma_f^2)^{-1/2}$ instead of the unit-mass
  two-dimensional Gaussian normalization $(2\pi\sigma_f^2)^{-1} = (\sqrt{2\pi}\,\sigma_f)^{-2}$
  (and $(\sqrt{2\pi}\,\sigma_f)^{-n} = (2\pi\sigma_f^2)^{-n/2}$ in dimension $n$). Consequently, at
  $n = 2$ the printed kernel integrates over $\mathbb{R}^2$ to $\sqrt{2\pi}\,\sigma_f$, which at the
  experimental setting $\sigma_f = 1.0$ equals $\sqrt{2\pi} > 2 \neq 1$ and rescales nonzero constant
  images by $\sqrt{2\pi}$ under convolution.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D`,
    `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D_eq_one_iff`,
    `Papers.arxiv_2509_02342.two_lt_integral_printedGaussianKernel2D_one`,
    `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D_one_ne_one`, and
    `Papers.arxiv_2509_02342.printedGaussianKernel2D_one_conv_const_ne`
    (`Papers/arxiv_2509_02342/Smoothing.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2509_02342.integral_gaussianKernel2D`,
    `Papers.arxiv_2509_02342.integral_gaussianKernel`,
    `Papers.arxiv_2509_02342.gaussianSmooth2D_const`, and
    `Papers.arxiv_2509_02342.gaussianSmooth2D_mem_Icc`
    (`Papers/arxiv_2509_02342/Smoothing.lean`).

## Source & Attribution

- **Title**: *Multi-stage PDE-based image processing techniques for noisy MRI scans*
- **Author(s)**: Ksenia Slepova, Ivan Etoku Oiye, Martin B. van Gijzen
- **Copyright**: Copyright © 2025 Ksenia Slepova, Ivan Etoku Oiye, Martin B. van Gijzen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02342 (`arXiv:2509.02342v1`, 2 September 2025); arXiv `math.NA` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every mathematical model, PDE, diffusivity family, regularizer density, spatial finite-difference discretization, lagged-diffusion Picard linear system, preconditioning and Nicolaides subdomain deflation scheme, unitary discrete Fourier reconstruction model, continuous variational denoising functional and Euler–Lagrange stationarity correspondence, split ADMM formulation, univariate Jenks natural-breaks clustering method, continuous and discrete Gaussian smoothing operator, morphological/region-growing/histogram-equalization enhancement operator, basic and modified multi-stage pipeline, and segmentation evaluation metric (JS, DSC, SA) across Sections 2–4 and Appendices A–B.
- **Out-of-scope empirical benchmarks**: Empirical MATLAB experiments on external `512 × 512` synthetic PNG images and an experimental low-field papaya MRI scan (visual plots in Figures 1–7 and empirical score comparison Tables 2–7, whose bitmap files are not included in the arXiv source bundle) are outside formalization scope. All universal algebraic and order properties of the evaluation criteria (`JS`, `DSC`, `SA`) and all Appendix A parameter admissibility conditions are proved formally.

## Module Structure & Paper Mapping

All declarations reside in `namespace Papers.arxiv_2509_02342` and are re-exported by `Papers/arxiv_2509_02342.lean`:

| Paper section | Lean module | Mathematical highlights |
|:--- |:--- |:--- |
| Section 2.1 & Section 3.2 Table 1 | `Papers/arxiv_2509_02342/Diffusion.lean` | Classical divergence `spatialDiv` and flux `anisotropicFlux` on `EuclideanSpace ℝ (Fin d)`; Perona–Malik IBVP (–) and Nordström biased/stationary PDEs; exclusion of non-matching trivial constant solutions; diffusivity admissibility `IsPeronaMalikDiffusivity` for `c₁` (`peronaMalikExp`), `c₂` (`peronaMalikRat`), `c₃` (`tvDiffusivity`), and unregularized/regularized `c₄` (`elasticNetDiffusivity`, `elasticNetRegDiffusivity`, `strictAntiOn_elasticNetFirstTerm_iff`); Table 1 regularizers and strict concavity tangent majorization `elasticNetRegRegularizer_le_tangent`. |
| Section 2.2 | `Papers/arxiv_2509_02342/Picard.lean` | Concrete 2D Cartesian grid `PixelGrid2D H W`, cardinal stencil `AreGridNeighbors`, conductance matrices `gridConductanceMatrix`, discrete divergence `discreteDivMatrix` with zero-flux conservation and Dirichlet energy identity; symmetric positive definiteness `posDef_picardMatrix` and unique solvability of every Picard step; discrete `[a, b]` / `[0, 1]` maximum principle; Vogel–Oman monotone energy descent `discreteElasticNetEnergy_picardStep_lt_of_ne`; preconditioned linear systems and Nicolaides subdomain deflation (`subdomainDeflationMatrix`, `deflationProj`, `picardMatrix_subdomainDeflation_decomposition`). |
| Sections 3.1–3.3 | `Papers/arxiv_2509_02342/Variational.lean` | Unitary 1D and 2D discrete Fourier transforms `dftMatrix1D`, `dftMatrix2D`, and `dft2DLinearIsometryEquiv`; Parseval spatial-vs-frequency fidelity identity `mriReconObjective_eq_spatial`; continuous variational energies `variationalEnergy` and `printedVariationalEnergy`, ROF TV identity `variationalEnergy_tvRegularizer`, distributional first variation along `𝓓(Ω, ℝ)` and classical Euler–Lagrange equivalence `eulerLagrange_variationalEnergy_iff` / `eulerLagrange_elasticNetReg_iff`; constrained splitting `u - v = 0` and ADMM instantiation with unique closed-form `v`-update `mriAdmmVUpdate`. |
| Section 3.2 Discrepancy Analysis | `Papers/arxiv_2509_02342/VariationalCounterexample.lean` | Smooth homogeneous-Neumann global $C^1$ minimizers on `piSquare2D = (0, π) × (0, π) ⊂ EuclideanSpace ℝ (Fin 2)` — including `cubicCosProfile` at the exact Appendix A parameters $d_p = 3 / 2$, $K = 1 / 10$, $\eta = 10^4$ — demonstrating both the `1 / 2` regularizer prefactor requirement and the squared-norm argument $R'(\|\nabla u\|^2)$ in the Euler–Lagrange equation. |
| Section 3.4 & Section 3.6.1 | `Papers/arxiv_2509_02342/Segmentation.lean` | Univariate Jenks natural-breaks quantities `sdam`, `sdcm`, `betweenClusterSS`, and `gvf`; exact Huygens/ANOVA variance decomposition `sdam_eq_sdcm_add_betweenClusterSS`; monotone `sdcm` descent and `gvf` ascent under Voronoi regrouping and cluster splitting; 1D midpoint interval characterization `voronoiCluster_voronoiAssign1D_eq_thresholdCluster` and piecewise-constant `clusterSegmentedImage`; evaluation metrics `jaccardScore`, `diceCoeff`, and `segAccuracy` with rational bijection `diceCoeff_eq_two_mul_jaccardScore_div`, universal inequality `jaccardScore_le_diceCoeff`, and strict order equivalence `jaccardScore_lt_jaccardScore_iff_diceCoeff_lt`. |
| Sections 3.5 & 4, Appendices A & B | `Papers/arxiv_2509_02342/Smoothing.lean` | Normalized $n$-D and 2D Gaussian kernels `gaussianKernel` and `gaussianKernel2D` with exact unit mass `integral_gaussianKernel2D = 1`; analysis of `printedGaussianKernel2D` (`= √(2π) σ_f`); continuous and discrete Gaussian smoothing `gaussianSmooth2D` and `discreteGaussianSmooth` with `[0, 1]` preservation; `presegmentedConductanceMatrix`; binary morphology `morphDilation`, `morphErosion`, and `morphClosing` on `chebyshevPatch nb` (Galois adjunction, extensivity, idempotence `morphClosing_idem`, `n_b = 0` identity, `3 × 3` hole-filling benchmark); four-neighbor `seededRegionGrow` and `removeBackground`; empirical-CDF `histEqualize` and threshold invariance `thresholdCluster_histEqualize`. |
| Sections 3.5 & 4, Appendix A Synthesis | `Papers/arxiv_2509_02342/Pipeline.lean` | Admissible parameter predicate `IsAdmissiblePipelineParams` verified across Appendix A Table 1 (`isAdmissiblePipelineParams_appendixA`); k-space reconstruction `mriSpatialReconstruct` and single-step coupled ADMM-Picard update; end-to-end basic (`basicElasticNetFilter`, `basicPipelineClusters`, `basicForegroundMask`) and modified iterative presegmented (`modifiedElasticNetFilter`, `modifiedPipelineClusters`, `modifiedForegroundMask`) pipelines; presegmented edge-diffusivity jump theorem `elasticNetRegDiffusivity_edge_jump_strict_lt`; concrete `4 × 4` synthetic MRI non-vacuity witness `exists_nondegenerate_mri_pipeline_witness`. |

## Formula Notes

Three localized formula discrepancies noted during formalization (each accompanied by compiling counterexamples and amended theorems) are documented in `## Formalization Notes`.
