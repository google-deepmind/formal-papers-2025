# Interpretable and Flexible Non-Intrusive Reduced-Order Models Using Reproducing Kernel Hilbert Spaces (`arXiv:2506.10224v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, structural derivations, and *a posteriori* error
and stability estimates of `arXiv:2506.10224v2` under standard Lean axioms.

## Formalization Notes

The notes below record a mathematical discrepancy and minor typographical notation slips observed
in the compiled source of:

- Alejandro N. Diaz, Shane A. McQuarrie, John T. Tencer, and Patrick J. Blonigan,
  *Interpretable and flexible non-intrusive reduced-order models using reproducing kernel Hilbert
  spaces*, `arXiv:2506.10224v2` (DOI: https://doi.org/10.1016/j.cma.2026.118734).

---

### 1. Appendix C, Proposition C.1 (Equation (C.2), `main.tex` line 1913)

#### Source location and statement (`arXiv:2506.10224v2`)

In Appendix C (`main.tex` lines 1907–1916),
Proposition C.1 compares the intrusive reduced-order model (ROM) trajectory $\tilde{\mathbf{q}}(t)$
solving $\frac{d}{dt}\tilde{\mathbf{q}}(t) = \tilde{\mathbf{f}}(\tilde{\mathbf{q}}(t))$ and the
Kernel ROM trajectory $\hat{\mathbf{q}}(t)$ solving
$\frac{d}{dt}\hat{\mathbf{q}}(t) = \hat{\mathbf{f}}(\hat{\mathbf{q}}(t))$ with identical initial
condition $\hat{\mathbf{e}}(0) = \tilde{\mathbf{q}}(0) - \hat{\mathbf{q}}(0) = \mathbf{0}$.
Equation (C.2) (`main.tex` line 1913) is printed as:

$$\|\hat{\mathbf{e}}(t)\|_{\hat{\mathbf{M}}} \le \int_0^t \left(P_{K, \tilde{\mathbf{Q}}}(\hat{\mathbf{q}}(s)) \|\hat{\mathbf{L}}\|_2 \|\tilde{\mathbf{f}} + \boldsymbol{\delta}\|_{\mathcal{H}_K^r} + \delta(s)\right) e^{\int_s^{\mathsf{T}} \Lambda_{\hat{\mathbf{M}}}[\hat{\mathbf{f}}](\hat{\mathbf{q}}(\tau))\,d\tau}\,ds.$$

#### Mathematical analysis

In the paper's proof immediately following the statement (`main.tex` lines 1918–1947), the error
evolution is decomposed around $\hat{\mathbf{q}}(t)$ as

$$\frac{d}{dt}\hat{\mathbf{e}}(t) = \big(\tilde{\mathbf{f}}(\tilde{\mathbf{q}}(t)) - \tilde{\mathbf{f}}(\hat{\mathbf{q}}(t))\big) + \big(\tilde{\mathbf{f}}(\hat{\mathbf{q}}(t)) + \boldsymbol{\delta}(\hat{\mathbf{q}}(t)) - \hat{\mathbf{f}}(\hat{\mathbf{q}}(t))\big) - \boldsymbol{\delta}(\hat{\mathbf{q}}(t)),$$

and the first inner product is bounded on lines 1929–1944 using the local logarithmic Lipschitz
constant $\Lambda_{\hat{\mathbf{M}}}[\tilde{\mathbf{f}}](\hat{\mathbf{q}}(t))$ of the intrusive
dynamics $\tilde{\mathbf{f}}$:

$$\langle \hat{\mathbf{e}}(t), \tilde{\mathbf{f}}(\tilde{\mathbf{q}}(t)) - \tilde{\mathbf{f}}(\hat{\mathbf{q}}(t)) \rangle_{\hat{\mathbf{M}}} \le \Lambda_{\hat{\mathbf{M}}}[\tilde{\mathbf{f}}](\hat{\mathbf{q}}(t)) \|\hat{\mathbf{e}}(t)\|_{\hat{\mathbf{M}}}^2.$$

In the displayed Equation (C.2) on `main.tex` line 1913, the exponential factor was typeset with
`\hbf` ($\Lambda_{\hat{\mathbf{M}}}[\hat{\mathbf{f}}](\hat{\mathbf{q}}(\tau))$) rather than
`\tbf` ($\Lambda_{\hat{\mathbf{M}}}[\tilde{\mathbf{f}}](\hat{\mathbf{q}}(\tau))$), together with
`\tbQ` ($\tilde{\mathbf{Q}}$) in place of the training-data matrix `\hbQ` ($\hat{\mathbf{Q}}$) and
`\int_s\trp` ($\int_s^{\mathsf{T}}$) in place of the upper integration limit $\int_s^t$.

When $\hat{\mathbf{f}}$ is substituted for $\tilde{\mathbf{f}}$ inside the exponential factor while
the power function $P_{K, \hat{\mathbf{Q}}}(\hat{\mathbf{q}}(s))$ remains evaluated along
$\hat{\mathbf{q}}(s)$, Equation (C.2) need not hold if $\tilde{\mathbf{f}}$ has positive logarithmic
Lipschitz growth while its interpolant $\hat{\mathbf{f}}$ has smaller logarithmic Lipschitz growth
(for example, when $\tilde{\mathbf{f}}$ vanishes at the interpolation nodes so that
$\hat{\mathbf{f}} \equiv \mathbf{0}$ and $\Lambda_{\hat{\mathbf{M}}}[\hat{\mathbf{f}}] \equiv 0$).

#### Compiling counterexample on genuine RKHS carriers

The theorem `Papers.arxiv_2506_10224.prop_c1_printed_exponent_counterexample` in
`Papers/arxiv_2506_10224/ErrorEstimates.lean` (proved under standard Lean axioms) constructs a
one-dimensional counterexample on $[0, 2]$ evaluated at the interior time $t = 1 \in (0, 2)$ on the
Moore–Aronszajn Kolmogorov RKHS (`Matrix.PosSemidef.KolmogorovSpace`) of the affine-linear feature
map kernel $K(x, y) = 1 + x_0 y_0$ on $\mathbb{R}^1$:

- Reduced dimension $r = 1$ (`Fin 1`), sample count $m = 1$ (`Fin 1`), weighting matrix
  $\hat{\mathbf{M}} = \mathbf{I}_1$ with Cholesky factor $\hat{\mathbf{L}} = \mathbf{I}_1$, and
  single interpolation node $\hat{\mathbf{Q}}_0 = 1$.
- Intrusive ROM vector field $\tilde{f}(x) = x_0 - 1 \in \mathcal{H}_K$ (represented in
  $\mathcal{H}_K$ by $k_1 - 2 k_0$, with squared RKHS norm $\|k_1 - 2 k_0\|_{\mathcal{H}_K}^2 = 2$)
  and zero discrepancy $\boldsymbol{\delta} \equiv 0$, bounded strictly by $\delta(s) = 1/10 > 0$.
- Since $\tilde{f}(1) = 0$ and $K(1, 1) = 2 > 0$, the exact unregularized kernel interpolant of
  $\tilde{f}$ at $\hat{\mathbf{Q}}$ is $\hat{f} \equiv 0$.
- With initial state $\tilde{q}(0) = \hat{q}(0) = 0$, the Kernel ROM trajectory is
  $\hat{q}(t) \equiv 0$ and the intrusive ROM trajectory is $\tilde{q}(t) = 1 - e^t$, so at the
  interior time $t = 1 \in (0, 2)$ the latent error norm is
  $\|\hat{\mathbf{e}}(1)\|_{\hat{\mathbf{M}}} = e - 1 > 11/10$.
- At $\hat{q}(s) = 0$, $P_{K, \hat{\mathbf{Q}}}(0) = \sqrt{1 - 1/2} = 1/\sqrt{2}$, so
  $P_{K, \hat{\mathbf{Q}}}(0) \|\hat{\mathbf{L}}\|_2 \|\tilde{f}\|_{\mathcal{H}_K} = (1/\sqrt{2})\sqrt{2} = 1$.
- Because $\hat{f} \equiv 0$, $\Lambda_{\hat{\mathbf{M}}}[\hat{f}](\hat{q}(\tau)) = 0$, making the
  printed right-hand side of Equation (C.2) at $t = 1$ equal to
  $\int_0^1 (1 + 1/10) e^0\,ds = 11/10 < e - 1 = \|\hat{\mathbf{e}}(1)\|_{\hat{\mathbf{M}}}$.

#### Amended statement

Replacing $\Lambda_{\hat{\mathbf{M}}}[\hat{\mathbf{f}}](\hat{\mathbf{q}}(\tau))$ in the exponential
factor of Equation (C.2) by $\Lambda_{\hat{\mathbf{M}}}[\tilde{\mathbf{f}}](\hat{\mathbf{q}}(\tau))$
— matching `main.tex` lines 1932–1946 of the authors' proof — restores the bound unconditionally:

$$\|\hat{\mathbf{e}}(t)\|_{\hat{\mathbf{M}}} \le \int_0^t \left(P_{K, \hat{\mathbf{Q}}}(\hat{\mathbf{q}}(s)) \|\hat{\mathbf{L}}\|_2 \|\tilde{\mathbf{f}} + \boldsymbol{\delta}\|_{\mathcal{H}_K^r} + \delta(s)\right) e^{\int_s^t \Lambda_{\hat{\mathbf{M}}}[\tilde{\mathbf{f}}](\hat{\mathbf{q}}(\tau))\,d\tau}\,ds.$$

This amended proposition is formalized and proved under standard Lean axioms as
`Papers.arxiv_2506_10224.intrusive_vs_kernel_rom_error` (and
`Papers.arxiv_2506_10224.intrusive_vs_kernel_rom_error_of_interpolates`) in
`Papers/arxiv_2506_10224/ErrorEstimates.lean`.

---

### 2. Minor typesetting notation notes (no change to mathematical content)

For completeness, three minor LaTeX symbol typos in Section 5 of `arXiv:2506.10224v2` are resolved
silently in the formalization to match the accompanying proofs:

- **Theorem 5.1, Equation (5.6a) (`main.tex` line 1117)**: prints $\mathbf{g}'(\hat{\mathbf{q}}(t))$
  for the integrand evaluated at the integration variable $s$ ($\mathbf{g}'(\hat{\mathbf{q}}(s))$,
  as used in `main.tex` lines 1138–1144).
- **Theorem 5.1, Equation (5.6b) (`main.tex` line 1120)**: prints $P_{K, \tilde{\mathbf{Q}}}$ for
  the reduced training-data matrix $\hat{\mathbf{Q}}$ defined in Section 4.1 (`main.tex` line 857).
- **Corollary 5.1, Equation (5.7) (`main.tex` lines 1183–1184)**: prints $\hat{\mathbf{q}}_I$ and
  $\hat{\mathbf{q}}(0)$ where the intrusive trajectory $\tilde{\mathbf{q}}$ is intended.

## Source & Attribution

- **Title**: *Interpretable and flexible non-intrusive reduced-order models using reproducing kernel Hilbert spaces*
- **Author(s)**: Alejandro N Diaz, Shane A McQuarrie, John T Tencer, Patrick J Blonigan
- **Copyright**: Copyright © 2026 Alejandro N Diaz, Shane A McQuarrie, John T Tencer, Patrick J Blonigan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10224 (`arXiv:2506.10224v2`); DOI: https://doi.org/10.1016/j.cma.2026.118734; Computer Methods in Applied Mechanics and Engineering 452A (2026), 118734
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, theorems, propositions, lemmas,
corollaries, and algebraic derivations in Sections 2–5 and Appendices A–C of `arXiv:2506.10224v2`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numbering below
follows the independent per-section theorem/lemma/corollary counters declared in
`main.tex` (lines 47–55).

- **Shared Kronecker Algebra, Feature Maps, and Euler States (`Papers/arxiv_2506_10224/Defs.lean`)**:
  - Vector and mixed Kronecker products (`vecKronecker`, `vecKronecker3`, `vecKronecker4`,
    `vecMatKronecker`, `matVecKronecker`, `matKroneckerAssocLeft`, `matKroneckerQuad`) and
    mixed-product identities bridging Mathlib's `Matrix.kronecker` (`⊗ₖ`).
  - Polynomial and input-concatenated feature maps (`linQuadFeatureMap`, `quarticFeatureMap`,
    `affineFeatureMap`, `affineQuadFeatureMap`, `concatInputFeatureMap`) paired with Mathlib's
    horizontal block matrix `Matrix.fromCols` (`fromCols_mulVec_{linQuad,quartic,concatInput}FeatureMap`)
    across Sections 2.3 and 4.1–4.2 (Example 4.1 for polynomial feature-map ROMs, and Remark 4.2
    for input terms).
  - Conservative and specific-volume 2D Euler state records (`EulerConservativeState`,
    `EulerSpecificVolumeState`, Section 6.3).

- **Section 2.1–2.2 — Regularized Kernel Interpolation (`Papers/arxiv_2506_10224/KernelInterpolation.lean`)**:
  - Positive-definite and strictly positive-definite kernels (Definition 2.1), together with
    reproducing kernel Hilbert spaces (Definition 2.2), and the quadratic RKHS norm identity
    $\|v\|_{\mathcal{H}_K}^2 = \boldsymbol{\omega}^{\mathsf{T}} K(\mathbf{X}, \mathbf{X})\boldsymbol{\omega}$
    (Equation (2.1)).
  - Regularized scalar kernel interpolation (Definition 2.3) and
    the Scalar Representer Theorem (Theorem 2.1), establishing unique
    solvability of $(K(\mathbf{X}, \mathbf{X}) + \gamma \mathbf{I})\boldsymbol{\omega} = \mathbf{y}$
    and unique global optimality of $s_v^\gamma(\mathbf{x}) = \boldsymbol{\omega}^{\mathsf{T}} K(\mathbf{X}, \mathbf{x})$
    over $\mathcal{H}_K$ for $\gamma > 0$, together with exact nodal interpolation at $\gamma = 0$.
  - The closed-form power function
    $P_{K, \mathbf{X}}(\mathbf{x}) = \sqrt{K(\mathbf{x}, \mathbf{x}) - K(\mathbf{X}, \mathbf{x})^{\mathsf{T}} K(\mathbf{X}, \mathbf{X})^{-1} K(\mathbf{X}, \mathbf{x})}$
    and the pointwise RKHS interpolation error bound
    $|v(\mathbf{x}) - s_v^0(\mathbf{x})| \le P_{K, \mathbf{X}}(\mathbf{x}) \|v\|_{\mathcal{H}_K}$
    (Theorem 2.2).
  - Vector-valued kernel interpolation on $\mathcal{H}_K^{n_y}$ (Section 2.2), componentwise
    decoupling of the regularized objective, the Vector Representer Theorem (Corollary 2.1),
    and the $\mathbf{M}$-weighted vector power-function error bound
    $\|\mathbf{v}(\mathbf{x}) - \mathbf{s}_{\mathbf{v}}^0(\mathbf{x})\|_{\mathbf{M}} \le P_{K, \mathbf{X}}(\mathbf{x}) \|\mathbf{L}\|_2 \|\mathbf{v}\|_{\mathcal{H}_K^{n_y}}$
    for $\mathbf{M} = \mathbf{L}\mathbf{L}^{\mathsf{T}}$ (Corollary 2.2).

- **Section 2.3 — Kernel Selection and Input Normalization (`Papers/arxiv_2506_10224/KernelSelection.lean`)**:
  - Radial basis function (RBF) kernels (`rbfKernel`) and all five generator profiles of Table 1:
    Gaussian, basic Matérn, inverse quadratic, inverse multiquadric,
    and thin-plate spline, together with strict positive definiteness of the Gaussian and basic
    Matérn kernels.
  - Feature-map kernels $K(\mathbf{x}, \mathbf{x}') = \boldsymbol{\phi}(\mathbf{x})^{\mathsf{T}} \mathbf{G} \boldsymbol{\phi}(\mathbf{x}')$
    with precomputed operator factorization $\mathbf{s}_{\mathbf{v}}^\gamma(\mathbf{x}) = \mathbf{C}\boldsymbol{\phi}(\mathbf{x})$,
    and hybrid feature-map + RBF kernels (`hybridKernel`, `isStrictlyPosDefKernel_hybridKernel`,
    `hybridKernel_interpolant_eval`).
  - Remark 2.1 min-max data normalization into $[0, 1]$
    with explicit row minima/maxima/ranges (`rowMin`, `rowMax`, `rowRange`,
    `minMaxNormalize_rowMin_rowRange_mem_Icc`, attainment of $0$ and $1$), and a concrete two-node
    Gaussian Kolmogorov RKHS witness (`gaussian_rkhs_vector_representer_witness`).

- **Sections 3.1–3.2, 4, and 6 — Projection-Based, Quadratic-Manifold, and Non-Intrusive ROMs (`Papers/arxiv_2506_10224/ModelReduction.lean`)**:
  - Remark 3.1 compressed Kronecker product
    $\tilde{\mathbf{q}}\,\tilde{\otimes}\,\tilde{\mathbf{q}} \in \mathbb{R}^{r(r+1)/2}$
    removing symmetric quadratic redundancy (`UpperTriIdx`, `card_upperTriIdx`,
    `compressedKronecker`, `compressQuadMatrix`, `mulVec_vecKronecker_eq_compressQuadMatrix`),
    bridged to canonical `Matrix.khatriRao` (`transpose_khatriRao_col`,
    `mul_khatriRao_self_eq_compressQuadMatrix`).
  - Generic projection-based ROMs (Section 3.1), idempotence of $\mathbf{g} \circ \mathbf{h}$ when
    $\mathbf{h} \circ \mathbf{g} = \mathrm{id}$, quadratic manifold (QM) decompression
    $\mathbf{g}(\tilde{\mathbf{q}}) = \bar{\mathbf{q}} + \mathbf{V}\tilde{\mathbf{q}} + \mathbf{W}[\tilde{\mathbf{q}} \otimes \tilde{\mathbf{q}}]$
    and affine compression $\mathbf{h}(\mathbf{q}) = \mathbf{V}^{\mathsf{T}}(\mathbf{q} - \bar{\mathbf{q}})$
    with genuine Fréchet differentiability and chain rules (`hasFDerivAt_qmEncoder`,
    `hasDerivAt_qmEncoder_comp` for Remark 4.1, `hasFDerivAt_qmDecoder`,
    `hasDerivAt_qmDecoder_comp`) and unique regularized Frobenius least-squares minimizer
    (`qmOptMatrix_isUniqueMin`, `transpose_mul_qmOptMatrix`, plus non-uniqueness at $\lambda = 0$
    in `qmRegObjective_zero_nonunique`).
  - Operator Inference (OpInf) regularized least-squares normal equations and dual push-through
    equivalence with feature-map Kernel ROMs when
    $\boldsymbol{\Gamma}^{\mathsf{T}}\boldsymbol{\Gamma} = \gamma \mathbf{G}^{-1}$ (Section 4.3,
    `opInfObjective_le_of_normal_eq`, `kernelRomFeatureOperator_eq_opInfOperator`).
  - Orthogonal POD projection optimality in both pointwise Euclidean norm and relative
    $L^\infty$–$L^2$ error (Section 6.1, `podProjection_error_le`,
    `podProjection_relLinfL2Error_le`), and the 2D Euler specific-volume lifting bijection
    (Section 6.3, `toSpecificVolumeState`, `ofSpecificVolumeState`).

- **Section 3.3 & Appendix A — Intrusive Polynomial Structure Preservation (`Papers/arxiv_2506_10224/IntrusiveStructure.lean`)**:
  - Exact quartic intrusive QM expansion for general uncentered linear-quadratic FOMs
    $\mathbf{f}(\mathbf{q}) = \mathbf{A}\mathbf{q} + \mathbf{H}[\mathbf{q} \otimes \mathbf{q}]$
    (Appendix A, `qmIntrusiveRomRhs_linQuadFomRhs`).
  - Specializations to centered QM (`qmIntrusiveRomRhs_zero_linQuadFomRhs`), centered POD
    (`qmIntrusiveRomRhs_zero_zero_linQuadFomRhs`), and linear FOMs ($\mathbf{H} = \mathbf{0}$), plus
    the 16-term quartic operator transformation under affine input scaling
    $\hat{\mathbf{q}}(t) = \boldsymbol{\Sigma}^{-1}(\tilde{\mathbf{q}}(t) - \bar{\mathbf{x}})$
    (`scaledQuarticRom_expansion`).

- **Section 5.1 — Error Analysis Preliminaries (`Papers/arxiv_2506_10224/ErrorPrelims.lean`)**:
  - Local logarithmic Lipschitz constant $\Lambda_{\mathbf{M}}[\mathbf{b}](\mathbf{x})$
    (Definition 5.1) with its sharp finiteness guard
    `HasFiniteLocalLogLipschitz`, matrix logarithmic norm $\lambda_{\mathbf{M}}(\mathbf{B})$
    (Definition 5.2), Cholesky congruence identification with the maximum
    eigenvalue of $\frac{1}{2}(\tilde{\mathbf{B}} + \tilde{\mathbf{B}}^{\mathsf{T}})$
    (`matrixLogNorm_eq_sup_eigenvalues_symmPart`), and the affine identity
    $\Lambda_{\mathbf{M}}[\mathbf{B}\cdot + \mathbf{d}](\mathbf{x}) = \lambda_{\mathbf{M}}(\mathbf{B})$.
  - Exact `IntervalIntegrable` time-varying scalar Grönwall inequality (Lemma 5.1,
    `gronwall_le_of_hasDerivAt_le`) proved via Vitali–Carathéodory
    lower-semicontinuous majorants, and its regularized weighted-norm extension
    (`qNorm_le_timeVarying_gronwall`).

- **Section 5.2 & Appendices B–C — *A Posteriori* Error and Stability Estimates (`Papers/arxiv_2506_10224/ErrorEstimates.lean`)**:
  - *A posteriori* reconstruction error estimate for Kernel ROMs (Theorem 5.1,
    `kernel_rom_a_posteriori_error`,
    `kernel_rom_a_posteriori_error_of_hasFDerivAt`, `qm_kernel_rom_a_posteriori_error`) and its
    intrusive Galerkin/QM corollary (Corollary 5.1,
    `galerkin_rom_a_posteriori_error`, `qm_galerkin_rom_a_posteriori_error`).
  - Stability estimate for intrusive QM ROMs of linear time-invariant systems (Appendix B,
    Proposition B.1, `lti_qm_rom_dotProduct_deriv_le`,
    `lti_qm_rom_stability`).
  - Latent error estimate between intrusive and Kernel ROMs (Appendix C, Proposition C.1,
    `intrusive_vs_kernel_rom_error`), together
    with a genuine Kolmogorov RKHS counterexample at interior time $t = 1 \in (0, 2)$ to the
    typographical `\hbf` exponent in the printed Equation (C.2)
    (`prop_c1_printed_exponent_counterexample`, documented in `## Formalization Notes`) and a non-degenerate
    joint non-vacuity witness on $\mathbb{R}^2 \to \mathbb{R}^1$ with $\mathbf{M} \ne \mathbf{I}$,
    $\mathbf{W} \ne \mathbf{0}$, $\alpha_P > 0$, and $\alpha_K > 0$
    (`intended_domain_joint_nonvacuity_fin_two`).

Empirical numerical PDE simulation runs and plots in Section 6 (1D advection–diffusion BDF
trajectories, 1D viscous Burgers' trajectories, and 2D Euler–Riemann `pressio-demoapps` finite-volume
runs) are computational benchmarks rather than formal theorems; their underlying algebraic ROM
structures, projection error lower bound, and specific-volume variable transformation are formalized
in `Papers/arxiv_2506_10224/Defs.lean` and `Papers/arxiv_2506_10224/ModelReduction.lean`.

## Section-to-Module Mapping

| Source section (`arXiv:2506.10224v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Kronecker algebra, feature maps, Euler state types | `Papers.arxiv_2506_10224.Defs` | `vecKronecker`, `vecKronecker3`, `vecKronecker4`, `kronecker_mulVec_vecKronecker`, `linQuadFeatureMap`, `quarticFeatureMap`, `concatInputFeatureMap`, `fromCols_mulVec_linQuadFeatureMap`, `fromCols_mulVec_quarticFeatureMap`, `fromCols_mulVec_concatInputFeatureMap`, `EulerConservativeState`, `EulerSpecificVolumeState` |
| Section 2.1 | `Papers.arxiv_2506_10224.KernelInterpolation` | `IsSymmetricKernel`, `sampleKernelMatrix`, `norm_nodalKernelComb_sq`, `scalarKernelObjective`, `regKernelMatrix`, `regKernelCoeffs`, `regKernelInterpolant`, `scalarKernelObjective_regKernelInterpolant_le`, `scalarKernelObjective_eq_iff`, `powerFunction_eq_sqrt`, `abs_sub_kernelInterpolant_le_powerFunction_mul_norm` |
| Section 2.2 | `Papers.arxiv_2506_10224.KernelInterpolation` | `vecRkhsInner`, `vecRkhsNormSq`, `vecRkhsNorm`, `vecKernelObjective`, `vecKernelObjective_eq_sum_scalarKernelObjective`, `vecRegKernelCoeffMatrix`, `vecRegKernelInterpolant`, `vecKernelObjective_vecRegKernelInterpolant_le`, `vecKernelObjective_eq_iff`, `qNorm_sub_vecKernelInterpolant_le`, `qNorm_sub_vecKernelInterpolant_le_of_interpolates` |
| Section 2.3 | `Papers.arxiv_2506_10224.KernelSelection` | `rbfKernel`, `gaussianRbfProfile`, `basicMaternRbfProfile`, `invQuadraticRbfProfile`, `invMultiquadricRbfProfile`, `thinPlateSplineRbfProfile`, `isStrictlyPosDefKernel_rbfKernel_gaussianRbfProfile`, `isStrictlyPosDefKernel_rbfKernel_basicMaternRbfProfile`, `featureMapKernel`, `posSemidef_featureMapKernel`, `featureMapKernel_interpolant_eval`, `hybridKernel`, `isStrictlyPosDefKernel_hybridKernel`, `hybridKernel_interpolant_eval`, `normalizedKernel`, `minMaxNormalize`, `rowMin`, `rowMax`, `rowRange`, `minMaxNormalize_rowMin_rowRange_mem_Icc`, `gaussian_rkhs_vector_representer_witness` |
| Sections 3.1–3.2, 4, and 6 | `Papers.arxiv_2506_10224.ModelReduction` | `transpose_khatriRao_col`, `UpperTriIdx`, `card_upperTriIdx`, `compressedKronecker`, `compressQuadMatrix`, `mulVec_vecKronecker_eq_compressQuadMatrix`, `romProjector_idempotent`, `qmDecoder`, `qmEncoder`, `qmEncoder_qmDecoder`, `qmDecoderJacobian`, `hasFDerivAt_qmEncoder`, `hasDerivAt_qmEncoder_comp`, `hasFDerivAt_qmDecoder`, `hasDerivAt_qmDecoder_comp`, `qmIntrusiveRomRhs`, `qmRegObjective_zero_nonunique`, `qmOptMatrix`, `qmOptMatrix_isUniqueMin`, `transpose_mul_qmOptMatrix`, `opInfObjective`, `opInfObjective_le_of_normal_eq`, `kernelRomFeatureOperator_eq_opInfOperator`, `podProjection_error_le`, `podProjection_relLinfL2Error_le`, `eulerPressure`, `toSpecificVolumeState`, `ofSpecificVolumeState` |
| Section 3.3 & Appendix A | `Papers.arxiv_2506_10224.IntrusiveStructure` | `linQuadFomRhs`, `IsSymmQuadOperator`, `intrusiveQuarticConst`, `intrusiveQuarticLin`, `intrusiveQuarticQuad`, `intrusiveQuarticCub`, `intrusiveQuarticQuart`, `qmIntrusiveRomRhs_linQuadFomRhs`, `qmIntrusiveRomRhs_zero_linQuadFomRhs`, `qmIntrusiveRomRhs_zero_zero_linQuadFomRhs`, `scaledQuarticRom_expansion` |
| Section 5.1 | `Papers.arxiv_2506_10224.ErrorPrelims` | `symmPart`, `localLogLipschitz`, `HasFiniteLocalLogLipschitz`, `qInner_sub_le_localLogLipschitz_of_hasFinite`, `matrixLogNorm`, `choleskyCongruence`, `localLogLipschitz_affine_eq_matrixLogNorm`, `matrixLogNorm_eq_sup_eigenvalues_symmPart`, `gronwall_le_of_hasDerivAt_le`, `qNorm_le_timeVarying_gronwall` |
| Section 5.2 | `Papers.arxiv_2506_10224.ErrorEstimates` | `romReconstructionError`, `romReconstructionError_deriv_decomp`, `errorAlphaP`, `errorAlphaK`, `errorBeta`, `kernel_rom_a_posteriori_error`, `kernel_rom_a_posteriori_error_of_hasFDerivAt`, `qm_kernel_rom_a_posteriori_error`, `galerkin_rom_a_posteriori_error`, `qm_galerkin_rom_a_posteriori_error` |
| Appendix B | `Papers.arxiv_2506_10224.ErrorEstimates` | `lti_qm_rom_dotProduct_deriv_le`, `lti_qm_rom_stability_of_rayleigh_le`, `lti_qm_rom_stability` |
| Appendix C | `Papers.arxiv_2506_10224.ErrorEstimates` | `romLatentError`, `intrusive_vs_kernel_rom_error`, `prop_c1_printed_exponent_counterexample`, `intended_domain_joint_nonvacuity_fin_two` |
