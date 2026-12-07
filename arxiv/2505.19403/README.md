# ICS for Complex Data with Application to Outlier Detection for Density Data (`arXiv:2505.19403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, coordinate-free Invariant Coordinate Selection (ICS) theory, weighted covariance scatter operators, Bayes Hilbert spaces, compositional/functional/distributional reductions, and ICS outlier distances from `arXiv:2505.19403v1`.

## Source & Attribution

- **Title**: *ICS for complex data with application to outlier detection for density data*
- **Author(s)**: Camille Mondon, Huong Thi Trinh, Anne Ruiz-Gazen, Christine Thomas-Agnan
- **Copyright**: Copyright © 2025 Camille Mondon, Huong Thi Trinh, Anne Ruiz-Gazen, Christine Thomas-Agnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19403 (`arXiv:2505.19403v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2505.19403v1` (`index.tex`).
- **Formalized mathematical scope**:
  - Sections 2.1–2.6 (coordinate-free ICS, weighted covariance operators, ICS in coordinates, compositional data, functional data, and density data, including Section 2.6.1 on compositional splines and the theoretical portions of Section 2.6.2 on preprocessing) and Section 3.1 (ICS outlier detection).
  - Full Appendix (scatter operator definition, Proposition 2, Courant–Fischer variational characterization, Proposition 3, Bayes Hilbert spaces inner product and centered covariance formulas, compositional ZB-spline and CB-spline expansions, and proofs of Proposition 1, Corollary 1, Corollary 2, and Proposition 3).
- **Out-of-scope empirical material**: Sections 3.2–5 (toy example simulations, comparison with other methods, real-data application, Figures 1–12, and Table 1) report Monte Carlo simulations, parameter-sensitivity grids, R package benchmarks (`ICS`, `ICSOutlier`, `fda`, `fdaoutlier`), and Vietnamese temperature dataset analyses rather than mathematical theorems, and are outside the formal theorem scope.
- **Documented source discrepancies**: Three statement discrepancies in `arXiv:2505.19403v1`—regarding strict positivity of eigenvalues in Proposition 2, closure of probability densities under powering in the Bayes space Appendix, and missing centering in the expanded lines of the Appendix Bayes covariance display—are documented alongside compiling Lean counterexamples and sharp repaired formulations in [Formalization Notes](#formalization-notes) and [`Papers/arxiv_2505_19403/Errata.lean`](Papers/arxiv_2505_19403/Errata.lean).

## Module Architecture & Section Mapping

All declarations are isolated inside `namespace Papers.arxiv_2505_19403`, built directly on canonical upstream carriers (`ProbabilityTheory.centeredCovarianceOperator`, `ContinuousLinearMap.metricChangeTransport`, `Matrix.gram`, `Matrix.covSqrt`, `TauCeti.Probability.empiricalFiniteMeasure`, `ProbabilityTheory.mahalanobisSq`, `MeasureTheory.Measure.quantile`, `Convexity.openSimplex`, `Statistics.simplexPerturb`, `Statistics.alr`, `EuclideanSpace.zeroSumHyperplane`, `MeasureTheory.zeroMeanL2`, and `BSpline.basis` / `BSpline.currySchoenberg`).

| Module | Paper Section / Results | Main Formalized Declarations |
| :--- | :--- | :--- |
| [Scatter.lean](Papers/arxiv_2505_19403/Scatter.lean) | Sec. 2.1 & Appendix (scatter operator and ICS definitions, covariance operator, Proposition 3) | `IsAffineInvariant`, `IsScatterOperator`, `covOp`, `covOp_affine`, `covOp_isScatterOperator`, `IsICSSolution`, `invariantCoordAt`, `invariantCoord`, `isICSSolution_euclidean_iff_matrix`, `dualEigenbasis`, `prp_reconstruction` |
| [Spectral.lean](Papers/arxiv_2505_19403/Spectral.lean) | Sec. 2.1 & Appendix (Proposition 1, Proposition 2, Courant–Fischer characterization) | `pushforwardSet`, `pushforwardScatter`, `prp_isometry`, `whitenedOp`, `prp_existence`, `prp_existence_pos_of_isUnit`, `prp_existence_spectrum_unique`, `prp_existence_of_scatter`, `isGreatest_rayleigh_ics` |
| [WeightedCov.lean](Papers/arxiv_2505_19403/WeightedCov.lean) | Sec. 2.2 & Appendix (weighted covariance operator, `Cov` and `Cov₄` examples, Corollary 1) | `weightedCenteredRV`, `weightedCovDomain`, `weightedCovOp`, `weightedCovOp_affine`, `weightedCovOp_isScatterOperator`, `weightedCovOp_one`, `cov4Weight`, `cov4Op`, `mem_weightedCovDomain_cov4_iff`, `cor_isometry_covw` |
| [BayesSpace.lean](Papers/arxiv_2505_19403/BayesSpace.lean) | Appendix (Bayes Hilbert spaces, inner product formulas, centered Bayes covariance lines 1–2) | `HasSquareLogIntegrable`, `IsBayesDensity`, `bayesClrFun`, `bayesClr`, `bayesClrInvFun`, `BayesSpace`, `bayesClrIsometry`, `bayesInner_eq_double_integral`, `lebesgueIoo`, `bayesExpectation`, `bayesCovOp`, `bayesCovOp_eq_covOp_clr` |
| [Coordinates.lean](Papers/arxiv_2505_19403/Coordinates.lean) | Sec. 2.3 (ICS in coordinates, Corollary 2, empirical ICS) | `basisGram`, `coordVec`, `gramSqrtIso`, `basisCoordMatrix`, `cor_coord`, `cor_coord_matrix`, `dualEigenbasis_coordMatrix`, `empirical_covOp_inner`, `mem_weightedCovDomain_empirical_iff`, `empirical_weightedCovOp_inner`, `weightedCovOp_eq_empirical_of_map` |
| [OutlierDistance.lean](Papers/arxiv_2505_19403/OutlierDistance.lean) | Sec. 3.1 (ICS outlier detection) | `truncatedReconstructionAt`, `icsDistSqAt`, `icsDistAt`, `norm_metricChangeTransport_truncatedReconstructionAt_sub`, `norm_sq_truncatedReconstructionAt_one_sub`, `icsDistSqAt_eq_mahalanobisSq`, `icsDistSq_affine`, `IsICSOutlier`, `icsOutlierIndices`, `icsDistSqQuantile`, `icsDistSqQuantile_multivariateGaussian_eq_chiSquared` |
| [CompositionalSplines.lean](Papers/arxiv_2505_19403/CompositionalSplines.lean) | Sec. 2.6.1 & Appendix (compositional ZB-spline and CB-spline expansions) | `numInteriorKnots`, `zbDim`, `bsplineL2`, `splineSubspace`, `bsplineBasis`, `zbSplineFun`, `zbSplineL2`, `zbSplineSubspace`, `zbSplineBasis`, `cbSplineFun`, `cbSplineElem`, `cbSplineSubspace`, `cbToZbIsometry`, `cbSplineBasis`, `expansion_cbSpline`, `expansion_clr_zbSpline` |
| [Compositional.lean](Papers/arxiv_2505_19403/Compositional.lean) | Sec. 2.4 (compositional data, Aitchison simplex, ALR reduction) | `AitchisonSimplex`, `simplexClrIso`, `ics_aitchison_iff_clr`, `ics_aitchison_iff_ilr`, `alrBasis`, `alrCoord`, `aitchisonGramMatrix`, `basisGram_alrBasis_eq`, `clrTruncated`, `aitchisonGramMatrix_mulVec_alrCoord`, `sec_icscoda_alr_equiv` |
| [FunctionalAndDistributional.lean](Papers/arxiv_2505_19403/FunctionalAndDistributional.lean) | Sec. 2.5 (functional data) & Sec. 2.6 / 2.6.2 (density data and preprocessing) | `ics_functionalSubspace_cor_coord`, `orthonormalCoordIso`, `truncatedHilbertSubspace`, `truncatedHilbertBasis`, `ics_truncatedHilbert_iff`, `const_mem_splineSubspace`, `mplZeroMeanProj`, `mplBayesProj`, `integral_sq_iteratedDeriv_three_eq_zero_iff`, `quadraticLogSubspace`, `finrank_quadraticLogSubspace`, `ics_cbSpline_iff_zbSpline`, `ics_cbSpline_coord_equiv` |
| [Errata.lean](Papers/arxiv_2505_19403/Errata.lean) | Statement discrepancies, precision notes, and intended-domain witnesses | `prp_existence_zero_eigenvalue_counterexample`, `bayesDensity_closure_counterexample`, `eq_covw2_uncentered_counterexample`, `reconstruction_norm_precision_note`, `quadraticLogSubspace_finrank_precision_note`, `nonelliptical_fin2_cov_cov4_witness`, `aitchison_fin3_nonvacuity_witness`, `cbSpline_fin2_nonvacuity_witness` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_19403
lake exe axioms --module Papers.arxiv_2505_19403
```

## Formalization Notes

All entries below apply strictly to the compiled source `index.tex` (`arXiv:2505.19403v1`) and are accompanied by compiling Lean 4 counterexamples and repaired formulations on genuine canonical carriers in [`Errata.lean`](Papers/arxiv_2505_19403/Errata.lean).

### Statement Discrepancies

### 1. Strict positivity of ICS eigenvalues (Proposition 2, `index.tex:1821-1822`, `arXiv:2505.19403v1`)

- **Compiled source statement**: Under `S₁, S₂` scatter operators on an affine-invariant integrable set `ℰ` and `X ∈ ℰ` with `S₁[X]` an automorphism, the proposition states that there exists a solution `(H, Λ)` to `ICS(X, S₁, S₂)` and that `Λ` is a non-increasing sequence of **positive** real numbers (`0 < Λ j`).
- **Discrepancy**: In general, `S₂[X]` is only assumed to be non-negative symmetric (`IsPositive`), not injective or invertible. When `ker(S₂[X]) ≠ {0}`, zero appears as an ICS eigenvalue even though `S₁[X]` is an automorphism.
- **Lean counterexample**: [`prp_existence_zero_eigenvalue_counterexample`](Papers/arxiv_2505_19403/Errata.lean) constructs a 6-point uniform empirical sample `zeroEigSample` in `EuclideanSpace ℝ (Fin 2)` with `S₁ = covOp P` (diagonal `(1/3, 2/3)`, hence invertible) and `S₂ = weightedCovOp P indicatorWeight` using the measurable weight `w(r) = 1_{r² ≤ 2}` (which vanishes on points with squared Mahalanobis radius `3 > 2`, yielding diagonal `(0, 2/3)`). Both `S₁` and `S₂` are affine-equivariant scatter operators on `weightedCovDomain P _ 1 ∩ weightedCovDomain P _ indicatorWeight`, yet the unique ICS spectrum is `Λ = ![1, 0]` (`¬ 0 < Λ 1`).
- **Repaired formulation**: [`prp_existence`](Papers/arxiv_2505_19403/Spectral.lean) proves `∀ j, 0 ≤ Λ j` under `IsUnit (S₁ X)` and `(S₂ X).IsPositive`, while [`prp_existence_pos_of_isUnit`](Papers/arxiv_2505_19403/Spectral.lean) (linked via [`prp_existence_sharp_repair_reference`](Papers/arxiv_2505_19403/Errata.lean)) establishes strict positivity `∀ j, 0 < Λ j` under the additional hypothesis `IsUnit (S₂ X)`.

### 2. Non-closure of probability densities under Bayes-space powering (`index.tex:1884-1910`, `arXiv:2505.19403v1`)

- **Compiled source statement**: The Appendix identifies the Bayes space `B²(a, b)` directly with square-log-integrable probability densities `f` satisfying `∫_a^b f dλ = 1`, defines `clr⁻¹(u) = exp(u) / ∫_a^b exp(u) dλ`, and defines perturbation `⊕` and powering `⊙` on this space by transporting the vector-space operations of `L²₀(a, b)`.
- **Discrepancy**: Scalar multiplication `r ⊙ f` inside `L²₀(a, b)` scales `clr(f)` by `r`, and `exp(r · clr(f))` need not belong to `L¹(a, b)` when `r > 1`. Consequently, the subset of normalized probability densities is not closed under powering (`⊙`) or perturbation (`⊕`), and `clr⁻¹(u)` is not defined on all of `L²₀(a, b)`.
- **Lean counterexample**: [`bayesDensity_closure_counterexample`](Papers/arxiv_2505_19403/Errata.lean) takes `f(t) = (1/2) t^{-1/2}` (`invSqrtDensity`) on `(0, 1)` with Lebesgue measure `lebesgueIoo 0 1`. It proves `HasSquareLogIntegrable (lebesgueIoo 0 1) invSqrtDensity` and `∫_{(0,1)} f = 1` (`IsBayesDensity`), whereas `exp(2 · bayesClrFun f)` is a positive constant multiple of `t ↦ t⁻¹`, which is not integrable on `(0, 1)` (`not_integrableOn_exp_two_mul_clr_invSqrtDensity`), so no `IsBayesDensity g` satisfies `bayesClr g = 2 • bayesClr f` (`bayesDensity_not_closed_under_powering`).
- **Repaired formulation**: [`BayesSpace`](Papers/arxiv_2505_19403/BayesSpace.lean) is defined as the standard quotient of positive square-log-integrable functions modulo positive scalar multiples (`bayesSetoid`), transported from `L²₀(μ)` via `bayesClrIsometry`, which is genuinely a complete real Hilbert space under perturbation and powering (`bayesClr_bayesClrInvFun` applies when `exp ∘ u ∈ L¹(μ)`, which holds automatically on bounded spline subspaces `zbSplineSubspace` via `isBayesDensity_cbSplineFun`).

### 3. Missing centering in the expanded lines of the Appendix Bayes covariance display (`index.tex:1938-1939`, `arXiv:2505.19403v1`)

- **Compiled source statement**: In the Appendix Bayes covariance display, lines (1)–(2) define the Bayes expectation `𝔼^{B²}[f] = clr⁻¹(𝔼[clr f])` and centered covariance `Cov^{B²}[f] g = 𝔼^{B²}[⟨f ⊖ 𝔼^{B²}[f], g⟩_{B²} ⊙ (f ⊖ 𝔼^{B²}[f])]`, after which lines (3)–(4) write `clr⁻¹ 𝔼[⟨f, g⟩_{B²} clr f]` and `clr⁻¹ 𝔼[⟨clr f, clr g⟩_{L²₀} clr f]` without subtracting `𝔼[clr f]`.
- **Discrepancy**: Omitting the centering `f ⊖ 𝔼^{B²}[f]` (equivalently `clr f - 𝔼[clr f]`) changes the operator whenever `𝔼[clr f] ≠ 0`.
- **Lean counterexample**: [`eq_covw2_uncentered_counterexample`](Papers/arxiv_2505_19403/Errata.lean) takes `P = Measure.dirac ()` and the constant deterministic non-uniform element `F _ = nonUniformBayesElem` (`clr⁻¹(t ↦ t - 1/2)`) in `BayesSpace (lebesgueIoo 0 1)`. Here `covOp P F = 0` (`bayesCovOp P F = 0`), whereas the uncentered integrals `∫ ω, ⟪u₀, u₀⟫ • u₀ ∂P` and its `B²` counterpart are strictly nonzero (`≠ 0`).
- **Repaired formulation**: [`bayesCovOp_eq_covOp_clr`](Papers/arxiv_2505_19403/BayesSpace.lean) and [`bayesCovOp_apply_eq_bayesExpectation`](Papers/arxiv_2505_19403/BayesSpace.lean) formalize lines (1)–(2) with exact centering `f ⊖ 𝔼^{B²}[f]`.

### Formalization Precision Notes

These notes document minor imprecisions or indexing slips in `arXiv:2505.19403v1` that do not affect the truth of the main theorems once made explicit:

1. **Reconstruction norm in ICS distance (Section 3.1, `index.tex:1010-1015`)**: The text states that the squared `κ`-component ICS distance `∑_{j=1}^κ z_{ji}²` equals the squared Euclidean norm of the `κ`-component reconstructed centered observation. For a general scatter operator `S₁[X]`, this equality holds in the `S₁[X]`-Mahalanobis (whitened) norm `‖S₁[X]^{-1/2}(r_κ - μ)‖²` ([`norm_metricChangeTransport_truncatedReconstructionAt_sub`](Papers/arxiv_2505_19403/OutlierDistance.lean)), reducing to the ambient Euclidean norm `‖r_κ - μ‖²` when `S₁[X] = I` ([`norm_sq_truncatedReconstructionAt_one_sub`](Papers/arxiv_2505_19403/OutlierDistance.lean)). [`reconstruction_norm_precision_note`](Papers/arxiv_2505_19403/Errata.lean) exhibits `Cov[X] = diag(4, 1)` where the ambient norm squared is `4` while `icsDistSqAt = 1`.
2. **Dimension of the quadratic-log exponential family (Section 3.2, `index.tex:1185`)**: The family of densities on `(a, b)` whose logarithm is a quadratic polynomial `c₀ + c₁ t + c₂ t²` is described as generating a 3-dimensional affine subspace of `B²(a, b)`. Because constant offsets `c₀` vanish under `clr` normalization, the subspace [`quadraticLogSubspace`](Papers/arxiv_2505_19403/FunctionalAndDistributional.lean) actually has vector-space (and affine) dimension `2` whenever `a < b` ([`finrank_quadraticLogSubspace`](Papers/arxiv_2505_19403/FunctionalAndDistributional.lean), [`quadraticLogSubspace_finrank_precision_note`](Papers/arxiv_2505_19403/Errata.lean)).
3. **Minor indexing conventions (Section 2.4 and Appendix, `index.tex:754`, `1957-1960`)**: In Section 2.4 (`index.tex:754`), the ALR denominator index on `𝒮^{p+1}` is written `1 ≤ j ≤ p`, whereas any of the `p + 1` parts `i₀ : Fin (p + 1)` may be chosen ([`alrBasis`](Papers/arxiv_2505_19403/Compositional.lean), [`sec_icscoda_alr_equiv`](Papers/arxiv_2505_19403/Compositional.lean)). In the compositional splines Appendix (`index.tex:1957-1960`), the ZB-spline basis is typeset as `Z = {Z₁, …, Z_{k+d-1}}` with inside knots `{γ₁, …, γ_d}` before immediately stating dimension `p = k + d` and `C = {C₁, …, C_p}` (matching `index.tex:882-888`); [`CompositionalSplines.lean`](Papers/arxiv_2505_19403/CompositionalSplines.lean) uses the consistent dimension `zbDim d m = numInteriorKnots d m + d` with `k = numInteriorKnots d m` interior knots.
