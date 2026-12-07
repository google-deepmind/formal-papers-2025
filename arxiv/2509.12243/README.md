# Bi-fidelity Interpolative Decomposition for Multimodal Data (`arXiv:2509.12243v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, probabilistic bounds, linear-operator
perturbation estimates, and analytical benchmark models from *Bi-fidelity Interpolative
Decomposition for Multimodal Data* (`arXiv:2509.12243v1`).

## Source & Attribution

- **Title**: *Bi-fidelity Interpolative Decomposition for Multimodal Data*
- **Author(s)**: Murray Cutforth, Tiffany Fan, Tony Zahtila, Alireza Doostan, Eric Darve
- **Copyright**: Copyright © 2025 Murray Cutforth, Tiffany Fan, Tony Zahtila, Alireza Doostan, Eric Darve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12243 (`arXiv:2509.12243v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 3.1 & Appendix A (`DeterministicID.lean`)**: Parametric data and column-skeleton
    matrices, deterministic single-fidelity and bi-fidelity interpolative decompositions,
    column-pivoted QR basis index extraction, partitioned QR interpolation rules, and Frobenius
    residual preservation.
  - **Appendix B exact & linear-operator perturbation theory (`LinearOperatorID.lean`)**: Exact
    rank-$r$ interpolative decomposition existence with entrywise bound $|C_{ij}| \le 1$,
    Proposition 3 (both in the Moore–Penrose least-squares form $\bm{L}_r^+ \bm{L} = \bm{C}_H \iff
    \mathrm{rank}(\bm{L}_r) = r$, the normal-equation inverse form, and solution-set uniqueness),
    rank necessity $\mathrm{rank}(\bm{H}) \le \mathrm{rank}(\bm{T})$ and $2 \times 2$
    non-sufficiency, and lower/upper Frobenius and spectral perturbation bounds via $\|\bm{T}\|_2$
    and $\|\bm{T}^{-1}\|_2$.
  - **Appendix B singular-value error bounds & counterexample (`InterpolativeErrorBounds.lean`,
    `BifidelityMRTBounds.lean`)**: Full proof under standard Lean axioms of the Gu–Eisenstat /
    Martinsson–Rokhlin–Tygert bounded interpolative decomposition theorem (in
    `PaperLib.NumericalAnalysis.LinearAlgebra.InterpolativeDecomposition`), a standing-assumption
    $3 \times 3$ counterexample to the literal Frobenius-norm transcription of Eq. (B.6), and both
    spectral-norm and Frobenius-norm repaired bi-fidelity singular-value bounds (see
    `## Formalization Notes` below).
  - **Section 3.2, Section 3.4 (Proposition 1), & Section 3.5 (Proposition 2)
    (`MixtureTransferAndMismatch.lean`, `MixtureAndNestedBinomial.lean`)**: Conditional $K$-mode
    mixture densities, mode-matched high-fidelity transfer and bimodal mismatch failure, sharp
    two-sided bounds and $r \to \infty$ asymptotics for the basis mismatch probability $P(\mathrm{MM})$
    (proved both for i.i.d. draws and for arbitrary or adaptive low-fidelity basis selection), and
    the nested binomial Markov kernel model $\mathrm{Binomial}(S, p_1)/S$ with
    $p_1 \sim \mathrm{Binomial}(N_S, \pi)/N_S$ establishing unbiasedness $\mathbb{E}[\hat{\pi}] = \pi$,
    the law of total variance decomposition,
    $\mathrm{Var}(\hat{\pi}) = \pi(1-\pi)\frac{N_S + S - 1}{N_S S}$, and
    $\mathrm{Var}(\hat{\pi}) \to 0$ as $N_S, S \to \infty$.
  - **Section 3.3, Section 3.4, Appendix C (Algorithms 2–3), & Section 5.1
    (`MultiModalBasisSelection.lean`, `MultiModalAlgorithm.lean`, `MultiModalAndBenchmarks.lean`)**:
    Expected and Sample Average Approximation (SAA) basis-selection losses with minimizer attainment,
    column-bootstrapped SAA ensembles, Frobenius comparison against vertically-stacked QR,
    Metropolis acceptance probabilities, Tikhonov matrix ridge regression uniqueness for
    $\lambda > 0$ and $\lambda \to 0^+$ convergence to Moore–Penrose least squares, Bayes MAP mode
    classification, mode-matched resampling (`resample`) and exact mode-matched bi-fidelity
    recovery, rank-$3$ structure of the bimodal quadratic benchmark, strict positive definiteness and
    invertibility of the row-normalized Gaussian convolution operator $\bm{T}$ on any injective
    spatial grid, supercritical pitchfork bifurcation equilibria, global ODE trajectory convergence
    with equal branch probability, and the two-mode stochastic Lotka–Volterra mixture model (see
    `## Formalization Notes` below).
- **Empirical / numerical scope boundary**: Sections 5.2–5.4 report numerical experiments
  (Runge–Kutta RK5(4)/RK3(2) time-stepping curves, empirical 50-sample Wasserstein-1 histograms,
  and 15M-point 3D compressible reacting Navier–Stokes GPU simulations of a laser-ignited
  methane-oxygen rocket combustor post-processed with SALib sensitivity indices). Those empirical
  simulation campaigns contain no formal theorem statements and are outside the formalization scope;
  all analytical equations and model properties stated in Section 5.1 are formalized.

## Formalization Notes

Two localized statement discrepancies in `arXiv:2509.12243v1` have explicit standing-assumption
counterexamples and repaired formulations in this formalization:

1. **Spectral vs. Frobenius norm in Appendix B (`sections/A-appendix.tex:86-89`, Eq. (B.6), `arXiv:2509.12243v1`)**:
   Line 86 cites Martinsson, Rokhlin, and Tygert (2011, Lemma 3.2) as providing the Frobenius-norm
   interpolative decomposition bound $\|\widehat{\bm{L}} - \bm{L}\|_F \le \sqrt{r(N - r) + 1}\,\sigma_{r+1}(\bm{L})$
   and substitutes it into $\|\widehat{\bm{H}} - \bm{H}\|_F \le \|\bm{T}^{-1}\|_2 \|\widehat{\bm{L}} - \bm{L}\|_F$
   to state $\|\widehat{\bm{H}} - \bm{H}\|_F \le \|\bm{T}^{-1}\|_2 \sqrt{r(N - r) + 1}\,\sigma_{r+1}(\bm{L})$.
   In Martinsson, Rokhlin, and Tygert (2011, Lemma 3.2), the factor
   $\sqrt{r(N - r) + 1}\,\sigma_{r+1}(\bm{L})$ bounds the **spectral $\ell_2$ operator norm**
   $\|\widehat{\bm{L}} - \bm{L}\|_2$ rather than the Frobenius norm $\|\widehat{\bm{L}} - \bm{L}\|_F$.
   - **Standing-assumption counterexample**: `Papers.arxiv_2509_12243.exists_counterexample_appendixB_frobenius_eq_B6`
     (with `M_L = M_H = N = 3`, `r = 1`, `T = I_3`, `H = I_3 + 1 1^T`, `rank(H) = 3 > r`,
     singular values `(4, 1, 1)` so `sigma_2(L) = 1`) proves that for **every** column basis
     `J : Fin 1 -> Fin 3` and **every** `1 x 3` coefficient matrix `C_L`,
     `‖L̂ - L‖_F^2 = ‖Ĥ - H‖_F^2 >= 11 / 3 > 3`, while an explicit bounded interpolation rule
     attains `‖L̂ - L‖_2 <= √3` (`Papers.arxiv_2509_12243.l2_opNorm_idApprox_counterexampleOpt_le`).
   - **Repaired statements**: `Papers.arxiv_2509_12243.exists_bifidelity_l2_opNorm_le_mrt_bound`
     proves the exact `√(r(N - r) + 1)` bound in the spectral $\ell_2$ operator norm, while
     `Papers.arxiv_2509_12243.exists_interpRule_bifidelity_bounds` and
     `Papers.arxiv_2509_12243.exists_basis_pinv_bifidelity_frobenius_bound` prove the sharp
     Frobenius bounds with single-singular-value factor `√((r + 1)(N - r))` and with the
     Eckart–Young tail `(∑_{j >= r+1} σ_j(L)^2)^{1/2}`.

2. **Omitted exponential in the Lotka–Volterra hyperplane sigmoid formula (`sections/5-experiments.tex:74-75`, Eq. (33), `arXiv:2509.12243v1`)**:
   Line 74 describes $\phi(\bm{\xi})$ as "a sigmoid transformation of a hyperplane in the
   $\bm{\xi}$-space" for a two-component discrete mixture over $\bm{\xi} \in [0, 1]^2$, but prints
   $\phi(\bm{\xi}) = 1 / (1 + \bm{n} \cdot \bm{\xi} - m)$ with $\bm{n} = [10, 10]/\sqrt{2}$ and
   $m = 5\sqrt{2} - 0.5$, omitting $\exp$ in the denominator.
   - **Standing-assumption counterexample**: `Papers.arxiv_2509_12243.lotkaPrintedPhi_not_unitInterval_on_unitSquare`
     verifies on `[0, 1]^2` that `lotkaPrintedPhi ![0, 0] < 0`, `1 < lotkaPrintedPhi ![9/20, 9/20]`,
     and `1 + lotkaHyperplaneScore ![t, t] = 0` at `t = (1 - 3 / (10 * √2)) / 2 ∈ [0, 1]`, so
     `![lotkaPrintedPhi ξ, 1 - lotkaPrintedPhi ξ]` fails to define simplex weights on `[0, 1]^2`.
   - **Repaired statements**: `Papers.arxiv_2509_12243.lotkaLogisticPhi` restores the logistic
     sigmoid $\phi_{\mathrm{sig}}(\bm{\xi}) = 1 / (1 + \exp(-(\bm{n} \cdot \bm{\xi} - m)))$,
     proving $\phi_{\mathrm{sig}}(\bm{\xi}) \in (0, 1)$ (`Papers.arxiv_2509_12243.lotkaLogisticPhi_mem_Ioo`),
     valid simplex mixture weights (`Papers.arxiv_2509_12243.isSimplexWeights_lotkaLogistic`), and
     the unit-mass mixture measure (`Papers.arxiv_2509_12243.isProbabilityMeasure_lotkaMixtureMeasure`).

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2509.12243v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §3.1 Bi-fidelity ID; §3.3 Eq. (11); App. A Alg. 1 | `Papers.arxiv_2509_12243.DeterministicID` | `dataMatrix`, `skeletonMatrix`, `idApprox`, `bifidelityApprox`, `deterministicBifidelityID`, `permColMatrix`, `setOf_permColMatrix_argmax_eq_image`, `idApprox_eq_of_colPivotedQR`, `frobenius_sub_idApprox_colPivotedQR_eq` |
| App. B Prop. 3 & linear-operator bounds (lines 42–85) | `Papers.arxiv_2509_12243.LinearOperatorID` | `exists_isInterpolativeDecomp_of_rank_eq`, `prop_linear_op_pinv_eq_iff`, `prop_linear_op_gram_inv_eq_iff`, `prop_linear_op_unique_interp_iff`, `bifidelityApprox_eq_of_linear_op_full_col_rank`, `rank_le_rank_op_of_skeleton_full_rank`, `div_opNorm_frobenius_sub_lowFidelity_le`, `frobenius_sub_highFidelity_le_inv_opNorm_mul` |
| App. B Singular-value ID bounds & counterexample (lines 86–90) | `Papers.arxiv_2509_12243.InterpolativeErrorBounds` | `colBasisMatrix`, `idErrorFactor`, `exists_isInterpolativeDecomp_of_rank_le`, `exists_interpRule_spectral_frobenius_and_tail_bounds`, `frobenius_idApprox_pinv_mul_le`, `exists_counterexample_appendixB_frobenius_eq_B6` |
| App. B Repaired bi-fidelity singular-value bounds (lines 86–90) | `Papers.arxiv_2509_12243.BifidelityMRTBounds` | `l2_opNorm_bifidelityApprox_sub_le_of_mrt_id`, `exists_bifidelity_l2_opNorm_le_mrt_bound`, `exists_interpRule_bifidelity_bounds`, `exists_basis_pinv_bifidelity_frobenius_bound`, `exists_interpRule_deterministicBifidelityID_bounds`, `exists_strict_approx_bifidelity_mrt_witness_fin_three` |
| §3.2 Multi-modal mixtures; §3.4 Prop. 1 (Eqs. (7), (10)) | `Papers.arxiv_2509_12243.MixtureTransferAndMismatch` | `IsSimplexWeights`, `mixtureDensity`, `condMixtureDensity`, `integral_condMixtureDensity_eq_one`, `modeMatched_highFidelity_eq_of_injective_mulVec`, `exists_bimodal_transfer_failure_of_mismatch`, `basisMismatchEvent`, `prop_basisMismatch_bounds_iid`, `prop_basisMismatch_bounds_of_indep_highFidelity`, `tendsto_basisMismatch_one_of_maxMixtureWeight_lt_one` |
| §3.5 Proposition 2 (nested binomial estimator) | `Papers.arxiv_2509_12243.MixtureAndNestedBinomial` | `nestedBinomialKernel`, `nestedBinomialMeasure`, `condExp_nestedMixtureEstimator_ae_eq`, `condVar_nestedMixtureEstimator_ae_eq`, `integral_nestedMixtureEstimator`, `variance_nestedMixtureEstimator_eq_add_condVar`, `variance_nestedMixtureEstimator`, `tendsto_variance_nestedMixtureEstimator_zero`, `variance_nestedMixtureEstimator_same` |
| §3.3 Basis selection (Eqs. 12–16: SAA, bootstrap, vertical stacking, SA) | `Papers.arxiv_2509_12243.MultiModalBasisSelection` | `leastSquaresInterpMatrix`, `basisSelectionLoss`, `expectedBasisLoss`, `exists_minimizer_expectedBasisLoss`, `saaBasisLoss`, `exists_minimizer_saaBasisLoss`, `bootstrapColMatrix`, `bootstrapColEnsemble`, `verticalStackMatrix`, `saaBasisLoss_le_verticalStackMatrix_error`, `metropolisAcceptProb` |
| §3.3 Ridge regression (Eq. 18) & App. C Algs. 2–3 | `Papers.arxiv_2509_12243.MultiModalAlgorithm` | `ridgeMatrixObjective`, `ridgeInterpWeights`, `isLeast_and_unique_ridgeMatrixObjective`, `tendsto_ridgeInterpWeights_zero`, `matchingSampleIndices`, `bayesModeLabel`, `resampleMatrix`, `resampledModeLabel`, `multiModalIDRealization`, `multiModalIDRealization_exact_of_mode_linear_op` |
| §3.4 Toy example (Eqs. (19)–(20)) & §5.1.A–C analytical benchmarks | `Papers.arxiv_2509_12243.MultiModalAndBenchmarks` | `bimodalQuadraticMatrix`, `rank_bimodalQuadraticMatrix_eq_three`, `gaussianKernelMatrix`, `posDef_gaussianKernelMatrix`, `gaussianConvMatrix`, `isUnit_gaussianConvMatrix`, `toy_gaussian_multiModalID_exact`, `pitchforkRHS`, `pitchforkSol`, `tendsto_pitchforkSol_pos`, `lotkaVolterraRHS`, `lotkaPrintedPhi_not_unitInterval_on_unitSquare`, `lotkaLogisticPhi`, `isSimplexWeights_lotkaLogistic` |
