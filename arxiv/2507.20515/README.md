# `arXiv:2507.20515` — An Image Noise Level Estimation Based on Tensor T-Product

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hanxin Liu and Yisheng Song, *"An Image Noise Level Estimation Based on
Tensor T-Product"* (`arXiv:2507.20515`, `20250728-T-Product.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, spectral decompositions, deterministic sample-moment bounds, probabilistic
Gamma $L^1$/$L^2$/Chebyshev repairs, gradient-descent convergence theorems, Algorithm 1 pipeline,
and accuracy metrics are proved in Lean 4, together with a formal refutation under standard Lean
axioms of the literal deterministic statement of **Theorem 2** under Gamma Assumption 1 (omitting
solely unconditional Eq. (22) which depends directly on literal Theorem 2).

## Formalization Notes

Compiled-source statement discrepancies in Hanxin Liu and Yisheng Song, *"An Image Noise Level
Estimation Based on Tensor T-Product"* (`arXiv:2507.20515`,
`20250728-T-Product.tex`), together with Lean 4 counterexamples,
refutations, and amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Theorem 2 (Eq. (9), `20250728-T-Product.tex:211-214`) and Proof Equations (Eqs. (11)–(13), `20250728-T-Product.tex:236-264`)

- **Note**: Theorem 2 asserts deterministically under Assumption 1 that for the
  $r$ smallest eigenvalues $\lambda_1, \dots, \lambda_r$ of $\mathrm{bdiag}(B)$ there exist
  weights $\theta_1, \dots, \theta_n$ ($n \le r$) with $\sum_{i=1}^n \theta_i = 1$ satisfying
  $\sigma^2 - \sqrt{2r}\,\sigma^2/\sqrt{s-1} \le \sum_{i=1}^n \theta_i \lambda_i \le \sigma^2 + \sqrt{2r}\,\sigma^2/\sqrt{s-1}$.
  Because each Gamma-distributed eigenvalue exceeds $\sigma^2 + \sqrt{2r}\,\sigma^2/\sqrt{s-1}$
  with strictly positive probability, no deterministic or pointwise choice of weights with
  $\sum_{i=1}^n \theta_i = 1$ satisfies the inequality across all realizations. In the paper's
  proof, Eq. (11) conflates the random sample mean $\bar{\lambda}^3$ with the population
  expectation $E(\Sigma_{\mathcal{A}^3}) = \sigma^2$; Eq. (12) writes
  $D(\Sigma_{\mathcal{A}^3}) = 2r\sigma^4/(s-1)$ while Eq. (13) sums $2\sigma^4/(s-1)$
  per eigenvalue, replaces the random sum $\sum (\lambda_j^3)^2$ by $\sum E[(\Sigma_{\mathcal{A}^3})^2]$
  without taking expectation on the left-hand side, and omits the squares on $\sigma^2$ in line 251
  ($r_3 \sigma^2 - r_3 \sigma^2$).
- **Formal refutation (standard Lean axioms)**:
  `Papers.arxiv_2507_20515.theorem2_literal_disproof` proves under all standing assumptions
  ($s \ge 2$, $\sigma > 0$, $1 \le n \le 3m$, and any $r$) on the Hermitian positive-semidefinite
  block-diagonal Gamma model `Papers.arxiv_2507_20515.gammaCovTensor` (jointly inhabited via
  `Papers.arxiv_2507_20515.gammaAssumption1Model_nonvacuous`, where every ascending eigenvalue has
  exact pushforward law `assumption1GammaMeasure s σ`) that the event on which no affine
  combination $\sum_{i=1}^n \theta_i = 1$ satisfies Eq. (9) has strictly positive
  probability, and exhibits a concrete positive realization.
- **Deterministic sample-moment and probabilistic Gamma repairs**:
  - `Papers.arxiv_2507_20515.theorem2_deterministic_sample_moment` (with non-diagonal `2 × 2`
    witness `Papers.arxiv_2507_20515.sampleMoment_nonvacuous`) formalizes Eqs. (10)–(21)
    under explicit empirical sample-mean and sample-variance conditions on each slice.
  - `Papers.arxiv_2507_20515.theorem2_gamma_expectation_eq`,
    `Papers.arxiv_2507_20515.theorem2_gamma_variance_le`,
    `Papers.arxiv_2507_20515.theorem2_gamma_l1_error_le`,
    `Papers.arxiv_2507_20515.theorem2_gamma_chebyshev`,
    `Papers.arxiv_2507_20515.gammaMeasure_convex_chebyshev`, and
    `Papers.arxiv_2507_20515.expected_sum_sq_dev_le` establish exact expectation preservation,
    $L^2$ variance control, an $L^1$ bound $\mathbb{E}[|\sum_i \theta_i \Lambda_i - \sigma^2|] \le
    \sqrt{2}\,\sigma^2/\sqrt{s-1}$, a Chebyshev tail bound $\mathbb{P}(|\sum_i \theta_i \Lambda_i -
    \sigma^2| \ge \sqrt{2r}\,\sigma^2/\sqrt{s-1}) \le 1/r$, and the expectation-level form of
    Eq. (13).
- **Omitted dependent**: Unconditional Eq. (22) (`20250728-T-Product.tex:323-328`) — the
  unconditional existence of $\theta_0 \in [-\sqrt{2r}\,\sigma^2/\sqrt{s-1},
  \sqrt{2r}\,\sigma^2/\sqrt{s-1}]$ realizing $\sigma^2 = \theta_0 + \sum_{i=1}^n \theta_i \lambda_i$
  directly from literal Theorem 2 — is omitted as strictly dependent on the refuted claim; the
  conditional algebraic and Chebyshev high-probability counterparts are proved in
  `Papers.arxiv_2507_20515.theta0_offset_of_abs_sub_le` and
  `Papers.arxiv_2507_20515.theta0_offset_on_chebyshev_event`.

### 2. Assumption 1 (Eq. (3), `20250728-T-Product.tex:126-130`)

- **Note**: Assumption 1 describes $(s - 1)/(2\sigma^2)$ as a *scale* parameter
  while specifying expectation $\sigma^2$ and variance $2\sigma^4/(s - 1)$, and applies the
  univariate Gamma law notationally to the covariance matrix $\Sigma_y$.
- **Resolution & counterexample**: Using `(s - 1)/(2\sigma^2)` as the **rate** parameter (shape
  `(s - 1)/2`, scale `2\sigma^2/(s - 1)`), `Papers.arxiv_2507_20515.assumption1GammaMeasure_mean`
  and `Papers.arxiv_2507_20515.assumption1GammaMeasure_variance` verify expectation $\sigma^2$
  and variance $2\sigma^4/(s - 1)$. Conversely,
  `Papers.arxiv_2507_20515.assumption1_scale_vs_rate_counterexample` proves at $s = 5, \sigma = 1$
  that treating $(s - 1)/(2\sigma^2)$ literally as the scale parameter fails both moments.

### 3. Minimum Eigenvalue Shift (Eq. (4), `20250728-T-Product.tex:132-135`)

- **Note**: Eq. (4) writes $\lambda_{\min}(\Sigma_y) = \lambda_{\min}(\Sigma_x) + \sigma^2$,
  which holds for the population covariance $\Sigma_x + \sigma^2 I$ of signal-independent isotropic
  noise, not identically for arbitrary finite-sample empirical matrices $\Sigma_{x+e}$.
- **Resolution & counterexample**: `Papers.arxiv_2507_20515.eigenvaluesInc_zero_add_smul_one`
  proves the exact shift for $\Sigma_x + \sigma^2 I$, while
  `Papers.arxiv_2507_20515.sampleCov_add_minEigenvalue_counterexample` constructs explicit $1 \times 2$
  samples $x, e$ with empirical noise variance $\sigma^2 = 1$ for which
  $\lambda_{\min}(\Sigma_{x+e}) = 0 \neq 1 + 1 = \lambda_{\min}(\Sigma_x) + \sigma^2$.

### 4. Minor Notation Discrepancies in Sections 3–4

- **Eq. (8) (`20250728-T-Product.tex:181`)**: writes $u$ instead of the slice-wise mean
  $u^j$ defined on line 179; `Papers.arxiv_2507_20515.sliceCovTensor` centers each slice `𝒜 j`
  by its slice-wise mean `fun k ↦ TauCeti.finiteMean ℝ (𝒜 j k)`.
- **Eqs. (23)–(26) (`20250728-T-Product.tex:333-348`)**: write the regression
  target as $\sigma^{(i)}$ whereas Eq. (22) and Algorithm 1 line 10 output variance
  $\hat{\sigma}^2$, and line 345 omits absolute values in the stopping check
  $\alpha\,\partial J/\partial \theta_j \le \varepsilon$. `Papers.arxiv_2507_20515.noiseLoss`
  accepts arbitrary real target vectors `y : Fin M → ℝ`, and `Papers.arxiv_2507_20515.gdStopCond`
  enforces `|α * noiseLossGrad X y θ j| ≤ ε`.
- **Algorithm 1 (`20250728-T-Product.tex:358, 364`)**: lines 1 and 7 write `M₁ × M₂ × 3` patches
  whereas lines 179 and 350 specify square `M₁ × M₁ × 3` windows (`extractPatchTensor`).
- **Eqs. (27)–(28) (`20250728-T-Product.tex:454, 458`)**: write summation upper
  limit $n$ alongside normalization factor $1/N$; `NumericalAnalysis.rootMeanSquareError` and
  `ProbabilityTheory.sampleMAE` (specialized via
  `Papers.arxiv_2507_20515.errorMetrics_fin_char`) sum over all $N$ samples (`Fin N`).

## Source & Attribution

- **Title**: *An Image Noise Level Estimation Based on Tensor T-Product*
- **Author(s)**: Hanxin Liu, Yisheng Song
- **Copyright**: Copyright © 2025 Hanxin Liu, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20515 (`arXiv:2507.20515v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

- **`Papers/arxiv_2507_20515.lean`**: Umbrella re-exporting all modules in `namespace Papers.arxiv_2507_20515`.
- **`Papers/arxiv_2507_20515/TProductTensor.lean`** (Sections 2.1, 2.2, 3.1):
  - Sample covariance `patchSampleCov` (centered via `TauCeti.finiteMean ℝ` and identified with
    `Matrix.sampleCovariance` and `TauCeti.sampleSecondMoment`), positive semidefiniteness
    `patchSampleCov_posSemidef`, population isotropic eigenvalue shift
    `eigenvaluesInc_zero_add_smul_one`, finite-sample counterexample
    `sampleCov_add_minEigenvalue_counterexample`, and weak-texture gamma-quantile threshold
    `IsWeakTextureThreshold` (with `existsUnique_isWeakTextureThreshold` and
    `isWeakTextureThreshold_nonvacuous`).
  - Circulant matrices via `Matrix.circulant` (`circulant_four_eq`) and third-order T-product
    identities via `Matrix.tUnfold`, `Matrix.tFold`, `Matrix.tCirc`, and `Matrix.tMul`
    (`tFold_tUnfold_eq`, `tMul_eq_fold_circ_unfold`, `tCirc_three_eq`).
  - Sliding-window color-image patch tensor `extractPatchTensor`, slice covariance tensor
    `sliceCovTensor`, shift identity `shiftIdentity2`, block-row shift identity
    `shiftedCovUnfold_block_eq` ($B = \mathrm{unfold}(\mathcal{B} * \mathcal{I}_2) =
    [\Sigma_{\mathcal{A}^3}; \Sigma_{\mathcal{A}^1}; \Sigma_{\mathcal{A}^2}]$), block-diagonal
    Hermiticity/PSD/charpoly/spectrum decomposition `bdiagCov` (`bdiagCov_posSemidef_iff`,
    `bdiagCov_charpoly`, `bdiagCov_eigenvalues_multiset`, `bdiagCov_eigenvalues_range`), and
    concrete `4 × 4 × 3` witness `colorImagePatch_nonvacuous`.
- **`Papers/arxiv_2507_20515/SpectralBounds.lean`** (Assumption 1, Theorem 2, Eqs. (10)–(22)):
  - Gamma Assumption 1 measure `assumption1GammaMeasure` with exact mean $\sigma^2$, variance
    $2\sigma^4/(s-1)$, scale-vs-rate counterexample `assumption1_scale_vs_rate_counterexample`, and
    joint non-vacuity `gammaAssumption1Model_nonvacuous`.
  - Disproof `theorem2_literal_disproof` of literal deterministic Theorem 2.
  - Exact Cauchy–Schwarz sample-moment theorem `theorem2_deterministic_sample_moment` (using
    `TauCeti.finiteMean ℝ`) and non-diagonal `2 × 2` witness `sampleMoment_nonvacuous`.
  - Probabilistic Gamma $L^1$, $L^2$, Chebyshev, and Eq. (22) offset theorems.
- **`Papers/arxiv_2507_20515/LearningAlgorithm.lean`** (Section 3.2, Algorithm 1, Section 4.1):
  - Linear regression loss `noiseLoss`, convexity `convexOn_noiseLoss`, exact coordinatewise
    derivative `hasDerivAt_noiseLoss_coord` / `deriv_noiseLoss_coord`, stopping rule `gdStopCond`
    (`gdStopCond_iff_step_dist`, `gdStopCond_zero_iff_fixedPoint`,
    `noiseLoss_gdStep_lt_of_not_gdStopCond`, `exists_gdStopCond_gdTrain`), quadratic Taylor identity
    `noiseLoss_taylor_eq`, gradient-descent decrease lemma `noiseLoss_gdStep_le`, and monotone
    loss decay `gdTrain_loss_antitone`.
  - End-to-end Algorithm 1 estimator `algo1EstimateVariance` (with ascending nonnegative
    eigenvalue extraction `extractSmallestEigenvalues`) and nontrivial positive-step `4 × 4 × 3`
    witness `algo1_concrete_witness`.
  - Accuracy metrics via `NumericalAnalysis.rootMeanSquareError`, `ProbabilityTheory.sampleRMSE`,
    `ProbabilityTheory.sampleMAE`, and `Statistics.sampleMAEOn` (`rootMeanSquareError_eq_sampleRMSE`,
    `sampleMAE_le_rootMeanSquareError`, `errorMetrics_fin_char`, `errorMetrics_concrete_witness`).
- **Experimental sections (`20250728-T-Product.tex:462-785`)**: Sections 4.2–4.4 (BSD500 parameter
  tuning, TID2008 MATLAB benchmark tables, and box/line plots in Figs. 1–4) and Section 5
  (conclusions) contain empirical evaluations and prose summaries with no additional mathematical
  definitions or theorems.
- **`## Formalization Notes`**: Detailed notes on Theorem 2, Assumption 1, Eq. (4),
  and minor notation discrepancies.
