# Random Processes with Stationary Increments and Intrinsic Random Functions on the Real Line

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jongwook Kim, *Random Processes with Stationary Increments and Intrinsic
Random Functions on the Real Line* (`arXiv:2501.15680v2`, `arXiv:2501.15680`). All definitions,
intermediate lemmas, main theorems, spectral representations, applications, and counterexamples are
formalized inside `namespace Papers.arxiv_2501_15680` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture
hypotheses.

## Source & Attribution

- **Title**: *Random Processes with Stationary Increments and Intrinsic Random Functions on the Real Line*
- **Author(s)**: Jongwook Kim
- **Copyright**: Copyright © 2025 Jongwook Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15680 (`arXiv:2501.15680v2`, `arXiv:2501.15680`); DOI: https://doi.org/10.1002/sta4.70128; Stat 14, no. 4: e70128
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

Exported via `Papers/arxiv_2501_15680.lean`:

1. **`Papers/arxiv_2501_15680/AllowableMeasures.lean`** (Sections 2.1–2.2 & Lemma 1):
   - Backward finite-difference operator `backDiff d ι` on `ℝ → E`, linear and continuous-linear map
     commutation, step recurrence, and polynomial degree reduction (`reducedMonomialPoly`,
     `polyBackDiff`, `backDiff_poly_eq_zero_of_degree_lt`, `backDiff_pow_self`).
   - Compactly supported real signed measures (`HasCompactSupportSignedMeasure`), Banach-valued
     vector-measure integration (`signedIntegral`), allowable signed measures `Λ_d`
     (`IsAllowableMeasure`, `allowableMeasures`, `allowableSubmodule`), strict filtration
     `Λ_{d+1} ⊂ Λ_d` (`allowableMeasures_strictSubset_succ`), discrete Dirac combinations
     (`discreteSignedMeasure`), translation pushforwards (`shiftSignedMeasure`,
     `IsAllowableMeasure.shift`), and finite-difference allowable measures
     (`diffAllowableMeasure`, `isAllowableMeasure_diffAllowableMeasure`).
2. **`Papers/arxiv_2501_15680/IntrinsicRandomFunctions.lean`** (Sections 2–3):
   - Canonical `L²(P)` curve `processToL2`, quadratic-mean continuity (`ContinuousInQM`), `L²(P)`
     signed-measure pairing `processIntegral`, and expectation/inner-product/covariance Fubini
     interchange theorems (`integral_processIntegral`, `inner_processIntegral`,
     `covariance_processIntegral`).
   - Weak stationarity (`IsWeaklyStationary`), stationary-increment processes `I(d)` (`IsRPSI`),
     structure functions (`structureFnAt`, `structureFn`) and Gram positive semi-definiteness,
     intrinsic random functions `IRF(d)` (`IsIRF`), and intrinsic covariance functions
     (`IsIntrinsicCovarianceFn`).
   - Stationarity lifting on `Λ_d` (`IsWeaklyStationary.isIRF`, Lemma 2), `IRF(0)` characterization
     (`isIRF_zero_iff_isWeaklyStationary`), forward equivalence implication `IsIRF.isRPSI`
     (Theorem 1 `⇒`), and centered/uncentered ICF structure-function identities
     (`IsIntrinsicCovarianceFn.cov_backDiff_eq`, `IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff`,
     and Gaussian drift counterexample `exists_irf_one_icf_not_expect_backDiff_mul_eq`).
3. **`Papers/arxiv_2501_15680/Equivalence.lean`** (Section 3, Theorem 1):
   - Banach and Hilbert iterated Steklov regularization, proving `IsRPSI.isIRF` and the full
     equivalence `isIRF_iff_isRPSI` / `isIRF_iff_isRPSI_of_one_le` for all quadratic-mean continuous
     processes on a probability space under standard Lean axioms (without requiring spectral decay
     or zero-initial-value restrictions).
   - Cross-step structure-function shift invariance (`IsRPSI.structureFnAt_eq_structureFn`), joint
     positive semi-definiteness (`IsRPSI.posSemidef_structureFn`), unique polynomial mean of degree
     `≤ d` (`IsRPSI.existsUnique_polynomial_mean`), and a non-degenerate strict `d = 2` Gaussian
     witness (`exists_continuousInQM_isIRF_two_not_one`).
4. **`Papers/arxiv_2501_15680/SpectralMeasure.lean`** (Section 2.1, Remarks 1–2):
   - Angular-frequency Bochner spectral measure (`stationarySpectralMeasure`) and uncentered
     correlation measure (`stationaryCorrelationMeasure`), uniqueness
     (`eq_stationarySpectralMeasure`), existence of a nonnegative `L¹(ℝ) ∩ L²(ℝ)` spectral density
     and zero atom at `0` under `L²(ℝ)` autocovariance decay
     (`exists_spectralDensity_and_zero_atom_of_sq_integrable_cov`), the Yaglom truncated-exponential
     kernel (`yaglomKernel`), and admissible Yaglom spectral measures (`IsYaglomSpectralMeasure`,
     `isYaglomSpectralMeasure_withDensity_inv_pow`).
5. **`Papers/arxiv_2501_15680/SpectralRepresentation.lean`** (Section 2.1 Remark 1, Section 3
   Theorem 1 `⇐`, Section 4.2):
   - Orthogonal-increment Yaglom spectral representations (`HasYaglomSpectralRep`), spectral
     formulas for `Δ_ι^d X(t)` (`HasYaglomSpectralRep.processToL2_backDiff_eq`) and `D(h; ι₁, ι₂)`
     (`HasYaglomSpectralRep.structureFn_eq`), companion stationary process `Y*`
     (`companionStationaryProcess`, `HasYaglomSpectralRep.processIntegral_eq_companionStationaryProcess`),
     spectral `IsIRF` proofs (`HasYaglomSpectralRep.isIRF_of_companion`,
     `HasYaglomSpectralRep.isIRF_of_bandTruncation`), Universal Kriging spectral MSE reduction
     (`HasYaglomSpectralRep.mse_kriging_eq_companion`), principal-value band truncations `S_{ε, T}`
     (`spectralBand`, `bandCompanionProcess`), and a continuous-spectrum Gaussian witness at every
     order `d` (`exists_continuousSpectrum_hasYaglomSpectralRep`).
6. **`Papers/arxiv_2501_15680/BrownianMotion.lean`** (Section 4.1):
   - Scaled two-sided Brownian motion (`IsScaledTwoSidedBrownian`) on canonical
     `ProbabilityTheory.IsTwoSidedBrownian` with unconditional existence
     (`exists_isScaledTwoSidedBrownian`), piecewise covariance `brownianCov`, quadratic-mean
     continuity, strict `I(1)` / `IRF(1)` classification (`isRPSI_one`, `isIRF_one`,
     `not_isWeaklyStationary`, `not_isIRF_zero`), order-`1` ICF `-(C / 2) * |h|`, Bartlett tent
     structure function, and white-noise Fourier spectral representations via
     `Real.euclideanFejerKernel` and `Real.euclideanBartlettWeight`.
7. **`Papers/arxiv_2501_15680/UniversalKriging.lean`** (Section 4.2):
   - Universal kriging prediction error signed measure (`krigingMeasure`), `n × d` Vandermonde
     design matrix (`krigingDesignMatrix`), allowability equivalence
     (`isAllowableMeasure_krigingMeasure_iff`), noiseless and noisy stochastic MSE identities
     (`mse_krigingPredictor_noiseless`, `mse_krigingPredictor_companion_stationary`,
     `mse_krigingPredictor_noisy`), Schur complement positive definiteness
     (`posDef_krigingSchurMatrix`), closed-form BLUE weights (`krigingWeights`), unique global
     optimality (`krigingWeights_le_of_isAllowableMeasure`, `mse_noisy_krigingWeights_le`), and
     outer-product singularity counterexample (`det_paperOuterSchurMatrix_eq_zero`,
     `exists_irf_two_universalKriging_witness`).

## Formalization Notes

All statements below refer to the compiled LaTeX source
`Random_Processes_with_Stationary_Increments_and_Intrinsic_Random_Functions_in_a_Real_Line.tex` of
`arXiv:2501.15680v2` (`arXiv:2501.15680`, DOI `10.1002/sta4.70128`). Each source discrepancy is
paired with a compiling standard-Lean-axioms counterexample on genuine probability-space and
signed-measure carriers satisfying the paper's standing assumptions, together with the repaired
theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Centered vs. Uncentered Structure-Function Identity in Remark 6 (lines 463–472 of `arXiv:2501.15680v2`)**:
   - **Source statement**: Remark 6 writes the uncentered second-moment structure function of an
     $\mathrm{IRF}(d)$ process $X(\cdot)$ with intrinsic covariance function $K(\cdot)$ (Definition 2.4,
     lines 282–288) as
     $$E\bigl(\Delta_{\iota_1}^d X(t) \cdot \Delta_{\iota_2}^d X(s)\bigr) = \sum_{k_1=0}^d (-1)^{k_1} \binom{d}{k_1} \sum_{k_2=0}^d (-1)^{k_2} \binom{d}{k_2} K\bigl((t - k_1 \iota_1) - (s - k_2 \iota_2)\bigr),$$
     specializing at $d = \iota_1 = \iota_2 = 1$ (lines 469–472) to
     $E(\Delta^1 X(t) \cdot \Delta^1 X(s)) = 2 K(t - s) - K(t - s + 1) - K(t - s - 1)$.
   - **Mathematical analysis**: In Definition 2.4 (line 285), $K(\cdot)$ represents
     the **centered** covariance
     $\mathrm{Cov}(X(\lambda_1), X(\lambda_2)) = \iint K(x - y)\,\lambda_1(dx)\,\lambda_2(dy)$ for
     $\lambda_1, \lambda_2 \in \Lambda_d$. Because allowable measures of order $d$ annihilate
     polynomials of degree strictly less than $d$ whereas $\Delta_\iota^d (t \mapsto t^d) = d!\,\iota^d \ne 0$
     for $\iota \ne 0$, adding a deterministic degree-$d$ monomial trend $c t^d$ ($c \ne 0$) preserves
     $\mathrm{IRF}(d)$ and leaves all valid intrinsic covariance functions $K$ unchanged while
     shifting the increment expectation by $E[\Delta_\iota^d X(t)] = c\,d!\,\iota^d \ne 0$. Hence
     $$E[\Delta_{\iota_1}^d X(t)\,\Delta_{\iota_2}^d X(s)] = \mathrm{Cov}(\Delta_{\iota_1}^d X(t), \Delta_{\iota_2}^d X(s)) + E[\Delta_{\iota_1}^d X(t)]\,E[\Delta_{\iota_2}^d X(s)],$$
     so the alternating binomial sum of $K$ equals the centered increment covariance unconditionally
     and equals the uncentered expectation if and only if
     $E[\Delta_{\iota_1}^d X(t)] \cdot E[\Delta_{\iota_2}^d X(s)] = 0$.
   - **Formalization (`Papers/arxiv_2501_15680/IntrinsicRandomFunctions.lean`)**:
     - Counterexample: `Papers.arxiv_2501_15680.exists_irf_one_icf_not_expect_backDiff_mul_eq`
       constructs the quadratic-mean continuous Gaussian $\mathrm{IRF}(1)$ process
       $X(t) = Z_1 \cos t + Z_2 \sin t + t$ on $(\mathbb{R}^2, \mathcal{N}(0,1) \otimes \mathcal{N}(0,1))$
       with intrinsic covariance $K(h) = \cos h$ and positive increment variance
       $0 < \mathrm{Var}(\Delta_1^1 X(1))$, proving that for every valid order-$1$ intrinsic
       covariance function $K'$ of $X$ and all $t, s \in \mathbb{R}$,
       $E[\Delta_1^1 X(t)\,\Delta_1^1 X(s)] \ne \sum_{k_1, k_2 = 0}^1 (-1)^{k_1 + k_2} K'((t - k_1) - (s - k_2))$.
     - Repaired theorems: `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.cov_backDiff_eq`
       (unconditional centered covariance identity),
       `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_add_mean_mul`
       (exact decomposition),
       `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff`
       (necessary and sufficient zero-mean-product characterization), and
       `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_of_mean_zero`
       (zero-mean specialization).

2. **Universal Kriging Design Matrix $Q = q q^T$ in Section 4.2 (lines 576–581 of `arXiv:2501.15680v2`)**:
   - **Source statement**: In the Lagrangian objective
     $$M(\eta) = \sigma^2 \eta^T \eta + \eta^T \Psi \eta - 2 \eta^T \phi + \phi(0) + 2(\eta^T Q - q^T)\rho$$
     (line 576) and closed-form predictor weights
     $$\eta = (\Psi + \sigma^2 I)^{-1}\Bigl[\phi + Q\bigl\{Q^T(\Psi + \sigma^2 I)^{-1}Q\bigr\}^{-1}\bigl\{q - Q^T(\Psi + \sigma^2 I)^{-1}\phi\bigr\}\Bigr]$$
     (line 581), line 578 defines $q = \{1, t, t^2, \dots, t^{d-1}\}^T$ (at target location $t = t_0$)
     and $Q = q q^T$.
   - **Mathematical analysis**: Because $\eta$ has length $n$, $\Psi$ is $n \times n$, and $\rho$ has
     length $d$, the products $\eta^T Q - q^T$ and $Q^T(\Psi + \sigma^2 I)^{-1}Q$ require $Q$ to
     be an $n \times d$ matrix rather than the $d \times d$ outer product $q q^T$; moreover, the
     allowability condition $\lambda_{t_0} = \sum_{i=1}^n \eta_i \delta_{t_i} - \delta_{t_0} \in \Lambda_d$
     (line 563) enforces the $d$ moment constraints $\sum_{i=1}^n \eta_i t_i^k = t_0^k$ ($0 \le k < d$)
     determined by the observation sites $t_1, \dots, t_n$. Even when $n = d \ge 2$,
     $\mathrm{rank}(q q^T) \le 1$, so $(q q^T)^T M (q q^T)$ has determinant $0$ for every $d \times d$
     matrix $M$ and is singular in line 581, while $(q q^T)^T \eta = q$ enforces only one scalar
     projection rather than $\lambda_{t_0} \in \Lambda_d$.
   - **Formalization (`Papers/arxiv_2501_15680/UniversalKriging.lean`)**:
     - Counterexamples: `Papers.arxiv_2501_15680.det_paperOuterDesignMatrix_eq_zero`,
       `Papers.arxiv_2501_15680.det_paperOuterSchurMatrix_eq_zero`, and
       `Papers.arxiv_2501_15680.not_isUnit_paperOuterSchurMatrix` prove singularity for all $d \ge 2$,
       $t_0 \in \mathbb{R}$, and $M$;
       `Papers.arxiv_2501_15680.exists_irf_two_universalKriging_witness` exhibits a quadratic-mean
       continuous non-stationary $\mathrm{IRF}(2)$ Gaussian process with independent Gaussian noise
       ($\sigma = 1$), observation sites $(t_1, t_2) = (0, 1)$, and target $t_0 = 2$ where $Q_{\mathrm{bad}} = q q^T$
       yields a singular Schur matrix and an unallowable biased weight vector $\eta_{\mathrm{bad}} = (1, 0)^T$.
     - Repaired definitions & theorems: `Papers.arxiv_2501_15680.krigingDesignMatrix`
       ($n \times d$ Vandermonde design matrix `Matrix.rectVandermonde obs 1 d`),
       `Papers.arxiv_2501_15680.isAllowableMeasure_krigingMeasure_iff`,
       `Papers.arxiv_2501_15680.posDef_krigingSchurMatrix`,
       `Papers.arxiv_2501_15680.krigingWeights`,
       `Papers.arxiv_2501_15680.krigingWeights_le_of_isAllowableMeasure`, and
       `Papers.arxiv_2501_15680.mse_noisy_krigingWeights_le`.

3. **Unconditional Equivalence Proof for Theorem 1 (lines 407–455 of `arXiv:2501.15680v2`)**:
   - In Section 3, Theorem 1 proves $\mathrm{IRF}(d) \iff \mathrm{I}(d)$ for
     $d \ge 1$ under the $L^2(\mathbb{R})$ correlation-decay and zero-initial-variable assumptions of
     Remark 2 (lines 159–165). In
     `Papers/arxiv_2501_15680/Equivalence.lean`, `Papers.arxiv_2501_15680.isIRF_iff_isRPSI` and
     `Papers.arxiv_2501_15680.isIRF_iff_isRPSI_of_one_le` prove the full equivalence for all
     quadratic-mean continuous processes on a probability space (at all $d \ge 0$ as well as $d \ge 1$)
     without requiring spectral-decay or zero-initial-value restrictions, while
     `Papers/arxiv_2501_15680/SpectralMeasure.lean` and
     `Papers/arxiv_2501_15680/SpectralRepresentation.lean` additionally formalize the spectral-density
     and companion-process proof of Remarks 1–2 (`Papers.arxiv_2501_15680.exists_spectralDensity_and_zero_atom_of_sq_integrable_cov`,
     `Papers.arxiv_2501_15680.HasYaglomSpectralRep.isIRF_of_companion`,
     `Papers.arxiv_2501_15680.HasYaglomSpectralRep.isIRF_of_bandTruncation`).
