# Theoretical Analysis of Multi-Coding with Arbitrary Correlations Among the Codes (`arXiv:2503.07765v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Note: Checked against `arXiv:2503.07765v3` (`non_ortho.tex`).

1. **Missing $\frac{1}{2!}$ factor in the reduced second-order Taylor approximation (Section VI, equation (82), `eqn:TS2`)**:
   - **Location**: `non_ortho.tex`, Section VI (`sec:discussion`), lines 675–677 (`eqn:TS2`), immediately following equations (78)–(81).
   - **Note**: Equation (78) (`eqn:TS1`) writes the second-order Taylor expansion of $P_{\mathrm{ub}}(\boldsymbol{\kappa})$ at $\boldsymbol{\kappa} = \mathbf{0}$ as
     $$P_{\mathrm{ub}}(\boldsymbol{\kappa}) = P_{\mathrm{ub}}(\mathbf{0}) + \boldsymbol{\kappa}^{\mathsf{T}} \left(\nabla_{\boldsymbol{\kappa}} P_{\mathrm{ub}}\right) + \frac{1}{2!} \boldsymbol{\kappa}^{\mathsf{T}} \left(\nabla_{\boldsymbol{\kappa}}^2 P_{\mathrm{ub}}\right) \boldsymbol{\kappa} + \cdots.$$
     Substituting $\left.\nabla_{\boldsymbol{\kappa}} P_{\mathrm{ub}}(\boldsymbol{\kappa})\right|_{\boldsymbol{\kappa}=\mathbf{0}} = \mathbf{0}$ (eq. 79) and $\left.\nabla_{\boldsymbol{\kappa}}^2 P_{\mathrm{ub}}(\boldsymbol{\kappa})\right|_{\boldsymbol{\kappa}=\mathbf{0}} = \alpha \mathbf{I}$ (eqs. 80–81) gives the second-order Taylor approximation
     $$P_{\mathrm{ub}}(\boldsymbol{\kappa}) \approx P_{\mathrm{ub}}(\mathbf{0}) + \frac{1}{2} \alpha \boldsymbol{\kappa}^{\mathsf{T}} \boldsymbol{\kappa},$$
     whereas equation (82) (`eqn:TS2`) omits the $\frac{1}{2!}$ factor and writes $P_{\mathrm{ub}}(\boldsymbol{\kappa}) = P_{\rm ub}(\mathbf{0}) + \alpha \boldsymbol{\kappa}^{\mathsf{T}} \boldsymbol{\kappa}$.
   - **Witness & Formalization**: `Papers.arxiv_2503_07765.taylorCurvatureAlpha`, `Papers.arxiv_2503_07765.hasDerivAt_deriv_pairCorrTerm_zero`, and `Papers.arxiv_2503_07765.deriv_second_symmUnionBound_diag_zero` (`Papers/arxiv_2503_07765/Asymptotics.lean`) formalize the exact Hessian diagonal entry $\frac{\partial^2 P_{\mathrm{ub}}}{\partial \kappa_{a,b}^2}(\mathbf{0}) = \alpha$ (eqs. 80–81). In `Papers/arxiv_2503_07765/SanityChecks.lean`, `errata_eq82_taylorCurvatureAlpha_pos` and `errata_eq82_prefactor_counterexample` prove that $\alpha > 0$ for every $M \ge 1$ and $\gamma > 0$, so $\frac{1}{2}\alpha \kappa^2 \ne \alpha \kappa^2$ whenever $\kappa \ne 0$. Equation (86) (`eqn:TSratio`, formalized in `tendsto_alpha_div_symmUnionBound_zero`) concerns $\alpha / P_{\mathrm{ub}}(\mathbf{0})$ directly and is unaffected.

2. **Moderate-to-high SNR side condition for the Mills' ratio upper bound on $P_{\mathrm{ub}}(\mathbf{0})$ (Appendix A, equation (85), `eq:simp_ub`)**:
   - **Location**: `non_ortho.tex`, Appendix A (`app:ts_ratio`), equation (85) (`eq:simp_ub`).
   - **Note**: Substituting the Mills' ratio bound $Q(\sqrt{\gamma}) < \frac{1}{\sqrt{\gamma}}f(\sqrt{\gamma})$ (eq. 84) into $P_{\mathrm{ub}}(\mathbf{0}) = (M - 1) Q(\sqrt{\gamma}) [2 - Q(\sqrt{\gamma})]$ (eq. 83) requires the monotonicity of $t \mapsto t(2 - t)$ on $[0, 1]$ to conclude
     $$P_{\mathrm{ub}}(\mathbf{0}) < (M - 1)\left[\frac{2}{\sqrt{\gamma}}f(\sqrt{\gamma}) - \frac{1}{\gamma}f^2(\sqrt{\gamma})\right].$$
     At very low SNR $\gamma = \mathcal{E}/N_0 \to 0^+$, $u := \frac{1}{\sqrt{\gamma}}f(\sqrt{\gamma}) \to \infty$, so $u(2 - u)$ becomes negative and the inequality in equation (85) fails.
   - **Formalization**: `Papers.arxiv_2503_07765.symmUnionBound_zero_lt_mills` (`Papers/arxiv_2503_07765/Asymptotics.lean`) makes this regime explicit via the hypothesis `hu_le : (√snr)⁻¹ * stdNormalPDF (√snr) ≤ 1` (which holds, in particular, for all $\gamma \ge \frac{1}{2}$). Non-vacuity of this hypothesis is witnessed at $\gamma = 1$ by `symmUnionBound_mills_nonvacuous` in `Papers/arxiv_2503_07765/SanityChecks.lean`.

3. **Standardized sampling covariance in Monte Carlo integration (Section IV, following equation (45))**:
   - **Location**: `non_ortho.tex`, Section IV (`sec:mc_evaluation`), line 441, immediately following equation (45) (`eq:mc_estimator_i`).
   - **Note**: Equation (45) evaluates the standardized $M$-fold integrals of equations (16) and (42) via $P_{c|\mathbf{s}_i} = \int g_i(\mathbf{v}) f_{\mathbf{V}}(\mathbf{v})\,d\mathbf{v}$, where the domain $D_i$ is defined in the standardized coordinates $\mathbf{v}$ whose marginals are standard normal $f(v_k) = \frac{1}{\sqrt{2\pi}}e^{-v_k^2/2}$. The accompanying prose on line 441 writes $f_{\mathbf{V}}(\mathbf{v})$ as $\mathcal{N}(\mathbf{0}, \frac{N_0}{2}\mathbf{I})$ instead of the standardized normal law $\mathcal{N}(\mathbf{0}, \mathbf{I})$.
   - **Formalization**: `Papers.arxiv_2503_07765.mcSampleMeasure` (`Papers/arxiv_2503_07765/QuasiBiorthogonal.lean`) uses the standard multivariate normal distribution $\mathcal{N}(\mathbf{0}, \mathbf{I})$ appropriate for the standardized coordinates $\mathbf{v}$, under which `integral_mcIndicator`, `integral_mcSymbolEstimator`, and `integral_mcEstimator` establish unbiasedness of the Monte Carlo estimator.

## Source & Attribution

- **Title**: *Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes*
- **Author(s)**: Brian Nelson, Behrouz Farhang-Boroujeny
- **Copyright**: Copyright © 2025 Brian Nelson, Behrouz Farhang-Boroujeny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07765 (`arXiv:2503.07765v3`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all analytical results in `non_ortho.tex` (`arXiv:2503.07765v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, `TauCeti`, and `PaperLib` carriers:
- `EuclideanSpace ℝ (Fin L)` and `Matrix (Fin M) (Fin M) ℝ` for code alphabets, Gram–Schmidt QR factors, and correlation matrices.
- `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.gaussianPDFReal` for AWGN channel noise and projected Gaussian laws.
- `ProbabilityTheory.gaussianQ` and `ProbabilityTheory.millsRatio` (`PaperLib.Probability.GaussianTail.MillsRatio`) for Gaussian tail probabilities and Mills' ratio bounds.

Section VII (`sec:sims`) consists of numerical simulations and figures (`biortho_corr_cmpM16_1.pdf`, `non_ortho_bnd.pdf`, `ofmt1.pdf`) comparing Monte Carlo estimates with union bounds, and its empirical simulation runs are not re-executed numerically in Lean; its underlying correlation-matrix square-root construction and mathematical conclusions are covered in Sections II.C and VI.

## Section-to-Module Mapping

| Paper Section / Equations / Figures | Lean Module | Key Declarations |
|---|---|---|
| Sec. II.A–II.B (eqs. 1–18), Sec. III.B (eqs. 34, 40) | `Papers/arxiv_2503_07765/Basic.lean` | `IsUnitLinearIndepCode`, `awgnReceivedMeasure`, `quasiOrthoDecisionRegion`, `qrBasis`, `qrFactorR`, `orthoProjCLM_map_multivariateGaussian_eq_pi`, `upperBoundY`, `lowerBoundY`, `stdNormalUpperBound`, `stdNormalLowerBound` |
| Sec. II.B–II.C (eqs. 16–35) | `Papers/arxiv_2503_07765/QuasiOrthogonal.lean` | `iteratedIntegralUpper`, `quasiOrthoCorrectProb_eq_iteratedIntegral`, `quasiOrthoErrorProb_orth`, `equiCorrMatrix`, `equiCorrSqrtMatrix`, `equiCorrCorrectProb_eq`, `equiCorrErrorProb_eq` |
| Sec. III–IV (eqs. 33–56) | `Papers/arxiv_2503_07765/QuasiBiorthogonal.lean` | `quasiBiorthoDecisionRegionPlus`, `quasiBiorthoCorrectProb_antipodal_symm`, `iteratedIntegralBiortho`, `quasiBiorthoCorrectProb_eq_iteratedIntegral`, `quasiBiorthoErrorProb_orth`, `mcEstimator`, `variance_mcEstimator`, `mcEstimator_chebyshev`, `mcSampleCount_formula` |
| Sec. V (eqs. 57–72), Figs. 1–2 | `Papers/arxiv_2503_07765/UpperBounds.lean` | `biorthoBoundaryVec0`, `biorthoBoundaryVec1`, `biorthoTwoCorrectProb_eq_prod`, `biorthoTwoErrorProb_eq`, `biorthoConstellationAngle_eq`, `quasiBiorthoCondErrorProb_le`, `quasiBiorthoErrorProb_le`, `quasiOrthoTwoErrorProb_eq`, `quasiOrthoErrorProb_le` |
| Sec. VI (eqs. 73–82), Fig. 3, App. A (eqs. 83–86) | `Papers/arxiv_2503_07765/Asymptotics.lean` | `simplexCorr`, `equiCorrCorrectIntegral_strictAntiOn_eta`, `simplex3_minDist_eq_sqrt3`, `quasiBiorthoSimplex3_minDist_eq_one`, `symmUnionBound`, `taylorCurvatureAlpha`, `hasDerivAt_pairCorrTerm_zero`, `deriv_second_symmUnionBound_diag_zero`, `symmUnionBound_zero_lt_mills`, `tendsto_alpha_div_symmUnionBound_zero` |
| Concrete code & regime non-vacuity checks | `Papers/arxiv_2503_07765/SanityChecks.lean` | `corrQuarterCode`, `isUnitLinearIndepCode_corrQuarterCode`, `symmUnionBound_mills_nonvacuous` |
| Public barrel module | `Papers/arxiv_2503_07765.lean` | Re-exports all paper modules under `Papers.arxiv_2503_07765` |
