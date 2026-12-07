# Power-Divergence Copulas (`arXiv:2510.06177v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Alan R. Pearse and Howard Bondell, *"Power-divergence copulas: A new class of Archimedean copulas, with an insurance application"*, `arXiv:2510.06177v1` (`PearseBondell_ArchCopula_Arxiv.tex`).

### 1. Missing Cube Exponent in the $\lambda = -1$ Copula Density Formula (Section 3.4, Equation `(12)`)

- **Location**: Section 3.4, Equation `(12)` (line 309 of `PearseBondell_ArchCopula_Arxiv.tex`).
- **Printed statement**: On the interior active domain, the $\lambda = -1$ branch of the bivariate power-divergence copula density is printed as
  $$c_{-1}(u_1, u_2) = -\frac{(1 - u_1^{-1})(1 - u_2^{-1})}{C_{-1}(u_1, u_2)^2\bigl(1 - C_{-1}(u_1, u_2)^{-1}\bigr)}.$$
- **Note**: For $\phi_{-1}(x) = x - 1 - \ln x$, we have $\phi_{-1}'(x) = 1 - x^{-1}$ and $\phi_{-1}''(x) = x^{-2}$. Substituting $c = C_{-1}(u_1, u_2) = \phi_{-1}^{-1}(\phi_{-1}(u_1) + \phi_{-1}(u_2))$ into the Archimedean density identity $c_\lambda(u_1, u_2) = -(\phi_\lambda''(c)\phi_\lambda'(u_1)\phi_\lambda'(u_2)) / \phi_\lambda'(c)^3$ gives
  $$c_{-1}(u_1, u_2) = -\frac{(1 - u_1^{-1})(1 - u_2^{-1})}{c^2 (1 - c^{-1})^3},$$
  so the factor $(1 - c^{-1})$ in the denominator carries exponent $3$ rather than $1$.
- **Formalized repair and counterexample**:
  - Amended definition: `Papers.arxiv_2510_06177.pdCopulaDensity` in [`CopulaDensity.lean`](Papers/arxiv_2510_06177/CopulaDensity.lean), verified to equal the mixed second partial derivative $\partial_1\partial_2 C_{-1}(u_1, u_2)$ in `deriv_deriv_pdCopula_cdf`.
  - Compiling counterexample: `Papers.arxiv_2510_06177.erratum_pdCopulaDensity_neg_one` in [`CopulaDensity.lean`](Papers/arxiv_2510_06177/CopulaDensity.lean) proves that at $(u_1, u_2) = (1/2, 1/2) \in (0, 1)^2$ (where $c = C_{-1}(1/2, 1/2) \in (0, 1/2)$ satisfies $(1 - c^{-1})^2 \neq 1$), the printed expression `pdCopulaDensityPaper (-1) (1/2) (1/2)` is unequal to the mixed second partial derivative `deriv (fun u ↦ deriv (fun v ↦ (pdCopula (-1)).cdf u v) (1/2)) (1/2)`.

### 2. Missing Denominator Factor $2$ in the $\lambda = -1/2$ Copula Density Formula (Supplement S3, Equation `(S3)`)

- **Location**: Supplement S3, Equation `(S3)` (line 650 of `PearseBondell_ArchCopula_Arxiv.tex`).
- **Printed statement**: On the interior active domain $2 - 2(u_1^{1/2} + u_2^{1/2}) + u_1 + u_2 < 1$, the $\lambda = -0.5$ copula density is printed as
  $$c_{-0.5}(u_1, u_2) = \frac{(1 - u_1^{-1/2})(1 - u_2^{-1/2})}{\bigl(2 - 2(u_1^{1/2} + u_2^{1/2}) + u_1 + u_2\bigr)^{3/2}}.$$
- **Note**: Evaluating the general density formula
  $$c_\lambda(u_1, u_2) = -\frac{\lambda c^{\lambda - 1}(u_1^\lambda - 1)(u_2^\lambda - 1)}{(c^\lambda - 1)^3}$$
  at $\lambda = -1/2$ with $c = \bigl(1 - \sqrt{2 - 2(u_1^{1/2} + u_2^{1/2}) + u_1 + u_2}\bigr)^2$ introduces a denominator factor of $2$:
  $$c_{-1/2}(u_1, u_2) = \frac{(1 - u_1^{-1/2})(1 - u_2^{-1/2})}{2\bigl(2 - 2(u_1^{1/2} + u_2^{1/2}) + u_1 + u_2\bigr)^{3/2}}.$$
  (Because $\lambda = -1/2 \le 0$, $C_{-1/2}$ is absolutely continuous by Theorem 3.2 / `integral_pdCopulaDensity_of_le`, so the true density integrates to $1$ over the active region whereas the printed expression integrates to $2$.)
- **Formalized repair and counterexample**:
  - Amended identities: `Papers.arxiv_2510_06177.pdCopulaDensity_neg_half` and `Papers.arxiv_2510_06177.deriv_deriv_pdCopula_cdf_neg_half` in [`ExactCases.lean`](Papers/arxiv_2510_06177/ExactCases.lean).
  - Compiling counterexample: `Papers.arxiv_2510_06177.erratum_pdCopulaDensity_neg_half` in [`ExactCases.lean`](Papers/arxiv_2510_06177/ExactCases.lean) proves that at $(u_1, u_2) = (1/4, 1/4)$ (where $2 - 2(u_1^{1/2} + u_2^{1/2}) + u_1 + u_2 = 1/2 < 1$), the printed formula `pdCopulaDensityPaperNegHalf (1/4) (1/4)` evaluates to $2\sqrt{2}$ whereas the true mixed second partial derivative evaluates to $\sqrt{2}$.

### 3. Open-Domain Adjustment in Lemma 3.3 (Section 3.8, `lem_fails_to_be_convex`)

- **Location**: Section 3.8, Lemma 3.3 (`PearseBondell_ArchCopula_Arxiv.tex`).
- **Note**: The printed statement writes $t \in [0, \infty)$ for the domain of $-(\phi_\lambda^{[-1]})'(t)$, whereas $\phi_\lambda'(1) = 0$ forces $-(\phi_\lambda^{[-1]})'(t) \to +\infty$ as $t \to 0^+$, so the derivative does not exist finitely at $t = 0$. In [`ThreeMonotone.lean`](Papers/arxiv_2510_06177/ThreeMonotone.lean), `Papers.arxiv_2510_06177.lem_fails_to_be_convex` formulates the monotonicity and convexity claims on `Set.Ioi 0` ($(0, \infty)$), matching McNeil–Nešlehová 3-monotonicity and the paper's Supplement S7 proof without weakening Theorem 3.6 (`Papers.arxiv_2510_06177.thm_three_monotone`).

### 4. Open-Interval Range of Kendall's Tau Inversion (Section 3.7, `existsUnique_pdKendallsTau_eq`)

- **Location**: Section 3.7, line 351 of `PearseBondell_ArchCopula_Arxiv.tex`.
- **Note**: The exposition states that there is a unique $\hat{\lambda}$ for every $\bar{\tau}_n \in [-1, 1]$. For finite $\lambda \in \mathbb{R}$, $\tau(\lambda)$ takes values strictly inside the open interval $(-1, 1)$ (`Papers.arxiv_2510_06177.pdKendallsTau_mem_Ioo`), approaching $-1$ and $1$ only in the limits $\lambda \to \infty$ and $\lambda \to -\infty$; hence unique inversion in $\mathbb{R}$ holds on $(-1, 1)$ (`Papers.arxiv_2510_06177.existsUnique_pdKendallsTau_eq` in [`DependenceMeasures.lean`](Papers/arxiv_2510_06177/DependenceMeasures.lean)).

### 5. Inequality Direction Typo in Supplement S7 Proof of Theorem 3.4

- **Location**: Supplement S7, lines 911 and 929 of `PearseBondell_ArchCopula_Arxiv.tex`.
- **Note**: In the Supplement S7 proof of Theorem 3.4, line 911 parenthetically writes $\lambda > -1$ in place of $\lambda < -1$ for the $\gamma > 1$ ($\lambda = -\gamma$) branch, and line 929 writes $\lambda \neq -1$ in place of $\lambda < -1$ in the intermediate display for $T_L(\lambda)$; the statement of Theorem 3.4 itself (lines 360–363) has the exact threshold $\lambda < -1$ versus $\lambda \ge -1$, matching `Papers.arxiv_2510_06177.thm_tail_dependence` in [`TailDependence.lean`](Papers/arxiv_2510_06177/TailDependence.lean).

## Source & Attribution

- **Title**: *Power-divergence copulas: A new class of Archimedean copulas, with an insurance application*
- **Author(s)**: Alan R. Pearse, Howard Bondell
- **Copyright**: Copyright © 2025 Alan R. Pearse, Howard Bondell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06177 (`arXiv:2510.06177v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, propositions, lemmas, theorems, corollaries, algorithms, and counterexamples in Sections 2–4 and Supplements S1–S7 of `arXiv:2510.06177v1` (`PearseBondell_ArchCopula_Arxiv.tex`) are formalized in Lean 4 inside `namespace Papers.arxiv_2510_06177` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Section 5 (*Analysis of Danish fire insurance data*, lines 480–530 of `PearseBondell_ArchCopula_Arxiv.tex`, together with Supplement S5, lines 685–694) consists solely of empirical data fitting, numerical maximum-likelihood and Kendall's-tau parameter estimates, goodness-of-fit test tables, and risk-measure plots on the Copenhagen Reinsurance Danish fire loss dataset, containing no mathematical definitions, theorems, or proofs.

## Module Structure

All declarations live in `namespace Papers.arxiv_2510_06177` and are re-exported by [`Papers/arxiv_2510_06177.lean`](Papers/arxiv_2510_06177/):

1. [`PhiDivergence.lean`](Papers/arxiv_2510_06177/PhiDivergence.lean) — **Sections 2.4–2.5 & Supplement S1**: Definition 2.4 $\phi$-divergence generators and recession limits (`IsPhiDivGenerator`, `phiDivRecession`, `IsPhiDivGenerator.tendsto_div_atTop`, `phiDiv`, `phiDiv_eq_fDiv`), Proposition 2.1 (`isFiniteArchimedeanGenerator_phiReg`, `isStrictLaplaceGenerator_extendedPhiDivInv`), Definition 2.5 (`phiDivCopula`, `extendedPhiDivCopula`), and Supplement S1 affine-shift invariance (`IsAltVarphiGenerator`, `phiShiftOfAlt`, `negLog_isExtendedAltVarphiGenerator`, `cressieReadVarphiOne`, `not_isCopula_archimedeanOp_cressieReadVarphiOne`).
2. [`Generator.lean`](Papers/arxiv_2510_06177/Generator.lean) — **Sections 3.1–3.2, 4.2 & Supplement S1.3**: Cressie–Read power-divergence generators $\phi_\lambda$ (`pdGen`, `pdGenDeriv`, `pdGenSecondDeriv`, `pdGenZero`), instantiation of $\phi$-divergence copulas (`isPhiDivGenerator_pdGen`, `isExtendedPhiDivGenerator_pdGen`, `pdCopula_eq_phiDivCopula`, `pdCopula_eq_extendedPhiDivCopula`), Supplement S1.3 general affine-shift bridge (`cressieReadVarphi`, `phiShiftOfAlt_cressieReadVarphi`), pseudoinverses and Lambert $W$ closed forms (`pdPseudoInv`, `pdPseudoInv_neg_one`, `pdPseudoInv_zero`, `pdCopula`, `pdCopula_neg_one`, `pdCopula_zero`), Proposition 3.1 root characterization (`pdPseudoPoly`, `existsUnique_pdPseudoPoly_eq_zero`), and Algorithm 1 (`computePDCopula`, `computePDCopula_eq_pdCopula`).
3. [`OrderLimits.lean`](Papers/arxiv_2510_06177/OrderLimits.lean) — **Sections 3.3, 3.5 & 3.6**: Theorem 3.1 zero-set characterization (`copulaZeroSet`, `pdZeroCurve`, `fhlbTriangle`, `thm_zero_set`), Theorem 3.3 concordant ordering in $\lambda$ (`monotoneOn_pdGenDeriv_div`, `thm_ordering`, `pdCopula_antitone`), and Proposition 3.2 Fréchet–Hoeffding boundary limits (`tendsto_pdCopula_atTop`, `tendsto_pdCopula_atBot`, `prop_FHLB_and_FHUB`).
4. [`BellPiecewise.lean`](Papers/arxiv_2510_06177/BellPiecewise.lean) — **Section 2.3 & Supplements S2, S6**: Kimberling's complete-monotonicity criterion (`strictArchimedeanMultiOp`, `isMultivariateCopula_strictArchimedeanMultiOp`), Supplement S2 piecewise generator counterexample and extended $\phi$-divergence instantiation (`phiPw`, `phiPwInv`, `isExtendedPhiDivGenerator_phiPw`, `extendedPhiDivCopula_phiPw_apply`, `isCopula_phiPwOp_two`, `not_isMultivariateCopula_phiPwOp`), and Supplement S6 alternating Bell polynomial sign lemmas (`bellPoly_altSign_nonneg`, `bellPoly_nonneg_of_even`, `bellPoly_nonpos_of_odd`).
5. [`CopulaDensity.lean`](Papers/arxiv_2510_06177/CopulaDensity.lean) — **Section 3.4 (Equation (12) Density & Zero-Curve Non-Differentiability)**: Copula density `pdCopulaDensity` (`pdCopulaDensity_eq_neg_div`, `pdCopulaDensity_nonneg`), mixed second partial derivative (`hasDerivAt_deriv_pdCopula_cdf`, `deriv_deriv_pdCopula_cdf`), non-differentiability along the zero curve for $\lambda > 0$ (`not_differentiableAt_pdCopula_cdf_on_zeroCurve`), and the Note 1 counterexample (`erratum_pdCopulaDensity_neg_one`).
6. [`ConditionalKernel.lean`](Papers/arxiv_2510_06177/ConditionalKernel.lean) — **Section 4.3 & Supplement S4**: Conditional distribution function and Markov kernel (`pdCondCdf`, `isUnitCdf_pdCondCdf`, `isCopulaKernel_pdCondCdf`) and Algorithm S1 conditional-quantile simulation (`simBivariatePD`, `simBivariatePD_eq_unitQuantile`, `jointCdf_map_simBivariatePD`, `map_simBivariatePD_eq_pdCopula_measure`).
7. [`Multivariate.lean`](Papers/arxiv_2510_06177/Multivariate.lean) — **Section 3.8 (Multivariate Extension for $d \ge 3$)**: $d$-dimensional Archimedean operator (`pdMultiOp`), Lemma 3.1 (`lem_no_derivative_at_phi0`), Theorem 3.5 (`thm_no_pd_copulas_d_geq_3_lambda_above_0`), Lemma 3.2 (`lem_derivative_exists`), Lemma 3.4 (`lem_pd_copulas_completely_monotone`), Theorem 3.7 (`thm_completely_monotone_cases`), and explicit $d$-copula constructions `pdNegOneMultiCopula`, `pdNegTwoMultiCopula`.
8. [`ThreeMonotone.lean`](Papers/arxiv_2510_06177/ThreeMonotone.lean) — **Section 3.8 (Three-Monotonicity & Sharp $d \ge 3$ Threshold)**: Lemma 3.3 convexity phase transition of $-(\phi_\lambda^{[-1]})'$ on $\lambda \in (-1, 0]$ (`lem_fails_to_be_convex`), Theorem 3.6 trivariate validity for $\lambda \in (-1, -1/2]$ (`thm_three_monotone`, `pdThreeCopula`), extension of $3$-monotonicity and trivariate validity to $\lambda < -1$ and all $\lambda \le -1/2$ (`convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one`, `isMultivariateCopula_pdMultiOp_three_of_le`), non-existence in $d \ge 3$ for all $\lambda > -1/2$ (`not_isMultivariateCopula_pdMultiOp_of_gt_neg_half`), and the sharp trivariate characterization `isMultivariateCopula_pdMultiOp_three_iff`.
9. [`TailDependence.lean`](Papers/arxiv_2510_06177/TailDependence.lean) — **Sections 3.6 & 3.7 (Tail Dependence & Non-Independence)**: Theorem 3.4 lower and upper tail dependence (`pdLowerTailDep`, `pdUpperTailDep`, `hasLowerTailDep_pdCopula`, `hasUpperTailDep_pdCopula`, `thm_tail_dependence`), Charpentier–Segers tail-order exponents (`pdNuZero`, `pdNuOne`, `tendsto_pdNuZero_quotient`, `tendsto_pdNuOne_quotient`), and strict distinctness from the independence copula (`pdCopula_ne_indep`).
10. [`ExactCases.lean`](Papers/arxiv_2510_06177/ExactCases.lean) — **Sections 2.2, 3.2, 4.1 & Supplement S3**: Definition 2.3 parametric Archimedean family predicate (`IsParametricArchimedeanFamily`, `parametricArchimedeanCopula`), Section 3.2 polynomial root reductions (`pdPosIntPoly`, `pdFracPoly`, `pdNegSuccPoly`), Supplement S3 Equations `(S1)`–`(S5)` closed-form copulas and densities for $\lambda \in \{-2, -1/2, 1\}$ (`pdCopula_neg_two`, `pdCopula_neg_half`, `pdCopula_one`, `pdCopulaDensity_neg_half`, `pdCopulaDensity_one`), and the Note 2 counterexample (`erratum_pdCopulaDensity_neg_half`).
11. [`AbsoluteContinuity.lean`](Papers/arxiv_2510_06177/AbsoluteContinuity.lean) — **Section 3.4 (Equation (11) Kendall Function & Theorem 3.2)**: Kendall distribution function $K_\lambda$ (`pdKendallFun`, `measureReal_cdf_le_eq_pdKendallFun`, `isUnitCdf_pdKendallFun`), Lebesgue decomposition into the density part (`pdACMeasure`, `withDensity_pdCopula_measure_rnDeriv`) and singular part supported on the zero curve (`pdZeroCurveY`, `pdSingularMeasure`, `pdCopula_measure_eq_add`, `pdCopula_measure_singularPart`), density total mass (`integral_pdCopulaDensity_pos`, `integral_pdCopulaDensity_of_le`), and Theorem 3.2 (`thm_absolutely_continuous`).
12. [`DependenceMeasures.lean`](Papers/arxiv_2510_06177/DependenceMeasures.lean) — **Section 3.7 (Equation (13) Kendall's Tau & Proposition 3.3)**: Closed-form and integral representations of Kendall's tau (`pdKendallsTau`, `pdKendallsTau_zero_param`, `pdKendallsTau_neg_one_param`, `pdKendallsTau_of_ne`), equivalence with `ProbabilityTheory.kendallTau (pdCopula lam).measure` (`kendallTau_pdCopula_measure`), and Proposition 3.3 (`strictAnti_pdKendallsTau`, `antitone_pdKendallsTau`, `continuous_pdKendallsTau`, `tendsto_pdKendallsTau_atTop`, `tendsto_pdKendallsTau_atBot`, `pdKendallsTau_mem_Ioo`, `range_pdKendallsTau`, `existsUnique_pdKendallsTau_eq`, `prop_Kendalls_tau_lambda`).
