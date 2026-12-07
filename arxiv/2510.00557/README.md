# Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, closed-form variable importance derivations,
finite-sample bias adjustments, ordinary-least-squares optimality characterizations, and
multi-block equicorrelated extensions from `arXiv:2510.00557v1`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Kelvyn K. Bladen,
D. Richard Cutler, and Alan Wisler, *"Mathematical Theory of Collinearity Effects on Machine
Learning Variable Importance Measures"*, `arXiv:2510.00557v1`
(https://arxiv.org/abs/2510.00557).

All three items below stem from a single algebraic step: extracting $\sqrt{\beta_i^2}$ as $\beta_i$
rather than $|\beta_i|$ when taking the principal square root of a squared-error loss excess. In
each case, both the general signed-magnitude statement valid for all $\beta_i \in \mathbb{R}$ and
the literal nonnegative-coefficient specialization ($0 \le \beta_i$) are proved in Lean, alongside
an explicit Gaussian product-space counterexample satisfying every standing assumption of
`arXiv:2510.00557v1`.

---

### 1. Principal Square Root $|\beta_i|$ vs. Signed $\beta_i$ in Closed-Form PaP Importance

- **Source location (`arXiv:2510.00557v1`)**: Section 2.2, Theorem 2.2 and Eq. (2.6)
  (`main.tex` lines 203–210), and Section 3.2.2, Eq. (3.1) (`main.tex` lines 474–477).
- **Note**: Definition 2.1 (Eq. (2.3)) defines
  $\mathrm{PaP}_i = \sqrt{\mathscr{L}(\hat{f}(\mathbf{X}^v_{\pi(i)}), \mathbf{y}^v) - \mathscr{L}(\hat{f}(\mathbf{X}^v), \mathbf{y}^v)} \ge 0$
  using the principal nonnegative square root. Substituting Eqs. (2.4) and (2.5) yields
  $\sqrt{2\beta_i^2 \mathrm{Var}(\mathbf{x}^v_i)} = |\beta_i|\sqrt{2\mathrm{Var}(\mathbf{x}^v_i)}$.
  Displayed Eq. (2.6) (and its Bessel-adjusted counterpart Eq. (3.1)) writes
  $\beta_i \sqrt{2\mathrm{Var}(\mathbf{x}^v_i)} = \beta_i \sqrt{2(1 + (p - 1)\Delta^2)}$
  without absolute value bars around $\beta_i$ (though the immediately following prose on line 212
  remarks that $\mathrm{PaP}_i$ depends on "the magnitude of the coefficient $\beta_i$"). When
  $\beta_i < 0$ and $\mathrm{Var}(\mathbf{x}^v_i) > 0$, the literal right-hand side is strictly
  negative while $\mathrm{PaP}_i > 0$.
- **Standing-assumption counterexample in Lean**:
  `Papers.arxiv_2510_00557.negSlopeSamplePapImportance_ne_unabs_formula` (in
  `Papers/arxiv_2510_00557/PermuteAndPredict.lean`) constructs the concrete Gaussian product space
  with $n = 2$, $p = 3$, $\Delta = 1/2 \in [0, 1)$, $\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$,
  independent $\varepsilon_k \overset{\mathrm{iid}}{\sim} \mathcal{N}(0, 1/10)$,
  $\hat{\boldsymbol{\beta}} = \boldsymbol{\beta} = (-1, -1, -1)$, and derangement
  $\pi = \mathrm{swap}(0, 1)$, proving $\mathrm{PaP}_0 = \sqrt{3} > 0$ whereas
  $\beta_0 \sqrt{2(1 + (p - 1)\Delta^2)} = -\sqrt{3} < 0$.
- **Amended statements in Lean**:
  - General $\beta_i \in \mathbb{R}$:
    `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_eq_abs_variance`,
    `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_eq_abs`,
    `Papers.arxiv_2510_00557.popPapImportance_twoLatentVectors_eq_abs`,
    `Papers.arxiv_2510_00557.samplePapImportance_of_derangement`, and
    `Papers.arxiv_2510_00557.besselAdjustedPap`.
  - Nonnegative slope $0 \le \beta_i$:
    `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_of_nonneg_variance`,
    `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_of_nonneg`,
    `Papers.arxiv_2510_00557.samplePapImportance_of_derangement_of_nonneg`, and
    `Papers.arxiv_2510_00557.besselAdjustedPap_of_nonneg`.

---

### 2. Principal Square Root $|\beta_i|$ vs. Signed $\beta_i$ in Exact and Simplified LOCO Closed Forms

- **Source location (`arXiv:2510.00557v1`)**: Section 2.3, Theorem 2.4 and Eq. (2.11)
  (`main.tex` lines 283–291); Section 2.3, Theorem 2.6 and Eq. (2.13) (`main.tex` lines 345–352);
  Appendix A (`main.tex` line 642); and Section 3.2.2, Eq. (3.2) (`main.tex` lines 480–483).
- **Note**: Definition 2.3 (Eq. (2.7)) defines $\mathrm{LOCO}_i \ge 0$ via the principal square root
  of the retrained validation MSE excess. Substituting Eqs. (2.4) and (2.10) yields
  $\sqrt{\beta_i^2 R} = |\beta_i|\sqrt{R}$, and simplifying at $c = c(\Delta, p)$ with
  $\Delta \in [0, 1)$ gives $|\beta_i|(1 - \Delta)\sqrt{1 + c}$. Eqs. (2.11), (2.13), and (3.2)
  write $\beta_i$ in place of $|\beta_i|$, which evaluates to a strictly negative number when
  $\beta_i < 0$ and $\Delta \in [0, 1)$, whereas $\mathrm{LOCO}_i > 0$.
- **Standing-assumption counterexamples in Lean**:
  `Papers.arxiv_2510_00557.negSlope_loco_exact_signed_counterexample` and
  `Papers.arxiv_2510_00557.negSlope_loco_simplified_signed_counterexample` (in
  `Papers/arxiv_2510_00557/TStatistic.lean`) instantiate the Gaussian latent model at $p = 3$,
  $\Delta = 1/2 \in [0, 1)$, $\mathrm{Var}(\varepsilon) = 1/10$, $c = c(1/2, 3) = 5/11$, and
  $\hat{\boldsymbol{\beta}} = \boldsymbol{\beta} = (-1, -1, -1)$, proving
  $\mathrm{LOCO}_0 = \sqrt{4/11} > 0$ while the un-absoluted right-hand sides equal
  $-\sqrt{4/11} < 0$.
- **Amended statements in Lean**:
  - General $\beta_i \in \mathbb{R}$:
    `Papers.arxiv_2510_00557.popLocoImportance_eq_exact`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_exact`,
    `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_one_add`,
    `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_ratio`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_one_add`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_ratio`, and
    `Papers.arxiv_2510_00557.dofAdjustedLoco` (in `Papers/arxiv_2510_00557/LocoImportance.lean`).
  - Nonnegative slope $0 \le \beta_i$:
    `Papers.arxiv_2510_00557.popLocoImportance_eq_exact_of_nonneg`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_exact_of_nonneg`,
    `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_one_add_of_nonneg`,
    `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_ratio_of_nonneg`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_one_add_of_nonneg`,
    `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_ratio_of_nonneg`, and
    `Papers.arxiv_2510_00557.dofAdjustedLoco_of_nonneg`.

---

### 3. Magnitude $|t_i|$ vs. Signed $t_i$ in the LOCO–$t$-Statistic Scaling Relation

- **Source location (`arXiv:2510.00557v1`)**: Section 2.3, Theorem 2.9 and Eq. (2.17)
  (`main.tex` lines 383–390).
- **Note**: Definition 2.7 (Eq. (2.15)) defines
  $t_i = \hat{\beta}_i / \mathrm{SE}(\hat{\beta}_i)$, which is linear in $\hat{\beta}_i$ and holds
  for all $\beta_i \in \mathbb{R}$ in Theorem 2.8 (Eq. (2.16)). By contrast, $\mathrm{LOCO}_i \ge 0$
  is nonnegative for all $\beta_i \in \mathbb{R}$. Theorem 2.9 (Eq. (2.17)) writes
  $t_i = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$ without taking $|t_i|$.
  When $\beta_i < 0$ (with $n > 1$, $\Delta \in [0, 1)$, and $\mathrm{Var}(\varepsilon) > 0$),
  $t_i < 0$ whereas $\mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)} > 0$.
- **Standing-assumption counterexample in Lean**:
  `Papers.arxiv_2510_00557.negSlope_tStatistic_loco_signed_counterexample` (in
  `Papers/arxiv_2510_00557/TStatistic.lean`) constructs the $20 \times 3$ centered Helmert design
  and Gaussian latent model at $n = 20$, $p = 3$, $\Delta = 1/2 \in [0, 1)$,
  $\mathrm{Var}(\varepsilon) = 1/10$, $c = 5/11$, and $\hat{\boldsymbol{\beta}} = \boldsymbol{\beta} = (-1, -1, -1)$,
  proving $t_0 < 0 < \mathrm{LOCO}_0 \sqrt{190}$ and $|t_0| = \mathrm{LOCO}_0 \sqrt{190}$.
- **Amended statements in Lean**:
  - General $\beta_i \in \mathbb{R}$:
    `Papers.arxiv_2510_00557.abs_tStatistic_eq_popLocoImportance_mul_sqrt`,
    `Papers.arxiv_2510_00557.abs_tStatistic_eq_sampleLocoImportance_mul_sqrt`, and
    `Papers.arxiv_2510_00557.abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt` (in
    `Papers/arxiv_2510_00557/TStatistic.lean`).
  - Nonnegative slope $0 \le \beta_i$:
    `Papers.arxiv_2510_00557.tStatistic_eq_popLocoImportance_mul_sqrt_of_nonneg` and
    `Papers.arxiv_2510_00557.tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg`.

## Source & Attribution

- **Title**: *Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance Measures*
- **Author(s)**: Kelvyn K. Bladen, D. Richard Cutler, Alan Wisler
- **Copyright**: Copyright © 2025 Kelvyn K. Bladen, D. Richard Cutler, Alan Wisler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00557 (`arXiv:2510.00557v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, propositions, algebraic simplifications, measure-theoretic
population and sample-matrix MSE derivations, finite-sample adjustments, and multi-block extensions
in `arXiv:2510.00557v1` are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`; zero `sorry`s and zero external `megatheorem` axioms) inside
`namespace Papers.arxiv_2510_00557`:

- **Formalized analytical and probabilistic content**: Section 2.1 (Latent Variable Framework),
  Section 2.2 (Derivation of Variable Importance for PaP), Section 2.3 (Derivation of Variable
  Importance for LOCO), Section 3.1 (Linear Model Importance Results; theoretical monotonicity
  comparison), Section 3.2.1 (analytic properties of $c(\Delta, p)$), Section 3.2.2 (Small Sample
  Bias; Bessel and degrees-of-freedom adjustments), Section 4, Section 4.2 ($K$ independent
  correlated predictor blocks and Strobl et al. independent blocks), Appendix A, Appendix B, and
  Appendix C (parity scaling transformation).
- **First-principles proof of Conjecture 2.5 and centered Gram identity (Eq. (B.1))**: Although
  `arXiv:2510.00557v1` introduces the rational absorption coefficient $c(\Delta, p)$ in
  Conjecture 2.5 (Eq. (2.12)) as an empirical postulate, this formalization also proves
  unconditionally that $\hat{\boldsymbol{\beta}} + \boldsymbol{\delta}(c(\Delta, p))$ is the
  unique global ordinary-least-squares minimizer of population and sample MSE under both feature
  dropping and independent feature permutation (`isMinOn_popMseLoss_dropFeature_iff`,
  `isMinOn_popMseLoss_permutedFeature_iff`, `isMinOn_olsObjective_dropFeature_iff`). Likewise, the
  centered Gram relation $\mathbf{X}^{\mathsf{T}}\mathbf{X} = (n - 1)\mathbf{A}\mathbf{A}^{\mathsf{T}}$
  used in Appendix B is proved both in expectation for column-centered i.i.d. latent samples
  (`expectedCenteredGram_eq`) and deterministically on explicit centered orthogonal Helmert designs
  (`gramMatrix_helmert_collinearity`).
- **Scope boundary for numerical simulations**: Sections 2.4 (`Simulation Design`) and 3 (`Results`)
  also report `R` Monte Carlo experiments (100 iterations across grids of $n$, $p$, and $\Delta$)
  for linear regression and nonparametric Random Forests (`randomForest`). Those empirical simulation
  runs and Random Forest heuristics are numerical experiments rather than formal theorems and are
  outside the theorem scope; their theoretical reference formulas, uniform-permutation finite-sample
  factor, and concrete Gaussian benchmark parameter settings ($n = 20$, $p = 3$, $\Delta = 1/2$,
  $\mathrm{Var}(\varepsilon) = 1/10$) are formalized and instantiated on product Gaussian measures.
- **Sign/magnitude note (`## Formalization Notes`)**: Because $\mathrm{PaP}_i$ and $\mathrm{LOCO}_i$ are defined
  as principal square roots of squared-error loss differences, extracting $\sqrt{\beta_i^2}$ yields
  $|\beta_i|$ for general $\beta_i \in \mathbb{R}$ and coincides with the displayed $\beta_i$
  formulas when $0 \le \beta_i$. Both versions are proved alongside standing-assumption Gaussian
  counterexamples for $\beta_i < 0$; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / appendix (`arXiv:2510.00557v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2510_00557.lean` | Re-exports all five modules under `Papers.arxiv_2510_00557` |
| Section 2.1 (Eqs. (2.1)–(2.2)), Eq. (2.4), Appendix B matrix algebra (Eqs. (B.3)–(B.7)) | `Papers/arxiv_2510_00557/LatentModel.lean` | `onesMatrix`, `collinearityMatrix`, `collinearityMatrix_mul_transpose`, `det_collinearityMatrix`, `posDef_collinearityMatrix_mul_transpose`, `inv_collinearityMatrix_mul_transpose_diag`, `inv_gramMatrix_diag_of_eq_smul`, `helmertLatentMatrix`, `gramMatrix_helmert_collinearity`, `IsStandardLatentVector`, `IsStandardLatentSample`, `covMatrix_latentPredictors`, `popMseLoss_latentPredictors_of_eq`, `sampleMseLoss_latentSamplePredictors_of_eq` |
| Section 2.2 (Definition 2.1, Eqs. (2.3), (2.5), Theorem 2.2, Eq. (2.6)), Section 3.2.2 (Eq. (3.1)) | `Papers/arxiv_2510_00557/PermuteAndPredict.lean` | `papImportance`, `popPapImportance`, `samplePapImportance`, `popPapImportance_latentPredictors_eq_abs`, `popPapImportance_twoLatentVectors_eq_abs`, `sampleMseLoss_permuteColumn_eq`, `samplePapImportance_of_derangement`, `uniformPerm_expected_sampleMseLoss_diff`, `besselAdjustedPap`, `popPapImportance_standardizedLatentPredictors_eq_abs`, `popPapImportance_eq_sqrt_two_mul_popDapImportance`, `negSlopeSamplePapImportance_ne_unabs_formula` |
| Section 2.3 (Definition 2.3, Eq. (2.8), Theorem 2.4, Eq. (2.11), Conjecture 2.5, Eq. (2.12), Theorem 2.6, Eqs. (2.13)–(2.14)), Section 3.2.1, Section 3.2.2 (Eq. (3.2)), Appendix A | `Papers/arxiv_2510_00557/LocoImportance.lean` | `locoImportance`, `absorptionDelta`, `retrainedCoeffs`, `popLocoImportance_eq_exact`, `sampleLocoImportance_eq_exact`, `absorptionCoeff`, `strictMonoOn_absorptionCoeff`, `div_sub_one_lt_absorptionCoeff`, `isMinOn_popMseLoss_dropFeature_iff`, `isMinOn_popMseLoss_permutedFeature_iff`, `isMinOn_olsObjective_dropFeature_iff`, `popLocoImportance_eq_simplified_one_add`, `popLocoImportance_of_isMinOn_permutedFeature`, `popLocoImportance_approx_bounds`, `dofAdjustedLoco` |
| Section 2.3 (Definition 2.7, Theorem 2.8, Theorem 2.9), Section 2.4.1, Appendix B (Eq. (B.1)), Appendix C | `Papers/arxiv_2510_00557/TStatistic.lean` | `centeredSamplePredictors`, `expectedCenteredGram_eq`, `olsStandardError`, `tStatistic`, `tStatistic_eq_closedForm`, `tStatistic_helmert_collinearity`, `plugInTStatistic_eq_closedForm`, `abs_tStatistic_eq_popLocoImportance_mul_sqrt`, `tStatistic_eq_popLocoImportance_mul_sqrt_of_nonneg`, `abs_tStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature`, `negSlope_tStatistic_loco_signed_counterexample`, `master_gaussian_simulation_witness` |
| Section 3.1, Section 4, Section 4.2 ($K$-block independent equicorrelated extension) | `Papers/arxiv_2510_00557/BlockExtensions.lean` | `papCollinearityFactor`, `locoCollinearityFactor`, `strictMonoOn_popPapImportance_delta`, `strictAntiOn_locoCollinearityFactor_Icc`, `strictAntiOn_popLocoImportance_delta`, `tendsto_popLoco_div_popPap_nhdsWithin_one`, `blockCollinearityMatrix`, `covMatrix_blockLatentPredictors`, `popPapImportance_blockLatentPredictors_eq_abs`, `isMinOn_popMseLoss_blockPermutedFeature_iff`, `popLocoImportance_blockLatentPredictors_eq_simplified`, `two_block_strobl_gaussian_witness` |
