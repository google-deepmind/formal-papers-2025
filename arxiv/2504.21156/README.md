# Publication Design with Incentives in Mind (`arXiv:2504.21156v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements and displays in `main_arxiv.tex` (`arXiv:2504.21156v2`). Each note explains the discrepancy relative to the paper's formal reasoning, cites the compiling Lean counterexample on genuine canonical carriers, and identifies the formalized statement.

### 1. Sign of the attention cost in Equation (2) (`main_arxiv.tex:286`)

- **Source location**: `main_arxiv.tex:286` (Equation (2), `arXiv:2504.21156v2`), compared with `main_arxiv.tex:293`, Lemma 1 (`main_arxiv.tex:1656–1661`), Lemma 6 (`main_arxiv.tex:2133`), and the subsequent threshold formulas (Proposition 1).
- **Note**: Equation `(2)` prints the planner loss as
  $\mathbb{E}_p[(\theta - a_p^\star(X,\Delta))^2] - c_a p(X,\Delta)$, subtracting $c_a p(X,\Delta)$. However, the attention-cost description on `main_arxiv.tex:293` and every formal lemma and theorem in the paper add $+ c_a p(X,\Delta)$ to the loss (under `c_a > 0`, subtracting `c_a p` would incentivize maximizing rather than penalizing publication).
- **Lean counterexample**: `Papers.arxiv_2504_21156.errata_eq2_minus_sign_refutes_lem_loss` ([`VerifiableDesigns.lean`](Papers/arxiv_2504_21156/VerifiableDesigns.lean)) fixes `η = 1`, `c_a = 1`, the unbiased zero-cost design `Δ = ⟨1, 0, 0⟩`, and the always-publish rule `p ≡ 1` satisfying every standing assumption, and proves that the literal minus-sign formula `literalPrintedLoss` violates both the conditional and integrated forms of Lemma 1 (`condExp_plannerLoss_unbiased`).
- **Amended formalization**: `Papers.arxiv_2504_21156.plannerLoss` ([`Defs.lean`](Papers/arxiv_2504_21156/Defs.lean)) adds `+ c_a * pVal`, under which `condExp_plannerLoss_unbiased`, `expectedPlannerLoss_eq_integral_obsLaw`, Proposition 1 (`isConstrainedOptimalRule_thresholdRule_optCutoff`), and all downstream comparison theorems hold cleanly.

### 2. `\argmax` vs. `\argmin` in Equation (6) (`main_arxiv.tex:982`)

- **Source location**: `main_arxiv.tex:982` (Equation (6), `arXiv:2504.21156v2`), compared with `main_arxiv.tex:973` ("minimizes expected loss over $(\theta,\varepsilon)$") and Theorem 2 (`main_arxiv.tex:1002–1013`).
- **Note**: Equation `(6)` prints $p^\star \in \argmax_{p \in \mathcal{P}} \mathbb{E}_{\theta,\varepsilon}[\mathcal{L}_p(X(\Delta_p^\star), \Delta_p^\star, \theta)]$ instead of $\argmin_{p \in \mathcal{P}}$. Because $\mathcal{L}_p$ is the planner's loss (not negative loss), maximizing expected loss would prefer trivial non-publication `p ≡ 0` over informative smoothed cutoffs.
- **Lean counterexample**: `Papers.arxiv_2504_21156.errata_eq6_argmax_refutes_theorem2` ([`OptimalManipulation.lean`](Papers/arxiv_2504_21156/OptimalManipulation.lean)) exhibits `InManipSetting 1 1 1 0` with `S = 1`, where the valid rule `p ≡ 0` and planner-preferred response `σ ≡ none` yields `expectedManipLoss = 1`, strictly exceeding the expected loss achieved by the optimal linearly smoothed cutoff rule of Theorem 2(a).
- **Amended formalization**: `Papers.arxiv_2504_21156.IsOptimalManipEquilibrium` ([`Defs.lean`](Papers/arxiv_2504_21156/Defs.lean)) minimizes `expectedManipLoss`, under which `exists_optimalManipEquilibrium_linearlySmoothedCutoff` and `optimalManipRule_ae_eq_linearlySmoothedCutoff` ([`OptimalManipulation.lean`](Papers/arxiv_2504_21156/OptimalManipulation.lean)) hold.

### 3. Sign symmetry and envelope derivative sign in Equation (10) and Lemma 7 (Appendix B, `main_arxiv.tex:2154, 2177, 2224`)

- **Source location**: `main_arxiv.tex:2154` (Equation (10)), `main_arxiv.tex:2177` (Lemma 7(a)), and `main_arxiv.tex:2224` (`arXiv:2504.21156v2`).
- **Note**:
  1. The optimization objective $(\omega^2(\beta_\Delta^2 - Y^2) + c_a)p$ and constraint $p - c_m|\beta_\Delta| = v$ in Equation (10) depend on $\beta_\Delta$ solely through $|\beta_\Delta|$ and $\beta_\Delta^2$. Consequently, whenever $\tilde{p}(Y,v) > v$, both $(\tilde{p}(Y,v), +\beta_\Delta(Y,v))$ and $(\tilde{p}(Y,v), -\beta_\Delta(Y,v))$ are minimizers, so uniqueness in Lemma 7(a) holds for `(p̃, |β_Δ|)` (or for signed `(p̃, β_Δ)` under `β_Δ ≥ 0`).
  2. The proof display on `main_arxiv.tex:2224` prints $\frac{\partial \mathcal{L}^\star(Y,v)}{\partial v} = \frac{2\omega^2(\check{p}-v)\check{p}}{c_m^2} < 0$, omitting the leading minus sign; the actual derivative is $-2\omega^2(\check{p}-v)\check{p}/c_m^2 < 0$, which validates the negative sign claimed in Lemma 7(b).
- **Lean counterexample**: `Papers.arxiv_2504_21156.errata_eq10_sign_symmetry_two_minimizers` ([`AsymmetricCondLoss.lean`](Papers/arxiv_2504_21156/AsymmetricCondLoss.lean)) shows at `η = 1`, `c_a = 1`, `c_m = 1`, `S = 0`, `y = 2`, `v = 1 / 2` (with `|y| = 2 ≠ 1 = gammaStar 1 1 0`) that both `(1, 1 / 2)` and `(1, -1 / 2)` are feasible and achieve `condLossStar 1 1 1 0 2 (1 / 2)`.
- **Amended formalization**: Magnitude uniqueness `optManip_unique_abs`, nonnegative-bias uniqueness `optManip_unique_nonneg`, and the signed envelope derivative `hasDerivAt_condLossStar_of_gt` (`-(2 * ω^2 * (p̃ - v) * p̃ / c_m^2) < 0`) are proved in [`AsymmetricCondLoss.lean`](Papers/arxiv_2504_21156/AsymmetricCondLoss.lean).

### 4. Boundary equality for expensive designs in Section 5 prose (`main_arxiv.tex:1158`)

- **Source location**: `main_arxiv.tex:1158` (prose following Definition 6, `arXiv:2504.21156v2`), compared with Definition 2 (`main_arxiv.tex:522–527`).
- **Note**: Definition 2 defines a cheap design via strict inequality $C_\Delta < \mathbb{P}(|X(\Delta)| \ge \gamma^\star_\Delta)$ and an expensive design as the complementary weak inequality $\mathbb{P}(|X(\Delta)| \ge \gamma^\star_\Delta) \le C_\Delta$. Section 5 prose remarks that $\mathrm{IC}(E) > 0$ when $E$ is expensive; however, at the exact equality boundary $C_E = \mathbb{P}(|X(E)| \ge \gamma^\star_E)$, $E$ satisfies `IsExpensive` while its optimal cutoff coincides with $\gamma^\star_E$, yielding $\mathrm{IC}(E) = 0$.
- **Lean counterexample**: `Papers.arxiv_2504_21156.errata_section5_boundary_incentiveCost_zero` ([`PreAnalysisComparison.lean`](Papers/arxiv_2504_21156/PreAnalysisComparison.lean)) constructs the unbiased boundary design at `η = 1`, `c_a = 1`, `E.stdErr = 1`, and `E.cost = tailProb 1 E (gammaStar 1 1 1)` (`0 < E.cost < 1`), proving both `IsExpensive 1 1 E` and `incentiveCost 1 1 E = 0`.
- **Amended formalization**: `Papers.arxiv_2504_21156.incentiveCost_pos_of_tailProb_lt` ([`PreAnalysisComparison.lean`](Papers/arxiv_2504_21156/PreAnalysisComparison.lean)) establishes strict positivity `0 < incentiveCost η c_a E` on the strictly expensive regime `tailProb η E (gammaStar η c_a E.stdErr) < E.cost`, and Proposition 10 is completely unaffected since its parts `(a)` and `(b)` hypothesis `IC(E) = 0` and `IC(E) > (1 + 2 S c_m) / c_m^2` respectively.

## Source & Attribution

- **Title**: *Publication Design with Incentives in Mind*
- **Author(s)**: Ravi Jagadeesan, Davide Viviano
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.21156 (`arXiv:2504.21156v2`); arXiv econ.EM (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This directory formalizes the theoretical model, definitions, lemmas, propositions, theorems,
corollaries, calibration equations, and proofs of `arXiv:2504.21156v2` (*Publication Design with
Incentives in Mind*, by Ravi Jagadeesan and Davide Viviano,
`main_arxiv.tex`) inside `namespace Papers.arxiv_2504_21156`.

- **Canonical carriers**: Probability laws and expectations are built on `Mathlib` Gaussian
  measures (`gaussianReal`, `gaussianPDFReal`, `noiseJointMeasure`, `MeasureTheory.condExp`) and
  `TauCeti` / `PaperLib` Gaussian moment, symmetry, derivative, and quantile APIs
  (`ProbabilityTheory.stdNormalQuantile`).
- **Empirical data & calibration scope (Section 6)**: Section 6 calibrates $(\eta^2, c_a, c_m)$
  to empirical PubMed $p$-value data from Head et al. (2015) and pharmaceutical trial cost ratios
  from Sertkaya et al. (2024) and presents numerical simulation tables and plots (Figures 2, 4, 5,
  6, 7 and Tables 1–2; whereas Figures 1 and 3 are the TikZ model timelines formalized in
  [`Defs.lean`](Papers/arxiv_2504_21156/Defs.lean)). Every theoretical calibration equation in Section 6.1 (Remark 1
  attention-cost calibration, bunching calibration of $c_m$, two-sided quantile calibration of
  $\eta^2$, and normalized medical-study parameter witnesses) is formalized in
  [`DesignComparison.lean`](Papers/arxiv_2504_21156/DesignComparison.lean) and
  [`PreAnalysisComparison.lean`](Papers/arxiv_2504_21156/PreAnalysisComparison.lean).
- **Source statement notes (`## Formalization Notes`)**: Four minor typographical/convention discrepancies in
  `main_arxiv.tex` (the sign in Equation `(2)`, the `\argmax` vs. `\argmin` in Equation `(6)`,
  sign symmetry and derivative sign in Equation `(10)` / Lemma 7 of Appendix B, and the equality
  boundary of expensive designs in Section 5) are documented with compiling Lean counterexamples
  and amended theorems in `## Formalization Notes`.

## Module & Section Inventory

| Module | Paper Sections & Source Items | Key Lean Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2504_21156.lean`](Papers/arxiv_2504_21156/) | Root export (`arXiv:2504.21156v2`) | Re-exports all 10 formalization modules |
| [`Defs.lean`](Papers/arxiv_2504_21156/Defs.lean) | Section 2, Section 3 (Definitions 1–2, Setting 1), Section 4 (Setting 2, Equation (6)), Appendix B (Equation (10)), Section 5 (pre-analysis plan setting, Definition 6) | `ResearchDesign`, `noiseJointMeasure`, `obsX`, `obsLaw`, `audienceAction`, `plannerLoss`, `IsPublicationRule`, `IsConstrainedOptimalRule`, `thresholdRule`, `gammaStar`, `optCutoff`, `IsCheap`, `IsExpensive`, `IsWorthwhile`, `upsilon`, `PlannerPreferred`, `linearlySmoothedCutoff`, `indirectUtility`, `manipCondLoss`, `IsOptimalManipEquilibrium`, `condLossStar`, `incentiveCost`, `optimalManipLoss` |
| [`GaussianPrelim.lean`](Papers/arxiv_2504_21156/GaussianPrelim.lean) | Appendix A (Lemmas 1, 2, 4) | `obsX_condLaw_given_theta`, `indepFun_researcherType_posteriorResidual`, `condExp_plannerLoss_unbiased`, `expectedPlannerLoss_eq_integral_obsLaw`, `expectedPlannerLoss_thresholdRule`, `hasDerivAt_upsilon`, `strictMonoOn_upsilon_Icc`, `upsilon_gt_one_sub_cube`, `upsilon_lt_one`, `upsilon_gt_one_sub_third_mul_sq` |
| [`VerifiableDesigns.lean`](Papers/arxiv_2504_21156/VerifiableDesigns.lean) | Section 3.1–3.2 & Appendix A (Proposition 1 + Footnote 3 uniqueness, Corollary 1, Propositions 2–3, Lemma 5) | `isConstrainedOptimalRule_thresholdRule_optCutoff`, `ae_eq_thresholdRule_optCutoff_of_isConstrainedOptimalRule`, `optimalDesignLoss_lt_sq_of_isCheap`, `isWorthwhile_iff_of_isExpensive`, `isWorthwhile_of_postVarRed_ge`, `not_isWorthwhile_of_postVarRed_lt`, `errata_eq2_minus_sign_refutes_lem_loss` |
| [`DesignComparison.lean`](Papers/arxiv_2504_21156/DesignComparison.lean) | Section 3.3 & Appendix A (Examples 1–2, Equation (4), Propositions 4–5, Theorem 1, Remarks 1–2) | `sampleSizeDesign_comparison`, `observationalRandomBias_law`, `verifiableTwoDesignRule_isOptimal`, `plannerPreferred_of_isCheap`, `attentionCostThreshold_pos`, `plannerPreferred_iff_lt_attentionCostThreshold`, `upsilonRemainder`, `attentionCostThreshold_eq_sub_upsilonRemainder`, `plannerPreferred_of_postVarRed_sub_ge`, `plannerPreferred_symm_of_postVarRed_sub_le`, `plannerPreferred_of_isCheap_right_postVarRed_sub_ge`, `plannerPreferred_symm_of_isCheap_right_postVarRed_sub_le`, `gammaStar_eq_iff_c_a_eq`, `internalizedCostLoss_lt_iff`, `internalizedCostLoss_lt_of_postVarRed_sub_ge`, `internalizedCostLoss_symm_lt_of_postVarRed_sub_le` |
| [`AsymmetricCondLoss.lean`](Papers/arxiv_2504_21156/AsymmetricCondLoss.lean) | Appendix B (Lemmas 6–7) | `condExp_manipPlannerLoss_strategy`, `expectedManipLoss_eq_integral_manipCondLoss`, `optManip_mem_and_achieves`, `optManip_unique_abs`, `errata_eq10_sign_symmetry_two_minimizers`, `hasDerivAt_condLossStar_of_gt`, `strictAntiOn_condLossStar_of_gt`, `strictMonoOn_condLossStar_of_lt` |
| [`AsymmetricLemmas.lean`](Papers/arxiv_2504_21156/AsymmetricLemmas.lean) | Appendix B.1 (Lemma 8) | `continuous_linearlySmoothedCutoff`, `isPublicationRule_linearlySmoothedCutoff`, `isPlannerPreferredBestResponse_smoothedCutoff`, `lipschitzWith_indirectUtility`, `smoothedCutoff_condLoss_le`, `indirectUtility_eq_of_condLoss_eq_smoothedCutoff`, `eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo` |
| [`SmoothedCutoffLoss.lean`](Papers/arxiv_2504_21156/SmoothedCutoffLoss.lean) | Appendix B.1 (smoothed-cutoff expected loss formula & half-line symmetry) | `smoothedCutoffExpectedLoss_eq_integral`, `expectedManipLoss_ge_half_sum` |
| [`SmoothedCutoffOpt.lean`](Papers/arxiv_2504_21156/SmoothedCutoffOpt.lean) | Appendix B.1 (continuity & interior boundary derivatives) | `continuousOn_smoothedCutoffExpectedLoss`, `mem_Ioo_of_isMinOn_smoothedCutoffExpectedLoss` |
| [`OptimalManipulation.lean`](Papers/arxiv_2504_21156/OptimalManipulation.lean) | Section 4.1–4.2 & Appendix B.1–B.2 (Theorem 2, Propositions 6–9) | `exists_optimalManipEquilibrium_linearlySmoothedCutoff`, `optimalManipRule_ae_eq_linearlySmoothedCutoff`, `optimalManipRule_unique_cutoff_ae_eq`, `prop_non_surprisingPublish`, `prop_surprisingNotPublish`, `prop_surprisingNotPublish_active`, `prop_manipulation_equilibrium`, `prop_bunching_equilibrium`, `errata_eq6_argmax_refutes_theorem2` |
| [`PreAnalysisComparison.lean`](Papers/arxiv_2504_21156/PreAnalysisComparison.lean) | Section 5, Section 6.1, & Appendix C (Proposition 10, incentive-cost properties & calibration) | `incentiveCost_nonneg`, `incentiveCost_eq_zero_of_isCheap`, `incentiveCost_pos_of_tailProb_lt`, `errata_section5_boundary_incentiveCost_zero`, `optimalDesignLoss_lt_optimalManipLoss_of_isCheap`, `optimalManipLoss_lt_optimalDesignLoss_of_incentiveCost_gt`, `bunchingCalibration_c_m_eq_iff`, `quantileCalibration_threshold_eq_iff`, `exists_preAnalysis_cheap_witness`, `exists_preAnalysis_expensive_dominates_witness`, `exists_medicalCalibration_witness` |
