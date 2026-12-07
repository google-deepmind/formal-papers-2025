# On Theoretical Interpretations of Concept-Based In-Context Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Concept-Based In-Context Learning (CB-ICL)**
from `arXiv:2509.20882v2` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record a minor sign discrepancy in Appendix A.4 of *On Theoretical Interpretations
of Concept-Based In-Context Learning* by Huaze Tang, Tianren Peng, and Shao-lun Huang
(`arXiv:2509.20882v2`, `main.tex`), affecting Corollaries A.15 and
A.17 and the two intermediate spectral upper bounds immediately following Corollary A.17, together
with the amended statements and compiling counterexamples on genuine carriers satisfying all
standing assumptions of the paper. The main-text theorems (including Theorem 4.4) are unaffected.

---

### 1. Sign of the Query Residual $\mathsf{R}(x_Q)$ in Appendix A.4 (Corollaries A.15, A.17, and Lines 1028–1031)

- **Source location**: `arXiv:2509.20882v2` (`main.tex`),
  Appendix A.4:
  - Corollary A.15 (`\label{col:excessive_risk_incomplete_insufficient}`, lines 924–947);
  - Corollary A.17 (`\label{col:excessive_risk_incomplete_insufficient_simple}`, lines 980–1020);
  - Intermediate spectral upper bounds following Lemma `lem:better_ub_complete_insufficient`
    (lines 1022–1033, specifically lines 1028 and 1031).
- **Statement in the preprint**:
  In Equation (1) (`\label{equ:model}`, line 119), the ground-truth conditional distribution is
  decomposed as
  $$P_{Y|X}(y \mid x_Q) = \underline{\alpha}^{\mathrm{T}} f(x_Q, y) + R(x_Q, y),$$
  and the estimated distribution is $\hat{P}_{Y|X}(y \mid x_Q) = \underline{\hat{\alpha}}^{\mathrm{T}} f(x_Q, y)$
  (line 141). Consequently, the pointwise prediction error is
  $$\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q) = \underline{\hat{\alpha}}^{\mathrm{T}} f(x_Q, y) - \underline{\alpha}^{\mathrm{T}} f(x_Q, y) - R(x_Q, y).$$
  In line 940 of the proof of Corollary A.15, the substitution writes $+ R(x_Q, y)$ instead of
  $- R(x_Q, y)$ inside the square:
  $$\sum_y \left(\underline{\hat{\alpha}}^{\mathrm{T}} f(x_Q, y) - \underline{\alpha}^{\mathrm{T}} f(x_Q, y) + R(x_Q, y)\right)^2.$$
  This flips the sign of the two cross-terms linear in $\mathsf{R}(x_Q)$ in Corollary A.15 (lines
  930–931):
  $$- 2 \mathsf{R}^{\mathrm{T}}(x_Q) f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\perp(x^n) \underline{\alpha} + \frac{2}{n} \mathsf{R}^{\mathrm{T}}(x_Q) f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\dagger(x^n) f(x^n) \mathsf{R}(x^n),$$
  writes $-\mathsf{R}(x_Q)$ instead of $+\mathsf{R}(x_Q)$ inside the squared Euclidean norm in
  Corollary A.17 (line 995):
  $$\left\| f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\perp(x^n) \underline{\alpha} - \mathsf{R}(x_Q) - \frac{1}{n} f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\dagger(x^n) f(x^n) \mathsf{R}(x^n) \right\|^2,$$
  and propagates the same $-\mathsf{R}(x_Q)$ bias term into the two intermediate spectral upper
  bounds at lines 1028 and 1031:
  $$\frac{1}{n}\lambda_1\left(\mathbf{F}(x_Q)\mathbf{F}_n^{\dagger}(x^n)\right) S_K\left(\mathbf{A}(x^n)\right) + \left\| f^{\mathrm{T}}(x_Q)\mathbf{F}_n^\perp(x^n)\underline{\alpha} - \mathsf{R}(x_Q) - \frac{1}{n} f^{\mathrm{T}}(x_Q)\mathbf{F}_n^{\dagger}(x^n)f(x^n)\mathsf{R}(x^n)\right\|^2$$
  and
  $$\frac{K}{n}\lambda_1\left(\mathbf{F}(x_Q)\mathbf{F}_n^{\dagger}(x^n)\right)\lambda_1\left(\mathbf{A}(x^n)\right) + \left\| f^{\mathrm{T}}(x_Q)\mathbf{F}_n^\perp(x^n)\underline{\alpha} - \mathsf{R}(x_Q) - \frac{1}{n} f^{\mathrm{T}}(x_Q)\mathbf{F}_n^{\dagger}(x^n)f(x^n)\mathsf{R}(x^n)\right\|^2.$$
- **Impact on Theorem 4.4**:
  When taking the expectation over $x_Q \sim P_X$ to obtain Theorem 4.4
  (`\label{thm:incomplete_insufficient}`, lines 262–272 and 1035–1044), both cross-terms involving
  $\mathsf{R}(x_Q)$ vanish by the orthogonality condition
  $\sum_{x_Q, y} P_X(x_Q) f_k(x_Q, y) R(x_Q, y) = 0$ (line 123, used in line 1044), while the
  quadratic term $\sum_y R^2(x_Q, y)$ is invariant under the sign of $\mathsf{R}(x_Q)$. Thus
  Theorem 4.4 holds verbatim as stated in the paper.
- **Amended statements**:
  With $\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q) = (\underline{\hat{\alpha}} - \underline{\alpha})^{\mathrm{T}} f(x_Q, y) - R(x_Q, y)$:
  1. The two linear cross-terms in Corollary A.15 become
     $$+ 2 \mathsf{R}^{\mathrm{T}}(x_Q) f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\perp(x^n) \underline{\alpha} - \frac{2}{n} \mathsf{R}^{\mathrm{T}}(x_Q) f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\dagger(x^n) f(x^n) \mathsf{R}(x^n)$$
     (formalized as `Papers.arxiv_2509_20882.excessiveRisk_eq_trace_secondMomentF_add` in
     `Papers/arxiv_2509_20882/ExcessiveRiskDecomp.lean` and verified on the witness by
     `Papers.arxiv_2509_20882.excessiveRisk_errata_eq_repairedCorA15RHS` in
     `Papers/arxiv_2509_20882/ErrataWitness.lean`).
  2. The squared-norm bias term in Corollary A.17 becomes
     $$\left\| f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\perp(x^n) \underline{\alpha} + \mathsf{R}(x_Q) - \frac{1}{n} f^{\mathrm{T}}(x_Q) \mathbf{F}_n^\dagger(x^n) f(x^n) \mathsf{R}(x^n) \right\|^2$$
     (formalized as `Papers.arxiv_2509_20882.excessiveRisk_eq_trace_blockCovA_add_norm` in
     `Papers/arxiv_2509_20882/ExcessiveRiskDecomp.lean` and verified on the witness by
     `Papers.arxiv_2509_20882.excessiveRisk_errata_eq_repairedCorA17RHS` in
     `Papers/arxiv_2509_20882/ErrataWitness.lean`).
  3. The two intermediate spectral upper bounds at lines 1028 and 1031 carry the same
     $+\mathsf{R}(x_Q)$ sign inside the squared norm (formalized as
     `Papers.arxiv_2509_20882.excessiveRisk_le_topEigenvalueSum_add_norm` and
     `Papers.arxiv_2509_20882.excessiveRisk_le` in `Papers/arxiv_2509_20882/ExcessiveRisk.lean`).
- **Compiling Lean counterexamples**:
  In `Papers/arxiv_2509_20882/ErrataWitness.lean`, we construct an explicit incomplete and
  insufficient CB-ICL model on $X = \mathrm{Fin}\, 2$, $M = 2$, $K = 3$
  (`witnessPX`, `errataPY`, `errataF`, `errataAlpha`, `errataR`, `errataXQ`) that satisfies all
  standing and local assumptions of Section 3 and Appendix A.4:
  1. `isProbDist_witnessPX`: uniform query distribution $P_X(0) = P_X(1) = 1/2$;
  2. `isCondProbDist_errataPY`: valid conditional label probabilities $P_{Y|X}(y \mid x) \in \{3/4, 1/4\}$;
  3. `isNormalizedCoord_errataF` and `hasBiasPadding_errataF`: centered unit-norm non-bias
     coordinates ($\sum_y f_k(x, y) = 0$ and $\sum_y f_k^2(x, y) = 1$ for $k \in \{0, 1\}$) and
     bias padding $f_2(x, y) = 1/\sqrt{2}$;
  4. `hasConceptDecomposition_errataPY` and `isOrthogonalResidual_errataR`: Equation (1)
     decomposition $P_{Y|X}(y \mid x) = \underline{\alpha}^{\mathrm{T}} f(x, y) + R(x, y)$ with
     $\sum_{x, y} P_X(x) f_k(x, y) R(x, y) = 0$ for all $k \in \mathrm{Fin}\, 3$;
  5. `errataR_ne_zero` and `not_isSufficientDemos_errataF_n`: non-vanishing residual
     $R(0, 0) = 1/4 \ne 0$ and singular empirical Gram matrix $\mathbf{F}_n(x^n) \in \mathbb{R}^{3 \times 3}$
     for every $n \ge 1$.

  Testing two constant-zero demonstration sequences at query $x_Q = 1$ refutes all affected lines:
  - **At $n = 1$ (`errataXSeq`)**: the true conditional excessive risk is $7/8$
    (`excessiveRisk_errata_eq`), matching `corA15RepairedRHS` and `corA17RepairedRHS`, whereas the
    printed Corollary A.15 and A.17 formulas (`corA15PrintedRHS`, `corA17PrintedRHS`) evaluate to
    $3/8 \ne 7/8$ (`errata_corA15_corA17_counterexample`), and the printed line-1028 upper bound
    (`appA4Line1028PrintedRHS`) is at most $3/8 < 7/8$ (`appA4Line1028PrintedRHS_errata_lt`).
  - **At $n = 3 = K$ (`errataXSeq3`)**: the true conditional excessive risk equals $5/8$
    (`excessiveRisk_errata_eq_n`), while the printed line-1031 upper bound
    (`appA4Line1031PrintedRHS`) evaluates to $3/8$ (since $K/n = 1$,
    $\lambda_1(\mathbf{F}(x_Q)\mathbf{F}_3^\dagger) = 1$, $\lambda_1(\mathbf{A}(x^3)) = 3/8$, and
    the printed bias norm vanishes) and `appA4Line1028PrintedRHS ≤ appA4Line1031PrintedRHS = 3/8 < 5/8`.
    Thus both printed intermediate inequalities fail simultaneously, whereas the amended bounds
    `excessiveRisk_le_topEigenvalueSum_add_norm` and `excessiveRisk_le` hold ($5/8 \le 7/8$,
    bundled in `errata_appA4_inequalities_counterexample`).

## Source & Attribution

- **Title**: *On Theoretical Interpretations of Concept-Based In-Context Learning*
- **Author(s)**: Huaze Tang, Tianren Peng, Shao-lun Huang
- **Copyright**: Copyright © 2025 Huaze Tang, Tianren Peng, Shao-lun Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20882 (`arXiv:2509.20882v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope of Formalization

All mathematical definitions, lemmas, propositions, corollaries, and theorems from Section 3,
Section 4, Appendix A, and Appendix B of `arXiv:2509.20882v2` are formalized in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems or unproven
conjecture hypotheses. Section 5 of the paper reports empirical LLM benchmark experiments on MMLU,
MMLU-Pro, GPQA, and GPQA-Diamond and contains no formal theorems.

A minor sign discrepancy in the intermediate query-residual cross-terms of Appendix A.4
(Corollaries A.15 and A.17 and the two intermediate spectral upper bounds at lines 1028 and 1031)
is documented in `## Formalization Notes` together with the amended identities
(`excessiveRisk_eq_trace_secondMomentF_add`, `excessiveRisk_eq_trace_blockCovA_add_norm`), the
repaired pointwise spectral upper bounds (`excessiveRisk_le_topEigenvalueSum_add_norm`,
`excessiveRisk_le`), and compiling counterexamples (`errata_corA15_corA17_counterexample`,
`errata_appA4_inequalities_counterexample`) satisfying all standing assumptions of the paper. The
query-averaged bound in Theorem 4.4 is unaffected because the linear cross-terms in
$\mathsf{R}(x_Q)$ integrate to zero under $\mathbb{E}_{P_X}$ by residual orthogonality.

---

## Section-to-Module Mapping

| Paper section / appendix (`arXiv:2509.20882v2`) | Lean module | Main formalized items |
|:--- |:--- |:--- |
| Section 3: CB-ICL Model Formulation | `Papers/arxiv_2509_20882/Model.lean` | Conditional independence model (`ProbabilityTheory.IsProbDist`, `IsCondProbDist`, `demoLabelProb`, `promptJointProb`, `condExpectScalar`, `condExpectVec`, `condExpectMat`); normalized and bias-padded semantic embeddings (`IsNormalizedCoord`, `HasBiasPadding`); ground-truth concept projection Eq. (1) (`HasConceptDecomposition`, `IsOrthogonalResidual`, `IsCompleteModel`); prompt concept extractor Eq. (2) (`embMat`, `gramF`, `demoEmbMat`, `empGramF`, `empMeanF`, `hatAlpha`, `IsSufficientDemos`, `hatPY`); mean-squared and excessive risk Eq. (3) (`mseRisk`, `excessiveRisk`, `expectedExcessiveRisk`); covariance, null-space, and residual operators (`covA`, `blockCovA`, `nullProjF`, `resVec`, `demoResVec`, `expectedGramF`, `secondMomentF`, `paddedProbVec`, `tildeBlockA`). |
| Section 4.1, Appendix A.1 | `Papers/arxiv_2509_20882/Spectrum.lean` | Largest real eigenvalue `maxEigenvalue` (bridged to `Matrix.IsHermitian.maxEigenvalue`) and top-$K$ eigenvalue sum `topEigenvalueSum`; Lemma A.1 (`eigenvalue_covA_dichotomy`, `eigenvalue_covA_le_max`, `lemma_spectrum`); Lemma A.2 (`dotProduct_covA_mulVec_le`, `maxEigenvalue_covA_le`); Lemma A.3 (`maxEigenvalue_blockCovA_eq_sup`); Lemma 4.1 (`posSemidef_covA`, `posSemidef_blockCovA`, `lemma_lambda_1_ub`). |
| Appendix B.1 | `Papers/arxiv_2509_20882/SimilarityScore.lean` | Unit bias-entry lemmas (`gramF_bias_apply`, `empGramF_bias_apply`); Theorem B.1 (`one_le_maxEigenvalue_gramF_mul_inv_empGramF`); Proposition B.2 (`maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff`, `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq`, `empGramF_eq_gramF_of_const`, `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_const`, `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_single_eq`). |
| Section 4.2 (line 247), Appendices A.2, A.3, A.4 | `Papers/arxiv_2509_20882/ExcessiveRiskDecomp.lean` | Second-moment decomposition (`secondMomentF_eq_demoEmbMat_tildeBlockA`); Lemmas A.4, A.9, A.14 (`condExpectVec_hatAlpha_complete_sufficient`, `condExpectVec_hatAlpha_complete`, `condExpectVec_hatAlpha`); Corollaries A.5, A.10, A.15 (`excessiveRisk_complete_sufficient_eq_trace_secondMomentF_sub`, `excessiveRisk_complete_eq_trace_secondMomentF_sub_add`, `excessiveRisk_eq_trace_secondMomentF_add`); Lemmas A.6, A.11, A.16 (`trace_inv_sum_paddedProbVec_complete_sufficient`, `trace_pinv_sum_paddedProbVec_complete`, `trace_pinv_sum_paddedProbVec`); Corollaries A.7, A.12, A.17 (`excessiveRisk_complete_sufficient_eq_trace_blockCovA`, `excessiveRisk_complete_eq_trace_blockCovA_add_norm`, `excessiveRisk_eq_trace_blockCovA_add_norm`); null-space penalty vanishing (`nullBiasVec_dotProduct_self_eq_zero_of_gramF_eq_empGramF`). |
| Sections 4.1–4.3, Appendices A.2–A.4 | `Papers/arxiv_2509_20882/ExcessiveRisk.lean` | Spectral trace inequalities (`trace_mul_le_maxEigenvalue_mul_trace`, `trace_pinv_mul_blockCovA_le`, `demoResVec_quad_pinv_le`); Lemmas A.8 and A.13 (`excessiveRisk_complete_sufficient_le_topEigenvalueSum`, `excessiveRisk_complete_le_topEigenvalueSum_add_norm`); Theorem 4.2 (`excessiveRisk_complete_sufficient_le`); Theorem 4.3 (`excessiveRisk_complete_le`); repaired intermediate bounds (`excessiveRisk_le_topEigenvalueSum_add_norm`, `excessiveRisk_le`); Theorem 4.4 (`expectedExcessiveRisk_eq`, `expectedExcessiveRisk_le`). |
| Section 4.4, Appendices A.5 and A.6 | `Papers/arxiv_2509_20882/LabelPrediction.lean` | Sorted posterior probabilities `sortedProb`, threshold losses `thresholdLoss`, and label predictor Eq. (24) (`IsPredLabel`, `predLabel`, `isPredLabel_predLabel`); Lemma 4.5 (`pair_sq_sub_le_mseRisk`, `thresholdLoss_le_mseRisk_of_isPredLabel`, `label_pred_prob_ge_of_mseRisk_lt`, `predLabel_prob_ge_of_mseRisk_lt`, `predLabel_prob_eq_max_of_mseRisk_lt`); discrete and continuous assignment problems (`discreteAssignWeight`, `discreteAssignSet`, `IsContinuousAssignWeight`, `continuousAssignSet`, `isCompact_continuousAssignSet`, `exists_isMinOn_continuousAssignSet`, `exists_isMinOn_discreteAssignSet`, `discreteAssign_min_ge_continuousAssign_min`); Lemma A.18 (`isContinuousAssignWeight_discreteAssignWeight`, `continuous_relaxation_le_discreteAssign`); adjacent discrete slopes (`adjDiscreteSlope`, `strictMono_adjDiscreteSlope`). |
| Section 4.4, Appendix A.6 | `Papers/arxiv_2509_20882/ErrorProbability.lean` | Secant-line lower envelope (`sortedProb_sub_secantLowerBound_eq`, `secantLowerBound_le_sortedProb`, `secantLowerBound_lt_of_ne`); Lemma A.19 (`lemma_extreme_two_support`, `exists_adjacent_two_support_minimizer_continuousAssignSet`); Lemma A.20 (`two_point_convex_weight`, `two_point_convex_prob_eq`, `adjacent_two_point_lower_bound`); Theorem 4.6 (`expected_predLabel_prob_ge`, `expected_predLabel_prob_ge_of_eq`, `expected_predLabel_prob_ge_of_strictMax`). |
| Intended-Domain Non-Vacuity Witnesses | `Papers/arxiv_2509_20882/Witnesses.lean` | Two-class complete/sufficient witness (`witnessPX`, `witnessF`, `witnessAlpha`, `witnessPY`, `witness_complete_sufficient_joint_nonvacuity`) and `x`-dependent three-class strictly decreasing witness on `X = Fin 2` (`witness3PX`, `witness3F`, `witness3Alpha`, `witness3PY`, `witness3F_zero_ne_one`, `witness3PY_zero_ne_one`, `witness3XSeq5`, `witness3XSeq5_nonconst`, `witness3YSeq`, `witness3W1`, `witness3W2`, `witness_three_class_joint_nonvacuity`) inhabiting Lemma 4.5, Theorem 4.6, and the discrete-to-continuous relaxation gap. |
| Non-Degenerate Input-Dependent Gram Witnesses | `Papers/arxiv_2509_20882/NonDegenerateWitness.lean` | Input-dependent Gram witness on `X = Fin 2`, `M = 3`, `K = 3` (`nondegPX`, `nondegF`, `gramF_nondegF_zero_ne_one`, `nondegXSeq2`, `nondegXSeq2_nonconst`, `nondegAlpha`, `nondegPY`, `nondegPY_zero_ne_one`, `nondegXSeq1`, `nondegPinv0`, `nondegR`, `nondegIncPY`, `nondegIncPY_zero_ne_one`, `witness_nondeg_joint_nonvacuity`) jointly inhabiting strict Theorem B.1 separation (`1 < maxEigenvalue = 2`), Theorem 4.2, Theorem 4.3, and Theorem 4.4. |
| Formalization notes Counterexamples | `Papers/arxiv_2509_20882/ErrataWitness.lean` | Compiling counterexamples on `X = Fin 2`, `M = 2`, `K = 3` (`errataF`, `errataPY`, `errataR`, `errataXSeq`, `errataXSeq3`, `errataXQ`) refuting the printed query-residual sign in Corollaries A.15 and A.17 (`errata_corA15_corA17_counterexample`) and both Appendix A.4 intermediate spectral upper bounds (`main.tex:1028, 1031`, `errata_appA4_inequalities_counterexample`). |
| Top-Level Paper Module | `Papers/arxiv_2509_20882.lean` | Re-exports all ten modules of the formalization. |
