# Identifying and Understanding Cross-Class Features in Adversarial Training (`arXiv:2506.05032v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial Training"* (`arXiv:2506.05032v1`), inside `namespace Papers.arxiv_2506_05032`.

## Formalization Notes

Notes on statement discrepancies and misprints in the compiled LaTeX source of Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial Training"* (`arXiv:2506.05032v1`). Each item includes a compiling Lean witness on the paper's actual distributions and linear models in `Papers/arxiv_2506_05032/Errata.lean`.

### 1. Missing upper bound hypothesis in Theorem 3

- **Source location**: `4_Theoretical.tex`, lines 83–87 (Theorem 3); `proof.tex`, lines 261–283 (`arXiv:2506.05032v1`).
- **Note**: Theorem 3 asserts that under the standing assumptions ($\mu, \sigma > 0$, $\sigma < \sqrt{\pi}\,\mu$, $\lambda > 0$, $0 < \beta < 1/3$), the critical threshold $\epsilon_1 = \frac{1}{2}\!\left(\frac{\mu}{1-\beta} - \frac{\sigma}{\sqrt{\pi}}\right)$ satisfies $\epsilon_1 \in (0, \mu / 2)$ and that the label-smoothed minimizer collapses to $w_2^{\mathrm{LS}}(\epsilon) = 0$ on $(\epsilon_1, \mu / 2)$. While $\epsilon_1 > \epsilon_0 > 0$ always holds, $\epsilon_1 < \mu / 2$ holds if and only if
  $$\frac{\beta\mu}{1 - \beta} < \frac{\sigma}{\sqrt{\pi}}.$$
  When $\frac{\beta\mu}{1 - \beta} \ge \frac{\sigma}{\sqrt{\pi}}$, one instead has $\epsilon_1 \ge \mu / 2$, so $w_2^{\mathrm{LS}}(\epsilon) > 0$ throughout $(0, \mu / 2)$ and no nonempty interval $(\epsilon_1, \mu / 2)$ exists where $w_2^{\mathrm{LS}}(\epsilon) = 0$.
- **Lean witness**: `Papers.arxiv_2506_05032.erratum1_lsThreshold_counterexample` (`Papers/arxiv_2506_05032/Errata.lean`) verifies at $(\mu, \sigma, \lambda, \beta) = (4, \sqrt{\pi}, 1, 1/4)$ that every standing assumption holds, yet `lsThreshold 4 (√π) (1/4) = 13/6 > 2 = μ/2`, `0 < lsOptW2 4 (√π) (1/4) 1 ε` for every $\epsilon \in (0, 2)$, and no $\epsilon_1 \in (0, 2)$ can yield $w_2 = 0$ on $(\epsilon_1, 2)$.
- **Amended formalization**: `Papers.arxiv_2506_05032.lsThreshold_lt_half_iff`, unconditional threshold characterizations `lsOptW2_pos_iff` / `lsOptW2_eq_zero_iff`, and `Papers.arxiv_2506_05032.ls_threshold_theorem` (`Papers/arxiv_2506_05032/AccuracyAndSmoothing.lean`).

### 2. Coordinate-difference variance in the proof of Theorem 2

- **Source location**: `proof.tex`, lines 240–241 (`arXiv:2506.05032v1`).
- **Note**: In the proof of Theorem 2, the coordinate differences under the adversarial distribution $\hat{\mathcal{D}}_1$ are written as
  $$\hat{x}_{E,1} - \hat{x}_{E,2} \sim \mathcal{N}(\mu - 2\epsilon,\, 2\sigma^2), \qquad \hat{x}_{C,2} - \hat{x}_{C,1} \sim \mathcal{N}(\mu - 2\epsilon,\, 2\sigma^2).$$
  Under $\hat{\mathcal{D}}_1$, however, the inactive coordinates $\hat{x}_{E,2}$ and $\hat{x}_{C,1}$ are point masses at $\epsilon$ (variance $0$), whereas only $\hat{x}_{E,1}$ and $\hat{x}_{C,2}$ have variance $\sigma^2$. Consequently, both differences follow $\mathcal{N}(\mu - 2\epsilon,\, \sigma^2)$ rather than $\mathcal{N}(\mu - 2\epsilon,\, 2\sigma^2)$. The conclusion of Theorem 2 itself remains true, as the underlying Gaussian tail monotonicity (`gaussian_add_smul_pos_strictMonoOn`) holds for any positive variance $\sigma_1^2 > 0$.
- **Lean witness**: `Papers.arxiv_2506_05032.erratum2_advDist_diff_variance_ne_two_sigma_sq` (`Papers/arxiv_2506_05032/Errata.lean`) proves under `advDist μ ⟨σ^2, _⟩ ε y` (for every $\sigma > 0$ and $y' \ne y$) that both coordinate differences have law `gaussianReal (μ - 2 * ε) ⟨σ ^ 2, _⟩` and cannot have law `gaussianReal (μ - 2 * ε) ⟨2 * σ ^ 2, _⟩`.

### 3. Outer perturbation-max nesting and sign misprint in label-smoothed risk

- **Source location**: `4_Theoretical.tex`, lines 71 and 76 (Equations (9)–(10)); `proof.tex`, lines 257 and 270 (`arXiv:2506.05032v1`).
- **Discrepancies**:
  1. Equation (9) in `4_Theoretical.tex` places an outer $\max_{\|\delta\|_p \le \epsilon}$ around $\ell_{\mathrm{LS}}(w; x+\delta)$, while Eq. (10) inside $\ell_{\mathrm{LS}}$ already contains an inner $\max_{\|\delta\|_\infty \le \epsilon}$ and leaves $\delta$ free in $-\frac{\beta}{2}\sum_{j \ne i} f_{\boldsymbol{w}}(x+\delta)_j$; `proof.tex` line 257 (Eq. (38)) omits the outer max while keeping the free $\delta$. In `proof.tex` line 269, the expectation of $-\frac{\beta}{2}\sum_{j \ne i} f_{\boldsymbol{w}}(x+\delta)_j$ evaluates to $-\beta(\epsilon w_1 + \mu w_2)$, which corresponds to evaluating the second term at the inner-max worst-case perturbation $\delta^*(i)$ rather than taking an outer supremum over $\|\delta\|_\infty \le \epsilon$ (which would flip the sign of $\delta$ on class-$j$ coordinates and strictly increase the loss).
  2. In `proof.tex` line 270, combining $(1-\beta)(-\mu + 2\epsilon)w_1 - \beta \epsilon w_1$ omits the leading minus sign on $(1-\beta)\mu$, printing $[(1-\beta)\mu + (2-3\beta)\epsilon]w_1$ instead of $[-(1-\beta)\mu + (2-3\beta)\epsilon]w_1$.
- **Lean witnesses**:
  - `Papers.arxiv_2506_05032.erratum3_ls_nested_max_strict_lt` (`Papers/arxiv_2506_05032/Errata.lean`) evaluates at $w_1 = 1, w_2 = 0, \beta = 1/6, \epsilon = 1/2, i = 0, x = 0$, proving `lsSampleLoss (1/6) 1 0 (1/2) 0 0 = 3/4` is strictly smaller than both a coupled outer perturbation $\delta_{\mathrm{coupled}} \in \overline{B}_\infty(0, 1/2)$ (value $5/6$) and an independent perturbation $\delta_{\mathrm{indep}} \in \overline{B}_\infty(0, 1/2)$ (value $11/12$).
  - `Papers.arxiv_2506_05032.erratum3_ls_w1_coeff_sign_counterexample` (`Papers/arxiv_2506_05032/Errata.lean`) checks at $(\mu, \sigma, \lambda, \beta, \epsilon) = (2, \sqrt{\pi}, 1, 1/6, 1/4)$ that `lsRisk` at $(1, 0)$ equals $-19/24$ rather than $61/24$, and that the printed sign gives unconstrained/nonnegative minimizer $w_1 = 0$ whereas the true minimizer has `lsOptW1 2 (1/6) 1 (1/4) = 31/24 > 0`.
- **Amended formalization**: `Papers.arxiv_2506_05032.lsSampleLoss`, `Papers.arxiv_2506_05032.lsRisk_eq`, and `Papers.arxiv_2506_05032.lsOptW1` (`Papers/arxiv_2506_05032/SyntheticRisks.lean` and `Papers/arxiv_2506_05032/AccuracyAndSmoothing.lean`).

## Source & Attribution

- **Title**: *Identifying and Understanding Cross-Class Features in Adversarial Training*
- **Author(s)**: Zeming Wei, Yiwen Guo, Yisen Wang
- **Copyright**: Copyright © 2025 Zeming Wei, Yiwen Guo, Yisen Wang (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2506.05032> (`arXiv:2506.05032v1`, `cs.LG`, submitted `2025-06-05`; latest version `v1`; no DOI assigned).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2506_05032.lean`, the modules under `Papers/arxiv_2506_05032/`, and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with one repaired theorem hypothesis and documented notation discrepancies noted in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All compiled mathematical definitions, adversarial training and PGD projection formulas (`Section 2.1`), softmax cross-entropy and knowledge-distillation KL loss (`Section 2.3`), feature attribution vectors, correlation matrices, `CAS` (`Section 3.1`, `Algorithm 1`), instance-wise `I-CAS` vs all-pairs averaging (`Section 5.3`), the $6$-dimensional and $6K$-dimensional ternary Gaussian models (`Section 4.1`, `Appendix E.1`), Lemmas 1–3, Theorems 1–3, Corollary 1, constructive metric benchmarks, a joint intended-domain witness, and compiling counterexamples for source discrepancies (`## Formalization Notes`).
- **Experimental scope**: Neural-network training experiments on CIFAR-10, CIFAR-100, and Tiny-ImageNet, empirical plots, and Grad-CAM saliency maps (`Sections 3.2–3.3`, `5.1–5.2`, `5.4`, `Appendices B–D`) are experimental figures/tables rather than mathematical theorems and are not executed as empirical runs in Lean.
- **Theorem 3 repair**: Theorem 3 requires $\beta \mu / (1 - \beta) < \sigma / \sqrt{\pi}$ for $\epsilon_1 < \mu / 2$; we prove both the unconditional threshold characterization (`lsOptW2_pos_iff`, `lsOptW2_eq_zero_iff`) and the amended theorem (`ls_threshold_theorem`), along with a concrete counterexample in `Errata.lean`.

## Section-to-Module Mapping

| Source Location | Content | Lean Module / Key Declarations |
|:--- |:--- |:--- |
| `2_Related.tex` (Section 2.1, Eqs. (1)–(2)) | Standard & min-max AT loss, $\ell_\infty$ projection, PGD ascent step | `AdversarialObjectives.lean`: `empiricalStandardObjective`, `worstCaseSampleLoss`, `empiricalATObjective`, `linftyBallProj`, `dist_linftyBallProj_le`, `pgdStep` |
| `2_Related.tex` (Section 2.3, Eq. (3)) | Softmax cross-entropy, temperature-scaled KL divergence, KD-AT loss | `AdversarialObjectives.lean`: `crossEntropyLogits`, `softmaxMeasure`, `klDiv_softmaxMeasure_eq`, `kdATLoss` |
| `3_Preliminaries.tex` (Section 3.1), `Appendix.tex` (Algorithm 1) | Linear head $W g(x)$, attribution vectors $A_i(x)$, cosine correlation matrix $C$, `CAS` | `FeatureAttribution.lean`: `linearClassifier`, `attributionVec`, `sum_attributionVec_eq_logit`, `classMeanAttribution`, `cosineSim`, `featureAttrCorrMatrix`, `cas` |
| `5_Further.tex` (§5.3) | Instance-wise max correlation matrix, all-pairs baseline, `I-CAS` | `FeatureAttribution.lean`: `instanceWiseCorrMatrix`, `allPairsCorrMatrix`, `allPairsCorrMatrix_le_instanceWiseCorrMatrix`, `iCas`, `cas_allPairsCorrMatrix_le_iCas` |
| `4_Theoretical.tex` (§4.1), `Appendix.tex` (§E.1), `proof.tex` (§E.1–E.2) | $6$-dim ternary Gaussian data $\mathcal{D}_i$, symmetric linear logits, binary shared-feature cancellation, worst-case $\delta^*(i)$, adversarial law $\hat{\mathcal{D}}_i$ | `SyntheticModel.lean`: `FeatureIdx`, `Sample`, `logit`, `symmetricWeights`, `linearClassifier_symmetricWeights`, `binarySharedLogit_sub_eq`, `classDist`, `worstCasePerturb`, `advDist`, `advDist_eq_map_add_worstCasePerturb` |
| `4_Theoretical.tex` (§4.2), `proof.tex` (Lemmas 1–2, Eqs. (28) and (38)) | Lemmas 1–2, closed-form `robustRisk` and `lsRisk` | `SyntheticRisks.lean`: `expected_max_two_stdGaussian`, `isGreatest_marginMax_image`, `advMarginMax_eq`, `robustRisk_eq_std`, `lsSampleLoss`, `lsRisk_eq_std` |
| `4_Theoretical.tex` (Theorem 1), `proof.tex` (§E.2) | Constrained quadratic optimality & Theorem 1 threshold collapse | `RobustThreshold.lean`: `robustThreshold`, `robustOptW1`, `robustOptW2`, `isMinOn_robustRisk_iff`, `existsUnique_isMinOn_robustRisk`, `train_robust_threshold` |
| `4_Theoretical.tex` (Theorems 2–3, Corollary 1), `proof.tex` (§E.3–E.4) | Lemma 3 & Theorem 2 accuracy monotonicity, amended Theorem 3 & Corollary 1 | `AccuracyAndSmoothing.lean`: `gaussian_add_smul_pos_strictMonoOn`, `robustCorrect_event_eq`, `robust_acc_strictMonoOn`, `lsThreshold`, `isMinOn_lsRisk_iff`, `ls_threshold_theorem`, `ls_preserves_cross_class_weight_isMinOn` |
| `Appendix.tex` (Appendix E.1) | $6K$-dimensional extension ($K \ge 1$), Euclidean-norm risk, Cauchy–Schwarz optimality, ray/uniform accuracy monotonicity | `HigherDimModel.lean` & `HigherDimTheorems.lean`: `HDFeatureIdx`, `HDSample`, `hdLogit`, `hdClassDist`, `hdAdvDist`, `hdRobustRisk_eq_std`, `hdThreshold`, `isMinOn_hdRobustRisk_iff`, `hd_train_robust_threshold`, `hd_robust_acc_ray_strictMonoOn`, `hd_robust_acc_uniform_strictMonoOn` |
| Joint witnesses & formalization notes | Metric sanity checks, intended-domain non-vacuity at $(2,\sqrt{\pi},1,1/6,2)$, formalization notes counterexamples | `Witnesses.lean` & `Errata.lean`: `cas_orthogonal_classifier_eq_zero`, `cas_shared_classifier_eq_two`, `iCas_vs_allPairs_cancellation`, `intendedDomain_nonVacuity_witness`, `erratum1_lsThreshold_counterexample`, `erratum2_advDist_diff_variance_ne_two_sigma_sq`, `erratum3_*` |

## Verification

- Umbrella build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Axioms: `lake exe axioms --module Papers.arxiv_2506_05032`
