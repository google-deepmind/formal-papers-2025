# Abstain Mask Retain Core (`arXiv:2510.19980v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical operators, Information Bottleneck optimization framework,
Adaptive Masking Loss (AML), Embedding-Similarity Penalty (ESP), joint training objective, and
representation-compression analysis from `arXiv:2510.19980v1`.

## Formalization Notes

The notes below record a mathematical statement discrepancy encountered while formalizing the compiled
LaTeX source of Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren, Shu Yang, and
Takahiro Yabe, *Abstain Mask Retain Core: Time Series Prediction by Adaptive Masking Loss with
Representation Consistency* (`arXiv:2510.19980v1`, `neurips_2025.tex`).

---

### 1. Mutual Information Comparison Under Prefix Masking in Section 4.1 (Item 3)

- **Compiled source location (`arXiv:2510.19980v1`)**: Section 4.1 (*Adaptive Masking Loss
  (AML)*, *Implementation*, Item 3: *Optimal Representation Selection*),
  `neurips_2025.tex`, lines 393–396.
- **Note**: In Step 3 of the AML procedure, given an input sequence $X_t^{(L)} \in
  \mathbb{R}^{L \times D}$, a prefix-masked variant $\widetilde{X}_{t,s}^{(L)} =
  \mathcal{M}_{k_s}(X_t^{(L)})$, an encoder $p_\theta$, unmasked representation $Z =
  p_\theta(X_t^{(L)})$, and masked representation $\widetilde{Z}_s =
  p_\theta(\widetilde{X}_{t,s}^{(L)})$, the text states:
  > If $\exists \ell_s < \ell$, the corresponding representation $\widetilde{Z}_s =
  > p_\theta(\widetilde{X}_{t,s}^{(L)})$ satisfies $I(X_t^{(L)}, \widetilde{Z}_s) \le
  > I(X_t^{(L)}, Z)$, where $Z = p_\theta(X_t^{(L)})$ is the original representation.

  In general, strict prediction loss reduction ($\ell_s < \ell$, whether samplewise or in
  expectation) does not imply $I(X_t^{(L)}; \widetilde{Z}_s) \le I(X_t^{(L)}; Z)$ for an arbitrary
  deterministic encoder $p_\theta$. Because $\mathcal{M}_{k_s}$ projects onto the subspace where the
  first $k_s$ timesteps vanish, $p_\theta$ can collapse distinctions among unmasked inputs while
  remaining injective on the masked subspace, yielding $I(X_t^{(L)}; \widetilde{Z}_s) >
  I(X_t^{(L)}; Z)$ even when $\widetilde{X}_{t,s}^{(L)}$ achieves strictly lower MSE than
  $X_t^{(L)}$.
- **Lean counterexample**: `Papers.arxiv_2510_19980.InformationTheory.erratum_aml_step3_counterexample`
  (and component theorems
  `Papers.arxiv_2510_19980.InformationTheory.counterexample_sampleMSE_masked_lt_at_true_true`,
  `Papers.arxiv_2510_19980.InformationTheory.counterexample_expectedMaskedSqError_lt`, and
  `Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_counterexample_unmasked_lt_masked`) in
  `Papers/arxiv_2510_19980/Errata.lean` (alongside
  `Papers.arxiv_2510_19980.InformationTheory.exists_encoder_prefixMask_mutualInfo_gt` in
  `Papers/arxiv_2510_19980/InformationBottleneck.lean`). Specifically, on $\Omega = \mathrm{Bool}
  \times \mathrm{Bool}$ with uniform probability measure $P$, input $X(a, b) = \begin{pmatrix}
  \mathbf{1}_a \\ \mathbf{1}_b \end{pmatrix} \in \mathbb{R}^{2 \times 1}$, target $Y(a, b) =
  (\mathbf{1}_b) \in \mathbb{R}^{1 \times 1}$, continuous piecewise-linear (ReLU) encoder
  $p_\theta(M) = \max(0, M_{1,0} - 2|M_{0,0}|)$, linear head $g(z) = (z)$, and prefix mask
  $k = 1$:
  - at $(a, b) = (\mathrm{true}, \mathrm{true})$, samplewise MSE drops from $1$ to $0$, and
    population expected squared error drops from $1/4$ to $0$;
  - yet $I(X; Z) = -\frac{1}{4}\log\frac{1}{4} - \frac{3}{4}\log\frac{3}{4} < \log 2 =
    I(X; \widetilde{Z}_1)$ (since $2^4 = 16 < 27 = 3^3$).
- **Amended statements**:
  1. Unconditionally by the Data Processing Inequality, for any measurable encoder $p_\theta$ and
     mask length $k$, the masked representation $\widetilde{Z} = p_\theta(\mathcal{M}_k(X))$
     satisfies both $I(X; \widetilde{Z}) \le I(X; \mathcal{M}_k(X)) \le I(X; X)$
     (`Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_comp_prefixMask_le_prefixMask`,
     `Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_prefixMask_le_self`) and
     $I(X; \widetilde{Z}) \le I(\mathcal{M}_k(X); \widetilde{Z})$
     (`Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_comp_prefixMask_le_masked_input`).
  2. When $p_\theta \circ \mathcal{M}_k$ factors measurably through $p_\theta$ ($p_\theta \circ
     \mathcal{M}_k = h \circ p_\theta$, i.e., $X \to Z \to \widetilde{Z}$ is a Markov chain) or when
     $p_\theta$ admits a measurable left inverse ($g \circ p_\theta = \mathrm{id}$), the inequality
     $I(X; \widetilde{Z}) \le I(X; Z)$ holds
     (`Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_comp_prefixMask_le_of_factor` and
     `Papers.arxiv_2510_19980.InformationTheory.mutualInfoRV_comp_prefixMask_le_of_leftInverse` in
     `Papers/arxiv_2510_19980/InformationBottleneck.lean`).

## Source & Attribution

- **Title**: *Abstain Mask Retain Core: Time Series Prediction by Adaptive Masking Loss with
  Representation Consistency*
- **Authors / Creators**: Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren, Shu
  Yang, and Takahiro Yabe
- **Source**: https://arxiv.org/abs/2510.19980 (`arXiv:2510.19980v1`, submitted 2025-10-22,
  updated 2025-10-24)
- **Copyright**: Copyright © 2025 Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren,
  Shu Yang, and Takahiro Yabe (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the source work is provided
  "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2510_19980/*.lean`,
  together with `README.md`, constitute an AI-generated formalization adapted from the source
  preprint, translating its mathematical formulations and derivations into machine-checked Lean 4
  definitions and theorems (including the statement discrepancy analysis and repaired
  mutual-information bounds documented in `## Formalization Notes`).
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors or their affiliated institutions.

## Scope

All formalized definitions and theorems compile in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorems, and
zero open-conjecture hypotheses.

- **Formalized mathematical scope**:
  - **Section 3 & Section 3.1 (*Input Truncation Optimization*)**: causal historical and future
    window slicing on multivariate time series $\mathbf{X} \in \mathbb{R}^{T \times D}$, prefix
    masking operator $\mathcal{M}_k$ (Equation (1)), Hilbert-space self-adjoint orthogonal
    projection geometry in the Frobenius inner product, norm contraction and antitonicity in $k$,
    retained-row cardinality $L - \min(k, L)$ (including $L = 48, k = 5 \implies L' = 43$),
    samplewise MSE and MAE with the Cauchy–Schwarz bound $\mathrm{MAE}^2 \le \mathrm{MSE}$, existence
    and characterization of optimal mask length $k^* \in \{1, \dots, L\}$ (Equation (2)), and
    error-reduction percentage `Ratio` (Tables 1 and 4).
  - **Section 3.2 (*Representation Similarity Paradox*), Section 4.2 (*Embedding Similarity
    Penalty*), & Appendix C.1 (Algorithm 1)**: min-max feature normalization to $[0, 1]$ (guarded
    explicitly to $0$ on constant feature vectors), normalized pairwise squared Frobenius distances
    $\Delta^E_{ij}$ and $\Delta^O_{ij}$ (Equation (11)) with exact batch dispersion variance
    identity and left/right orthogonal group invariance, ReLU pairwise consistency penalty $P_{ij} =
    |\Delta^E_{ij} - \Delta^O_{ij}|$ (Equation (12)), Embedding-Similarity Penalty
    $\mathcal{L}_{\mathrm{ESP}}$ (Equation (13)), exact equivalence with Algorithm 1 (`alg:esp`)
    and strict upper-triangular reduction, representation-collapse lower bounds, zero-loss isometry
    equivalence, and concrete collapse versus aligned witnesses.
  - **Section 3.3 (*Information Bottleneck Constraints on Redundancy*)**: measure-theoretic mutual
    information (Equation (3)), capacity-constrained IB feasible set (Equation (4)) and Lagrangian
    objective $R_{\mathrm{IB}}(\theta) = I(Z_\theta; Y) - \beta\, I(X; Z_\theta)$ (Equation (5)),
    Everett / Lagrangian sufficiency theorem, weak duality, and data-processing bounds for
    encoders and prefix masking.
  - **Section 4.1 (*Adaptive Masking Loss*), Figure 3 (`fig/aml.pdf`), Table 8, & Appendix A
    (Limitations 1 and 3)**: discrete uniform distribution $d(k) = \mathrm{Uniform}\{1, \dots, L\}$
    and $m$-fold i.i.d. product sampling law (`uniformMaskMeasure`, `iidMaskSamplingMeasure`) with
    coordinate marginals, mutual independence, almost-sure support in $\{1, \dots, L\}^m$, and
    exact hitting probability $1 - (1 - 1/L)^m$ for exhaustive optima; stochastic mask variant
    sampling (Equation (6)), loss evaluation (Equations (7)–(8)), optimal variant selection $s^* =
    \arg\max_s (\ell - \ell_s)$ (Equation (9)) and its equivalence with loss minimization,
    exhaustive-search lower bound and sample-count monotonicity, adaptive weight $\beta = \max(0,
    (\ell - \ell_{s^*}) / \ell)$ (Equation (10), guarded explicitly to $0$ for $\ell \le 0$) and
    Limitation 1 deactivation, single-layer $\mathcal{L}_{\mathrm{AML}}$, Figure 3 three-stage
    (`Embedding → Backbone → Predictor`) and general $M$-stage AML losses, active and deactivated
    witnesses, plus the repaired mutual-information bounds and compiling counterexample for Step 3.
  - **Section 4.3 (*Overall Training Objective*), Section 5.1, & Section 5.3 (*Ablation Study*)**:
    joint objective $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{\mathrm{pred}} +
    \lambda_{\mathrm{AML}}\mathcal{L}_{\mathrm{AML}} + \lambda_{\mathrm{ESP}}\mathcal{L}_{\mathrm{ESP}}$
    (Equation (14)), default weights $\lambda_{\mathrm{AML}} = \lambda_{\mathrm{ESP}} = 1$,
    ablation specializations (baseline, AML-only, ESP-only, joint synergy decomposition), joint
    Limitation 1 deactivation, global zero-loss optimality characterization, and an end-to-end
    synthesis witness on `Optimization.ThreeStageForecaster`.
- **Empirical benchmarks outside formal scope**: Experimental PyTorch/Adam training runs across
  the ETT, Solar-Energy, Electricity, Weather, Illness, and ExchangeRate datasets, 2D t-SNE
  scatter plots (Figure 2), and empirical MSE/MAE tables (Tables 1–11 in Sections 5.2–5.3 and
  Appendices D–E) are numerical experiments rather than formal mathematical theorems.

## Section-to-Module Mapping

All declarations below reside under the `Papers.arxiv_2510_19980` namespace.

| Paper Section (`arXiv:2510.19980v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3, Section 3.1 (Eqs. 1–2, Table 1), Section 5.1, Table 4 | `Papers/arxiv_2510_19980/PrefixMasking.lean` | `Optimization.historyWindow`, `Optimization.futureWindow`, `Optimization.prefixMask`, `Optimization.prefixMaskLinearMap`, `Optimization.retainedRowFinset`, `Optimization.card_retainedRowFinset_48_5`, `Optimization.frobenius_norm_sq_eq_prefixMask_add`, `Optimization.sampleMSE`, `Optimization.sampleMAE`, `Optimization.expectedMaskedSqErrorENNReal`, `Optimization.exists_optimalMaskLen_expectedENNReal`, `Optimization.exists_optimalMaskLen_expected`, `Optimization.minMaskedError`, `Optimization.maskReductionRatio` |
| Section 3.3 (Eqs. 3–5), Section 4.1 Step 3 (amended bounds) | `Papers/arxiv_2510_19980/InformationBottleneck.lean` | `InformationTheory.mutualInfoReal`, `InformationTheory.ibFeasibleSet`, `InformationTheory.ibLagrangian`, `InformationTheory.isMaxOn_ibFeasibleSet_of_isMaxOn_ibLagrangian`, `InformationTheory.ib_weak_duality`, `InformationTheory.mutualInfoRV_prefixMask_anti`, `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_factor`, `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_leftInverse`, `InformationTheory.exists_ib_prefixMask_witness` |
| Section 4.1 Step 3 counterexample | `Papers/arxiv_2510_19980/Errata.lean` | `InformationTheory.counterexampleInput`, `InformationTheory.counterexampleEncoder`, `InformationTheory.continuous_counterexampleEncoder`, `InformationTheory.counterexample_sampleMSE_masked_lt_at_true_true`, `InformationTheory.counterexample_expectedMaskedSqError_lt`, `InformationTheory.mutualInfoRV_counterexample_unmasked_lt_masked`, `InformationTheory.erratum_aml_step3_counterexample` |
| Section 4.1 (Eqs. 6–10), Fig. 3 (`fig/aml.pdf`), Table 8, Appendix A Lims. 1 & 3 | `Papers/arxiv_2510_19980/AdaptiveMaskingLoss.lean` | `Optimization.uniformMaskMeasure`, `Optimization.iidMaskSamplingMeasure`, `Optimization.iidMaskSamplingMeasure_exists_hit_real`, `Optimization.iidMaskSamplingMeasure_optimal_hit_pos`, `Optimization.maskedVariant`, `Optimization.exists_optimalMaskVariant`, `Optimization.optimalMaskVariant`, `Optimization.minSampledLoss`, `Optimization.maxLossGain`, `Optimization.minMaskedError_le_minSampledLoss`, `Optimization.minSampledLoss_antitone_extend`, `Optimization.amlWeight`, `Optimization.amlLoss`, `Optimization.ThreeStageForecaster`, `Optimization.threeStageAmlLoss`, `Optimization.multiLayerAmlLoss`, `Optimization.exists_threeStageAmlLoss_witness` |
| Section 3.2, Section 4.2 (Eqs. 11–13), Appendix C.1 (Algorithm 1) | `Papers/arxiv_2510_19980/EmbeddingSimilarity.lean` | `Optimization.minMaxNormalize`, `Optimization.normSqFrobPairDist`, `Optimization.sum_normSqFrobPairDist_eq_sum_sub_mean`, `Optimization.normSqFrobPairDist_orthogonal_invariant`, `Optimization.pairwiseConsistencyPenalty`, `Optimization.espLoss`, `Optimization.algEspLoss`, `Optimization.espLoss_eq_algEspLoss`, `Optimization.espLoss_pos_of_collapse`, `Optimization.eq_iff_of_espLoss_eq_zero`, `Optimization.exists_espLoss_collapse_vs_aligned_witness` |
| Section 4.3 (Eq. 14), Section 5.1, Section 5.3, Appendix A Lim. 1 | `Papers/arxiv_2510_19980/TotalObjective.lean` | `Optimization.amrcTotalLoss`, `Optimization.batchPredMSE`, `Optimization.optimalSampledMaskLen`, `Optimization.batchThreeStageAmlLoss`, `Optimization.batchThreeStageAmrcTotalLoss`, `Optimization.amrcTotalLoss_synergy_decomp`, `Optimization.batchThreeStageAmrcTotalLoss_deactivated_aml`, `Optimization.batchThreeStageAmrcTotalLoss_eq_zero_iff`, `Optimization.batchThreeStageAmrcTotalLoss_sampled_eq_zero_iff`, `Optimization.exists_endToEnd_amrc_witness` |
