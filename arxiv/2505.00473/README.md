# Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for Parametric Dynamical Systems with Time-Varying Inputs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for Parametric Dynamical Systems with Time-Varying Inputs*
- **Author(s)**: Shuwen Sun, Lihong Feng, Peter Benner
- **Copyright**: Copyright © 2025 Shuwen Sun, Lihong Feng, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00473 (`arXiv:2505.00473v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2505.00473v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes all mathematical definitions, structural properties, loss-function theorems, error measures, and dynamical system models in the preprint (empirical neural-network training runs and numerical benchmark tables are computational experiments and are not formalized as theorems):

1. **Parametric Differential-Algebraic Dynamical Systems (Section 2.1)**:
   - Parametric DAE systems $\frac{d}{dt}(\boldsymbol{E}(\boldsymbol{\mu})\boldsymbol{x}(t, \boldsymbol{\mu})) = F(\boldsymbol{x}(t, \boldsymbol{\mu}), \boldsymbol{\mu}) + \boldsymbol{B}(\boldsymbol{\mu})\boldsymbol{u}(\boldsymbol{\mu}, t)$ with initial state $\boldsymbol{x}(0, \boldsymbol{\mu}) = \boldsymbol{x}_0(\boldsymbol{\mu})$ and output map $\boldsymbol{y}(t, \boldsymbol{\mu}) = \boldsymbol{C}(\boldsymbol{\mu})\boldsymbol{x}(t, \boldsymbol{\mu})$ (`ParametricDAE`, `ParametricDAE.IsSolution`, `ParametricDAE.outputTrajectory`, Eq. (1)).
   - Exact reduction to an explicit ODE system when $\boldsymbol{E}(\boldsymbol{\mu}) = I_N$ (`ParametricDAE.isSolution_iff_ode_of_massMatrix_one`).

2. **Spatio-Temporal Dataset Reshaping and Block-Wise Masked Attention (Sections 3.1–3.2)**:
   - Lossless bijection between multi-output TFT datasets (`TemporalTable`, Eq. (2)) and flattened single-output-column spatio-temporal datasets (`SpatioTemporalTable`, Eq. (3)) via `datasetReshapeEquiv`, preserving all parameters, inputs, and outputs across $n_p n_T n_o$ rows.
   - Masked scaled dot-product self-attention and head-averaged interpretable multi-head attention $\overline{\boldsymbol{A}} = \frac{1}{n_h}\sum_{h=1}^{n_h} \boldsymbol{A}_h$ (`scaledDotProductScores`, `maskedSoftmaxRow`, `maskedAttentionMatrix`, `selfAttentionOutput`, `interpretableMultiHeadAttention`, Eqs. (4)–(5)).
   - Block-wise causal masked spatio-temporal attention $\widetilde{\boldsymbol{A}} \in \mathbb{R}^{(n_t n_o) \times (n_t n_o)}$ (`causalBlockMask`, `blockMaskedAttention`), proving future-block vanishing for $t_i < t_j$ (`blockMaskedAttention_block_eq_zero_of_lt`), strict positivity across all output pairs on present and past blocks $t_j \le t_i$ (`blockMaskedAttention_block_pos_of_le`), row-stochasticity (`sum_row_blockMaskedAttention`), and exact specialization to standard causal attention when $n_o = 1$ (`linearCausalBlockMask_singleOutput_eq`).

3. **Loss Functions and Equivalence at $q = 0.5$ (Section 3.3, Theorem 3.1)**:
   - Pinball quantile loss $\mathcal{Q}(y, \tilde{y}, q)$ (`quantilePinball`, Eq. (8)), piecewise expansion and half-absolute-error identity $\mathcal{Q}(y, \tilde{y}, 0.5) = 0.5 |y - \tilde{y}|$ (`quantilePinball_half_cases`, `quantilePinball_half_eq`, Eq. (9)).
   - Dataset $L_1$-norm MAE loss (`maeDatasetLoss`, Eq. (6)) and dataset quantile loss (`quantileDatasetLoss`, Eq. (7)), together with Theorem 3.1 in both multi-output form $\mathcal{L}_{q=0.5} = \frac{1}{2 n_o} \mathcal{L}_{MAE}$ (`quantileDatasetLoss_half_eq`) and single-output form $\mathcal{L}_{q=0.5} = 0.5\,\mathcal{L}_{MAE}$ for $n_o = 1$ (`quantileDatasetLoss_half_eq_single_output`, Eq. (10)), plus the auxiliary $L_2$-norm comparison bound $\mathcal{L}_{MSE} \le \mathcal{L}_{MAE}$ (`mseDatasetLoss`, `mseDatasetLoss_le_maeDatasetLoss`).

4. **Output Error Measures and Dynamical System Benchmarks (Section 4)**:
   - Mean relative $\mathcal{L}_2$ output prediction error $\epsilon_k$ (`meanRelativeL2Error`, Eq. (11)) with nonnegativity (`meanRelativeL2Error_nonneg`) and zero self-error (`meanRelativeL2Error_self`), alongside the v1 piecewise absolute/relative error indicator (`outputErrorIndicator`).
   - Formal specifications and algebraic properties of the three benchmark dynamical systems: Lorenz-63 (`lorenz63RHS`, `lorenz63DAE`, `lorenz63RHS_origin`, `lorenz63RHS_nontrivial_equilibrium`, Eq. (12)), FitzHugh-Nagumo (`fitzHughNagumoReaction`, `fitzHughNagumoStimulus`, `IsFitzHughNagumoSolution`, `fitzHughNagumoBoundaryOutput`, Eqs. (13)–(14)), and the Ferrocyanide oxidation reaction system (`ferrocyanideVoltageInput`, `butlerVolmerReactionRate`, `butlerVolmerReactionRate_equilibrium_eq_zero`, `IsFerrocyanideSolution`, `ferrocyanideOutput`, Eqs. (15)–(18)).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Parametric dynamical systems) | `Papers/arxiv_2505_00473/DynamicalBenchmarks.lean` | `ParametricDAE`, `ParametricDAE.IsSolution`, `ParametricDAE.outputTrajectory`, `ParametricDAE.isSolution_iff_ode_of_massMatrix_one` |
| Section 3.1 (Data preparation) | `Papers/arxiv_2505_00473/AttentionAndLoss.lean` | `TemporalTable`, `SpatioTemporalTable`, `spatioTemporalRowEquiv`, `reshapeToSpatioTemporal`, `reshapeToTemporal`, `datasetReshapeEquiv` |
| Section 3.2 (Block-wise masked interpretable multi-head attention) | `Papers/arxiv_2505_00473/AttentionAndLoss.lean` | `scaledDotProductScores`, `maskedSoftmaxRow`, `maskedAttentionMatrix`, `selfAttentionOutput`, `interpretableMultiHeadAttention`, `causalBlockMask`, `blockMaskedAttention`, `blockMaskedAttention_block_eq_zero_of_lt`, `blockMaskedAttention_block_pos_of_le`, `sum_row_blockMaskedAttention`, `linearCausalBlockMask_singleOutput_eq` |
| Section 3.3 (Other implementation details, Theorem 3.1) | `Papers/arxiv_2505_00473/AttentionAndLoss.lean` | `posPart`, `quantilePinball`, `quantilePinball_half_cases`, `quantilePinball_half_eq`, `stepL1Error`, `stepL2Error`, `maeDatasetLoss`, `quantileDatasetLoss`, `mseDatasetLoss`, `quantileDatasetLoss_half_eq`, `quantileDatasetLoss_half_eq_single_output`, `mseDatasetLoss_le_maeDatasetLoss` |
| Section 4 (Numerical results & benchmark models) | `Papers/arxiv_2505_00473/DynamicalBenchmarks.lean` | `meanRelativeL2Error`, `outputErrorIndicator`, `lorenz63RHS`, `lorenz63DAE`, `lorenz63RHS_origin`, `lorenz63RHS_nontrivial_equilibrium`, `fitzHughNagumoReaction`, `fitzHughNagumoStimulus`, `IsFitzHughNagumoSolution`, `butlerVolmerReactionRate`, `butlerVolmerReactionRate_equilibrium_eq_zero`, `IsFerrocyanideSolution`, `ferrocyanideOutput` |

## Formalization Notes

- **Manuscript Version Alignment (`v1` to `v2`)**: This formalization targets `arXiv:2505.00473v2` (*Spatially-Enhanced Temporal Fusion Transformer*, SE-TFT), which revised the earlier `v1` preprint (*Interpretable Spatial-Temporal Fusion Transformers*, iSTFT). For backward compatibility with earlier `v1`-era formalization artifacts, `AttentionAndLoss.lean` retains `mseDatasetLoss` and `mseDatasetLoss_le_maeDatasetLoss` (corresponding to the commented-out `eq:mseloss` formula in the `v2` LaTeX source), and `DynamicalBenchmarks.lean` retains `outputErrorIndicator` (the `v1` piecewise absolute/relative error indicator) alongside `meanRelativeL2Error` (the `v2` mean relative $\mathcal{L}_2$ error in Eq. (11)).
- **Modeling and Domain-Guard Choices**:
  - *Factored `SpatioTemporalTable` representation (Section 3.1, Eqs. (2)–(3))*: `SpatioTemporalTable` stores `timeGrid`, `params`, and `inputs` once in factored form alongside the flattened scalar output column `scalarOutput : Fin (np * nT * no) → ℝ`, rather than duplicating `(time, inputs, params)` entries across `no` rows explicitly; this is canonically equivalent to the $(n_p n_T n_o) \times (4 + n_I + p)$ duplicated-row table in Eq. (3) under the duplication invariant (`datasetReshapeEquiv`).
  - *Non-zero head count guard in multi-head attention (Section 3.2, Eq. (5))*: `blockMaskedAttention_block_pos_of_le` and `sum_row_blockMaskedAttention` include the explicit non-degeneracy hypothesis `0 < nh` so the head-averaging factor $1 / n_h$ in Eq. (5) is non-zero.
  - *Domain-restricted PDE/ODE derivatives (Section 4.2–4.3, Eqs. (13)–(18))*: `IsFitzHughNagumoSolution` and `IsFerrocyanideSolution` express all spatial and temporal derivatives using `HasDerivWithinAt` on the respective PDE/ODE domains (`[0, 1]`, `[0, 5]`, `[0, ∞)`, and `(0, ∞)`) rather than unconstrained two-sided `deriv`.
- **Source Discrepancies**:
  - *Theorem 3.1 / Eq. (10) multi-output normalization factor (Section 3.3, Eqs. (6), (7), (10))*: In the source preprint (`SETFT_KI.tex`), Eq. (6) defines $\mathcal{L}_{MAE}$ with denominator $n_\Omega n_{p_{\mathrm{train}}} n_\tau$, whereas Eq. (7) defines $\mathcal{L}_q$ with denominator $n_\Omega n_{p_{\mathrm{train}}} n_\tau n_o$ (having prefaced Eq. (7) with "(for $n_o = 1$)"). Carrying $n_o$ through the sum over $j = 1, \dots, n_o$ gives $\mathcal{L}_{q=0.5} = \frac{1}{2 n_o} \mathcal{L}_{MAE}$ (`quantileDatasetLoss_half_eq`), so the factor $0.5$ in Theorem 3.1 / Eq. (10) holds strictly for $n_o = 1$ (`quantileDatasetLoss_half_eq_single_output`) and drops the factor $1 / n_o$ when $n_o > 1$ (since $n_o$ is fixed for a given model, $\mathcal{L}_{q=0.5}$ and $\mathcal{L}_{MAE}$ remain positive scalar multiples of each other whenever $n_o > 0$).
