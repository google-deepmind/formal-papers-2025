# Online Reinforcement Learning via Sparse Gaussian Mixture Model Q-Functions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, proposition,
variational identities, Riemannian geometry and gradient structure, algorithmic update schemes,
and analytical benchmark parameter comparisons of:

- **Authors**: Minh Vu, Konstantinos Slavakis
- **Title**: *Online Reinforcement Learning via Sparse Gaussian Mixture Model Q-Functions*
- **Version**: `arXiv:2509.14585v3`

## Source & Attribution

- **Title**: *Online reinforcement learning via sparse Gaussian mixture model Q-functions*
- **Author(s)**: Minh Vu, Konstantinos Slavakis
- **Copyright**: Copyright © 2026 Minh Vu, Konstantinos Slavakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14585 (`arXiv:2509.14585v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, and theorems in this formalization are verified by the Lean 4
kernel under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms:

- **Section II.A (Bellman Mappings & Fixed Points)**: Continuous Borel Euclidean state spaces
  $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$ (`StateVec Ds`), finite discrete action spaces
  $\mathfrak{A}$ of cardinality $N_a = |\mathfrak{A}|$, deterministic policies
  $\mu \colon \mathfrak{S} \to \mathfrak{A}$, the Banach space $\mathcal{B}$ of bounded measurable
  Q-functions (`MeasureTheory.BoundedMeasurableFun (S × A)`), conditional expectation
  $\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[\cdot]$ with respect to a Markov
  transition kernel, the policy Bellman mapping $\mathcal{T}_\mu^\diamond$ (Equation (1)) and
  greedy Bellman mapping $\mathcal{T}^\diamond$, proofs that both operators are strict
  $\alpha$-contractions with singleton fixed-point sets
  $\mathrm{Fix}\,\mathcal{T}_\mu^\diamond = \{Q_\mu^\diamond\}$ and
  $\mathrm{Fix}\,\mathcal{T}^\diamond = \{Q^\diamond\}$ for $\alpha \in [0, 1)$, and a
  continuous-state non-vacuity witness on $\mathbb{R}^2 \times \mathrm{Fin}\,2$.
- **Section II.B (Sparse GMM Q-Functions, Universal Approximation & Hadamard Sparsity)**:
  Unnormalized multivariate Gaussian components
  $\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}_k, \boldsymbol{C}_k) =
  \exp\bigl[-(\boldsymbol{s} - \boldsymbol{m}_k)^{\intercal} \boldsymbol{C}_k^{-1}
  (\boldsymbol{s} - \boldsymbol{m}_k)\bigr]$ over symmetric positive definite covariance matrices
  $\boldsymbol{C}_k \in \mathbb{S}_{++}^{D_s}$ (`Matrix.posDefOpens (Fin Ds) ℝ`), the
  Hadamard-overparametrized functional class $\mathcal{Q}_K$ (Equation (2)) with effective weights
  $\boldsymbol{\Xi} = \bigodot_{j=1}^J \boldsymbol{\Upsilon}_j$ bridged to `Matrix.hadamard`,
  unconditional $L^2(\mathfrak{S} \times \mathfrak{A})$ integrability of every
  $Q \in \mathcal{Q}_K$, the full proof of Proposition 1 establishing that
  $\bigcup_{K=1}^\infty \mathcal{Q}_K$ is dense in $L^2(\mathfrak{S} \times \mathfrak{A})$ on
  both ambient-restricted and subtype state-action measures, the exact AM-GM variational
  equivalence $\inf\{\sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2 \mid
  \bigodot_{j=1}^J \boldsymbol{\Upsilon}_j = \boldsymbol{\Xi}\} =
  J \|\boldsymbol{\Xi}\|_{2/J}^{2/J}$, the parameter space $\mathfrak{M}_K$ and tangent space
  $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ (`selfAdjoint` symmetric matrices), the empirical and
  Hadamard-regularized TD losses $L_\mu$ and $\mathscr{L}_\mu$ (Equations (3a)–(3b)), invariance
  of $L_\mu$ under unobserved action columns, full joint $C^\infty$ smoothness of
  $\mathscr{L}_\mu$ in all parameters $(\boldsymbol{\Upsilon}, \boldsymbol{M}, \boldsymbol{C})$
  contrasted with the non-differentiability of $|x|^p$ at $x = 0$ for $0 < p \le 1$, and exact
  invariance of $Q_{\boldsymbol{\Omega}}$ under pruning of zero-weight components/Gaussians.
- **Section III (Riemannian Geometry, Gradients & Online Approximate Policy Iteration)**: Exact
  tangent-space dimension $\dim_{\mathbb{R}} T_{\boldsymbol{\Omega}}\mathfrak{M}_K = J K N_a +
  D_s K + K \frac{D_s(D_s+1)}{2}$, the abstract Riemannian structure interface
  `SGMMRiemannianStructure` and its canonical affine-invariant SPD instantiation (realizing the
  compiled Section III Riemannian framework, where `MV.tex` lines 344–347 defer explicit Riemannian
  formulas to future work: strictly positive-definite metric
  $\mathrm{tr}(\boldsymbol{C}_k^{-1}\boldsymbol{X}_{1,k}\boldsymbol{C}_k^{-1}\boldsymbol{X}_{2,k})$,
  isometric Levi-Civita parallel transport, and globally positive-definite locally rigid
  second-order retraction $R_{\boldsymbol{C}}(\boldsymbol{X}) = \boldsymbol{C} + \boldsymbol{X} +
  \frac{1}{2}\boldsymbol{X}\boldsymbol{C}^{-1}\boldsymbol{X}$), verified Riemannian gradient
  decomposition $\mathrm{grad}\,\mathscr{L}_{\mu_n} = \mathrm{grad}\,L_{\mu_n} +
  \mathrm{grad}\,\mathscr{R}$ with directional-derivative (`HasDerivAt`) and Riesz uniqueness
  theorems, capacity-bounded FIFO experience buffer $\mathcal{B}_n$ of capacity $B$, minibatch
  sampling $\mathcal{D}_n$ of size $T$ retaining the latest incoming tuple, Riemannian Adam
  (R-Adam) update equations (4a)–(4c) and denominator positivity, single-step and multi-step
  rollout semantics and invariants of Algorithm 1 (`\label{algo:gmmq}`, using the canonical
  affine-invariant structure so the verified gradient matches the metric, with 0-based loop counter
  $n \in \mathbb{N}$ aligned to Eq. (4)'s 1-based bias-correction exponent $n + 1 \in \mathbb{Z}_{++}$),
  and a non-vacuity witness on Acrobot dimensions.
- **Section IV (Analytical Benchmark Parameter Comparisons)**: Learnable parameter count formulas
  for dense GMM-QFs, Hadamard S-GMM-QFs, and two-hidden-layer MLP baselines, active-Gaussian
  parameter reduction monotonicity, and exact parameter-count comparisons for the Acrobot
  ($D_s = 4, N_a = 3, B = 10^4, T = 64, J = 3$) and Lunar Lander ($D_s = 8, N_a = 4, B = 10^5,
  T = 64, J = 3$) configurations. Empirical simulation learning curves and post-training sparsity
  counts reported in Figures 1–3 are experimental observations rather than mathematical claims and
  are not axiomatized or hardcoded.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II: Core Carriers, Model & Losses (`MV.tex`, lines 138–268) | `Papers/arxiv_2509_14585/Defs.lean` | `StateVec`, `actionCard`, `Policy`, `BoundedQFun`, `SymmMatrix`, `PDMatrix`, `mahalanobisQuad`, `gaussianComponent`, `hadamardWeights`, `SGMMParams`, `SGMMTangent`, `evalSGMM`, `evalSGMMOn`, `sgmmClass`, `empiricalBRLoss`, `empiricalParamLoss`, `empiricalParamLoss_congr_observedActions`, `frobeniusNormSq`, `hadamardRegularizer`, `regularizedParamLoss` |
| Section II.A: Bellman Mappings & Fixed Points (`MV.tex`, lines 138–180) | `Papers/arxiv_2509_14585/Bellman.lean` | `condExp`, `policyBellmanOp`, `greedyBellmanOp`, `contractingWith_policyBellmanOp`, `bellmanFixedPointSet_eq_singleton`, `contractingWith_greedyBellmanOp`, `greedyBellmanFixedPointSet_eq_singleton`, `evalSGMMToBoundedQFun`, `exists_continuousState_bellmanFixedPoints_nonvacuous` |
| Section II.B: Proposition 1 (`MV.tex`, lines 198–204) | `Papers/arxiv_2509_14585/UniversalApproximation.lean` | `stateActionMeasure`, `subtypeStateActionMeasure`, `exists_pos_le_mahalanobisQuad`, `memLp_evalSGMM`, `memLp_evalSGMMOn`, `dense_iUnion_sgmmLpClass`, `dense_iUnion_pnat_sgmmLpClass`, `dense_iUnion_sgmmSubtypeLpClass`, `dense_iUnion_pnat_sgmmSubtypeLpClass`, `dense_iUnion_pnat_sgmmLpClass_example` |
| Section II.B: Hadamard Sparsity & Smoothness (`MV.tex`, lines 205–268) | `Papers/arxiv_2509_14585/HadamardSparsity.lean` | `quasiNormPow`, `isLeast_sum_frobeniusNormSq_hadamardWeights`, `sInf_sum_frobeniusNormSq_eq_quasiNormPow`, `contDiffOn_ambientRegularizedParamLoss`, `contDiff_regularizedParamLoss_upsilon_means`, `not_differentiableAt_abs_rpow_zero`, `IsActiveComponent`, `IsActiveGaussian`, `evalSGMM_eq_sum_activeComponents`, `evalSGMM_eq_sum_activeGaussians` |
| Section II.B & III: Riemannian Geometry (`MV.tex`, lines 221–233, 298–347) | `Papers/arxiv_2509_14585/RiemannianGeometry.lean` | `gmmLearnableParamCount`, `sgmmLearnableParamCount`, `twoLayerMLPParamCount`, `finrank_symmMatrix`, `finrank_sgmmTangent`, `SGMMRiemannianStructure`, `affineInvariantSGMMInner`, `spdParallelTransport`, `spdRetraction`, `canonicalSGMMRiemannianStructure` |
| Section III: Riemannian Gradients (`MV.tex`, lines 298–326) | `Papers/arxiv_2509_14585/RiemannianOptimization.lean` | `sampleCovGradientMatrix`, `gradEmpiricalLoss`, `gradRegularizer`, `gradRegularizedLoss`, `hasDerivAt_ambientEmpiricalParamLoss`, `hasDerivAt_ambientHadamardRegularizer`, `hasDerivAt_ambientRegularizedParamLoss`, `eq_gradRegularizedLoss_of_hasDerivAt`, `hadamardRegularizer_retraction_sub`, `affineInvariantSGMMInner_gradRegularizedLoss_neg_smul_nonpos` |
| Section III & IV: Online PI Algorithm & Benchmarks (`MV.tex`, lines 269–440, 534–770) | `Papers/arxiv_2509_14585/OnlinePolicyIteration.lean` | `ExperienceBuffer`, `updateBuffer`, `sampleWithLatest`, `radamMomentumUpdate`, `radamSecondMomentUpdate`, `radamParamUpdate`, `OnlinePIState`, `greedyPolicyImprovement`, `onlinePIStep`, `onlinePIRollout`, `acrobotReward`, `acrobot_sgmm_lt_dqn_params`, `lunarPositionProj`, `lunar_sgmm_lt_dqn_params`, `exists_onlinePIRollout_nonvacuous` |
| Paper Umbrella | `Papers/arxiv_2509_14585.lean` | Re-exports all seven modules of `Papers.arxiv_2509_14585` |

## Formalization Notes

None.
