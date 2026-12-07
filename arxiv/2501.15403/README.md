# Scaling of Hardware-Compatible Perturbative Training Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Bakhrom G. Oripov, Andrew Dienstfrey,
Adam N. McCaughan, and Sonia M. Buckley, *"Scaling of hardware-compatible perturbative training
algorithms"*, `arXiv:2501.15403v1` (2025-01-26).

## Source & Attribution

- **Title**: *Scaling of hardware-compatible perturbative training algorithms*
- **Author(s)**: Bakhrom G. Oripov, Andrew Dienstfrey, Adam N. McCaughan, Sonia M. Buckley
- **Copyright**: Copyright © 2025 Bakhrom G. Oripov, Andrew Dienstfrey, Adam N. McCaughan, Sonia M. Buckley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15403 (`arXiv:2501.15403v1`); DOI: https://doi.org/10.1063/5.0258271; arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, theorems, corollaries, update rules,
block-accumulation identities, and benchmark architecture scaling formulas across Sections 2, 5, 6,
and Appendix A of `arXiv:2501.15403v1` (Sections 3 and 4 report empirical FashionMNIST training
experiments rather than formal theorems; Table 1's 12-layer CNN+Dense parameter and activation
counts are formalized in `LossAndGradients.lean`). Every declaration lives in
`namespace Papers.arxiv_2501_15403` and is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Weight and Node Perturbation (`LossAndGradients.lean`, Section 2.1 & Table 1)**:
   - Empirical loss $C(\mathbf{W}, \Theta) = \frac{1}{T} \sum_{t=1}^T \rho(f(\mathbf{x}_t;
     \mathbf{W}, \Theta), \mathbf{y}_t)$ (`empiricalLoss`), coordinate partial derivatives
     (`coordDeriv`), and Euclidean gradients (`gradVec`) with Fréchet derivative bridges.
   - Weight perturbation $\mathbf{W} = \mathbf{W}_0 + \Theta$ (`weightPerturbedLoss`) and exact
     gradient equality $\nabla_\Theta C = \nabla_{\mathbf{W}} C$ at $\Theta = \mathbf{0}$
     (`gradVec_weightPerturbedLoss_zero`).
   - Node perturbation $\mathbf{x}^{(\ell+1)} = \sigma(\mathbf{W}^{(\ell)}\mathbf{x}^{(\ell)} +
     \mathbf{b}^{(\ell)} + \Theta)$ (`nodePreActivation`, `nodePostActivation`), the single-layer
     local backpropagation identities $\frac{\partial \rho_t}{\partial b_k} =
     \frac{\partial \rho_t}{\partial \theta_k}$ and $\frac{\partial \rho_t}{\partial w_{k,j}} =
     \frac{\partial \rho_t}{\partial \theta_k} x_j^{(\ell)}$ (`nodePerturbation_bias_deriv`,
     `nodePerturbation_weight_deriv`), empirical batch generalizations, and instantiation on
     multi-layer `NeuralNetwork.ANNChain` architectures (`annChain_nodePerturbation_bias_deriv`,
     `annChain_nodePerturbation_weight_deriv`).
   - Closed-form parameter and activation polynomials `cnnDenseTotalParams d = 439 * d ^ 2 + 71 * d + 10`
     and `cnnDenseTotalActs d = 2752 * d + 10` for the 12-layer CNN+Dense benchmark network,
     verifying `cnnDenseTotalParams 48 = 1014874` and `cnnDenseTotalActs 48 = 132106`.

2. **First- and Second-Order Moments of MGD (`PerturbationMoments.lean`, Section 2.2 & Appendix A)**:
   - Time-indexed mutually independent, mean-zero perturbations $\{\theta_i(t)\}_{i,t}$ with
     time-invariant second moments $\sigma_i^2$ and fourth moments $\alpha_i^4$, diagonal covariance
     $\boldsymbol{\Lambda} = \mathrm{diag}(\sigma_1^2, \ldots, \sigma_K^2)$
     (`perturbationCovMatrix_eq_diagonal`, `covMatrix_map_perturbationVec`), linearized cost
     variations $\Delta C(t) = \sum_{i=1}^K \frac{\partial C}{\partial \theta_i}\theta_i(t)$
     (`linearCostChange`), and the MGD estimator $\mathbf{G} = \frac{1}{\tau_\theta}
     \boldsymbol{\Lambda}^{-1} \sum_{t=1}^{\tau_\theta} \Delta C(t)\Theta(t)$ (`mgdEstimator`).
   - Unbiasedness $\mathrm{E}[\mathbf{G}] = \nabla_\Theta C$ (`integral_mgdEstimatorComponent`,
     `integral_mgdEstimator`), exact off-diagonal and diagonal second moments
     (`integral_mgdEstimatorComponent_mul_of_ne`, `integral_mgdEstimatorComponent_sq`), exact
     covariance matrix (`covariance_mgdEstimatorComponent`, `covMatrix_map_mgdEstimator`),
     asymptotic vanishing $\mathrm{Cov}(\mathbf{G})_{m,n} \to 0$ as $\tau_\theta \to \infty$
     (`tendsto_covariance_mgdEstimatorComponent_atTop`, `tendsto_covMatrix_map_mgdEstimator_atTop`),
     and expected squared norm $\mathrm{E}[\|\mathbf{G}\|^2]$ (`integral_norm_sq_mgdEstimator`).

3. **Norm Bias, Symmetric Bernoulli Law, and Canonical Witnesses (`NormBiasAndBernoulli.lean`)**:
   - General nonnegativity $\mathrm{E}[\|\mathbf{G}\|^2] \ge \|\nabla_\Theta C\|^2$
     (`norm_sq_le_integral_norm_sq_mgdEstimator`) and strict multi-parameter positivity
     $\mathrm{E}[\|\mathbf{G}\|^2] > \|\nabla_\Theta C\|^2$ for $K \ge 2$ and
     $\nabla_\Theta C \neq \mathbf{0}$ (`norm_sq_lt_integral_norm_sq_mgdEstimator`).
   - Symmetric Bernoulli $\pm\varepsilon$ perturbation distribution (`scaledRademacherMeasure`),
     establishing $\mathrm{E}[\|\mathbf{G}\|^2] = \left(1 + \frac{K - 1}{\tau_\theta}\right)
     \|\nabla_\Theta C\|^2$ (`integral_norm_sq_mgdEstimator_bernoulli`), expected single-step
     vanilla SGD updates (`integral_vanillaSgdStep_mgdEstimator`), and concrete product-measure
     non-vacuity witnesses (`bernoulliPerturbationMeasure`, `exists_mgdEstimator_witness`,
     `exists_concrete_mgd_witness`).

4. **Optimizers and MGD Training Loop (`OptimizersAndAlgorithm.lean`, Sections 5–6)**:
   - Vanilla SGD (`vanillaSgdStep`, `vanillaSgdRollout`) and Adam (`mgdAdamStep`,
     `mgdAdamRollout`) with the paper's 1000-iteration zero-learning-rate warmup schedule
     (`mgdAdamWarmupLr`, `mgdDefaultWarmup`, `mgdAdamRollout_warmup_params_eq`), denominator
     positivity (`mgdAdamStep_denom_pos`), and equal-decay Cauchy–Schwarz step bounds
     (`abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq`).
   - Normalization factor $\Gamma = \delta^2 \sqrt{K} \sqrt{1 + (K - 1)/\tau_\theta}$
     (`mgdNormFactor`) and block-accumulation error signals (`mgdWeightErrorSignal`,
     `mgdNodeErrorSignal`, `mgdBlockAccum`, `mgdBlockUpdate`, `mgdBlockAccum_rescaled`).

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:2501.15403v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 & Table 1: Empirical loss, weight vs. node perturbation, local backpropagation, and 12-layer CNN+Dense counts | `Papers/arxiv_2501_15403/LossAndGradients.lean` | `empiricalLoss`, `coordDeriv`, `gradVec`, `weightPerturbedLoss`, `gradVec_weightPerturbedLoss_zero`, `nodePreActivation`, `nodePostActivation`, `nodePerturbation_bias_deriv`, `nodePerturbation_weight_deriv`, `annChain_nodePerturbation_bias_deriv`, `annChain_nodePerturbation_weight_deriv`, `cnnDenseTotalParams_48`, `cnnDenseTotalActs_48` |
| Section 2.2 & Appendix A.1–A.2: Perturbation covariance, MGD estimator $\mathbf{G}$, unbiasedness, exact $\mathrm{Cov}(\mathbf{G})$, $\tau_\theta \to \infty$ limit, and $\mathrm{E}[\|\mathbf{G}\|^2]$ | `Papers/arxiv_2501_15403/PerturbationMoments.lean` | `perturbationVec`, `IsSymmetricMoments`, `perturbationCovMatrix_eq_diagonal`, `covMatrix_map_perturbationVec`, `linearCostChange`, `mgdEstimatorComponent`, `mgdEstimator`, `mgdEstimator_eq_inv_diagonal_mulVec`, `integral_mgdEstimator`, `integral_mgdEstimatorComponent_mul_of_ne`, `integral_mgdEstimatorComponent_sq`, `covariance_mgdEstimatorComponent`, `covMatrix_map_mgdEstimator`, `tendsto_covariance_mgdEstimatorComponent_atTop`, `integral_norm_sq_mgdEstimator` |
| Appendix A.2 & Canonical Witnesses: Norm-squared bias inequalities, Bernoulli $\pm\varepsilon$ specialization, SGD update expectation, and product-space witnesses | `Papers/arxiv_2501_15403/NormBiasAndBernoulli.lean` | `sq_integral_sq_le_integral_pow_four`, `norm_sq_le_integral_norm_sq_mgdEstimator`, `norm_sq_lt_integral_norm_sq_mgdEstimator`, `scaledRademacherMeasure`, `covariance_mgdEstimatorComponent_bernoulli`, `integral_norm_sq_mgdEstimator_bernoulli`, `integral_vanillaSgdStep_mgdEstimator`, `bernoulliPerturbationMeasure`, `exists_mgdEstimator_witness`, `exists_concrete_mgd_witness` |
| Sections 5–6: Vanilla SGD, Adam with warmup, normalization factor $\Gamma$, and MGD block accumulation | `Papers/arxiv_2501_15403/OptimizersAndAlgorithm.lean` | `vanillaSgdStep`, `vanillaSgdRollout`, `mgdAdamStep`, `mgdAdamWarmupLr`, `mgdDefaultWarmup`, `mgdAdamRollout`, `mgdAdamRollout_warmup_params_eq`, `abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq`, `mgdNormFactor`, `mgdWeightErrorSignal`, `mgdNodeErrorSignal`, `mgdBlockAccum`, `mgdBlockUpdate`, `mgdBlockAccum_rescaled` |
| Paper Umbrella Re-export | `Papers/arxiv_2501_15403.lean` | Re-exports `LossAndGradients`, `PerturbationMoments`, `NormBiasAndBernoulli`, and `OptimizersAndAlgorithm` |
