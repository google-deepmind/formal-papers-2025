# Formalization of `arXiv:2507.08847`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *From Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy*
- **Author(s)**: Gabriel R. de Andrade Silva
- **Copyright**: Copyright © 2025 Gabriel R. de Andrade Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08847 (`arXiv:2507.08847`, version `arXiv:2507.08847v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical results in Gabriel R. de Andrade Silva, *From Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy* (`arXiv:2507.08847v1`). All declarations live inside `namespace Papers.arxiv_2507_08847` with zero `sorry`s, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two related unqualified damped-vs-undamped comparisons in Sections 5.3 and 6.5 (requiring $4\zeta\omega_n > 1$) are repaired with sharp threshold equivalences and concrete underdamped counterexamples documented in `## Formalization Notes`.

## Module Map

1. **`Papers/arxiv_2507_08847/HarmonicOscillator.lean`** (Section 2 & Section 3.2):
   - Damped harmonic oscillator parameters $\omega_n = \sqrt{k/m}$, $\zeta = c/(2\sqrt{mk})$, and $\omega_d = \omega_n\sqrt{1 - \zeta^2}$, normalized second-order ODE equivalence (`secondOrderODE_iff_normalized`), and damping regime classification (`DampingRegime`, `classifyDamping`).
   - State-space matrices $(A, B)$ (`oscillatorA`, `oscillatorB`), first-order equivalence (`hasDerivAt_stateVec_iff_secondOrderODE`), Kalman controllability (`isControllable_oscillator`), and Routh–Hurwitz stability equivalence for `Matrix.IsHurwitzStable (oscillatorA ω_n ζ)` (`isHurwitzStable_oscillatorA_iff`, `isHurwitzStable_oscillatorA_iff_of_pos`).

2. **`Papers/arxiv_2507_08847/ControllabilityGramian.lean`** (Sections 3 & 4):
   - Minimum-energy steering control $u^*(t) = B^T e^{(T-t)A^T} W_T^{-1} x_f$ (`minEnergyControl`) on `Matrix.continuousControllabilityGramian`, terminal state reachability (`linearVariationOfConstants_minEnergyControl`), exact energy $x_f^T W_T^{-1} x_f$ (`energy_minEnergyControl`), and variational optimality (`minEnergy_le_energy_of_steers`).
   - Exact damped ($\zeta > 0$) and undamped ($\zeta = 0$) harmonic oscillator Gramians (`dampedOscillatorGramian`, `undampedOscillatorGramian`), algebraic Lyapunov equation and uniqueness (`lyapunov_dampedOscillatorGramian`, `eq_dampedOscillatorGramian_of_lyapunov`), identification with `Matrix.infiniteControllabilityGramian` (`infiniteControllabilityGramian_oscillator`), infinite-horizon convergence $W_T \to W_c$ (`tendsto_continuousControllabilityGramian_oscillator`), determinants $\det(W_c) = 1/(16\zeta^2\omega_n^4)$ and $1/\omega_n^2$, strict monotonicity in $\zeta$ and $\omega_n$, $\zeta \to 0^+$ divergence (`tendsto_det_dampedOscillatorGramian_nhdsWithin_zero`), and minimum-energy quadratic form with Rayleigh-quotient bounds (`oscillatorMinControlEnergy_unitSphere_bounds`).

3. **`Papers/arxiv_2507_08847/GramianGeometry.lean`** (Sections 3, 3.1, 3.2, 4.2, 5.2 & 5.3):
   - General finite-horizon Gramian symmetry, positive semidefiniteness, and positive definiteness iff controllability (`isSymm_continuousControllabilityGramian`, `posSemidef_continuousControllabilityGramian`, `posDef_continuousControllabilityGramian_iff_isControllable`), general Hurwitz Lyapunov uniqueness (`existsUnique_lyapunov_of_isHurwitzStable`, `infiniteControllabilityGramian_lyapunov_properties`), unconditional oscillator finite-horizon minimum-energy instantiation (`posDef_continuousControllabilityGramian_oscillator`, `oscillator_finiteHorizon_minEnergy`), and a joint-hypothesis non-vacuity witness (`exists_minEnergy_steering_witness`).
   - Undamped ($\zeta = 0$) non-Hurwitz property (`not_isHurwitzStable_oscillatorA_zero`), closed-form matrix exponential (`exp_smul_oscillatorA_zero`), closed-form finite-horizon Gramian (`continuousControllabilityGramian_oscillator_zero_apply`), proof that $W_T$ diverges as $T \to \infty$ (`not_tendsto_continuousControllabilityGramian_oscillator_zero`), and Cesàro time-averaged limit $\frac{2}{T} W_T \to W_c(\zeta = 0)$ (`tendsto_timeAveraged_continuousControllabilityGramian_oscillator_zero`).
   - Unit-energy reachable ellipsoid volume $\operatorname{vol}(E(W)) = \sqrt{\det(W)}\operatorname{vol}(B_n)$ (`unitEnergyEllipsoid`, `volume_unitEnergyEllipsoid`, `volume_unitEnergyEllipsoid_dampedOscillator`, `volume_unitEnergyEllipsoid_undampedOscillator`), unit-sphere extremal energy attainment (`oscillatorMinControlEnergy_unitSphere_max_attained`, `oscillatorMinControlEnergy_unitSphere_min_attained`), unit-circle average energy equal to the inverse harmonic mean of the eigenvalues of $W_c$ (`oscillatorMinControlEnergy_unitCircle_average`), and the sharp damped-vs-undamped determinant threshold (`det_dampedOscillatorGramian_lt_undamped_iff`).

4. **`Papers/arxiv_2507_08847/FisherInformation.lean`** (Section 5):
   - Differentiable in quadratic mean score operator (`gaussianLocationScoreOpCov`, `hasLinearScoreOpAt_gaussianLocationFamily`), exact Fisher Information Matrix $I(\theta) = \Sigma^{-1}$ (`fisherMatrix_gaussianLocationScoreOpCov`), negative expected Hessian identity $-\mathbb{E}[\partial_{\theta_i}\partial_{\theta_j}\log p(y|\theta)] = I(\theta)_{ij}$ (`neg_integral_secondDeriv_log_multivariateGaussianPDFReal_eq_fisherMatrix`), and $I(\theta) = M^T\Sigma^{-1}M$ for linear-Gaussian models (`fisherMatrix_linearGaussianModel`).
   - Multivariate Cramér–Rao bound (`cramerRao_multivariate_unbiased`, `cramerRao_gaussianLocation`) and exact attainment witness for the canonical estimator $T(y) = y$ (`cramerRao_gaussianLocation_id_eq`).
   - Control–estimation duality $\det(W_c)\det(I) = 1$ (`det_mul_det_inv_eq_one`), proportional scaling $\det(W_c)\det(I) = \kappa^{-n}$ (`det_mul_det_smul_inv`), exact damped/undamped harmonic oscillator dual FIM formulas (`dampedOscillatorFIM`, `det_dampedOscillatorGramian_mul_det_fim`), sharp FIM comparison threshold (`det_undampedOscillatorFIM_lt_damped_iff`), and concrete Section 5.3 counterexample (`counterexample_section5_3_undamped_det_gt_damped`, see `## Formalization Notes`).

5. **`Papers/arxiv_2507_08847/InformationAndEntropy.lean`** (Section 6):
   - Discrete Shannon entropy $H(X) = -\sum_i p(x_i)\log p(x_i)$, Boltzmann microstate entropy $S = k_B \log \Omega$ (`boltzmannEntropy`), and Gibbs–Shannon thermodynamic entropy $S = k_B H$ (`gibbsThermodynamicEntropy`, `gibbsThermodynamicEntropy_uniformFintype`).
   - Multivariate Gaussian differential entropy $h(\mathcal{N}(\mu, \Sigma)) = \frac{1}{2}\log((2\pi e)^n \det(\Sigma))$ (`shannonDiffEntropy_multivariateGaussianPDFReal`), Fisher information reformulation $h = \frac{n}{2}\log(2\pi e) - \frac{1}{2}\log\det(I)$ (`shannonDiffEntropy_gaussian_inv_fim`), and unified $(W_c, I, h, S)$ bridge (`unified_gramian_fim_entropy`).
   - Harmonic oscillator log-determinant formula $\log\det(W_c) = -\log(16) - 2\log(\zeta) - 4\log(\omega_n)$ (`log_det_dampedOscillatorGramian`), strict antitonicity of Shannon and thermodynamic entropy in $\zeta > 0$ and $\omega_n > 0$ (`shannonDiffEntropy_dampedOscillator_strictAnti_zeta`, `shannonDiffEntropy_dampedOscillator_strictAnti_omega`, `gaussianThermodynamicEntropy_dampedOscillator_strictAnti_zeta`, `gaussianThermodynamicEntropy_dampedOscillator_strictAnti_omega`), sharp comparison threshold $4\zeta\omega_n > 1$ (`shannonDiffEntropy_damped_lt_undamped_iff`), and counterexample (`counterexample_section6_5_undamped_entropy_gt_damped`, see `## Formalization Notes`).

6. **`Papers/arxiv_2507_08847.lean`**:
   - Root umbrella module re-exporting all five submodules.

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source of Gabriel R. de Andrade Silva, *From Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy* (`arXiv:2507.08847v1`).

### 1. Section 5.3 (Interpretation in the Context of the Oscillator): Unqualified Gramian Determinant Inequality Between Undamped and Damped Regimes

- **Source location**: `english_article_Da_Controlabilidade____Informa____o__Uma_An__lise_Unificada_via_Gramiana,_Energia_M__nima,_Matriz_de_Fischer.tex:321` (`arXiv:2507.08847v1`, Section 5.3, *Interpretation in the Context of the Oscillator*):
  > *"Conversely, the undamped case ($\zeta=0$) had a $\det(W_c) = 1/\omega_n^2$ that was larger (for a given $\omega_n$ compared to $\zeta>0$), suggesting lower control energy but potentially worse state estimability."*
- **Issue**: Under the paper's standing assumptions $\omega_n > 0$ and $\zeta > 0$ for the damped oscillator,
  $$\det(W_c(\zeta > 0)) = \frac{1}{16 \zeta^2 \omega_n^4}, \qquad \det(W_c(\zeta = 0)) = \frac{1}{\omega_n^2}.$$
  Consequently,
  $$\det(W_c(\zeta > 0)) < \det(W_c(\zeta = 0)) \iff \frac{1}{16 \zeta^2 \omega_n^4} < \frac{1}{\omega_n^2} \iff 4\zeta\omega_n > 1,$$
  and dually $\det(I(\zeta = 0)) < \det(I(\zeta > 0)) \iff 4\zeta\omega_n > 1$. Whenever $0 < 4\zeta\omega_n \le 1$ (for instance, in lightly damped or low-frequency regimes, matching Section 4.2's own observation that $\det(W_c(\zeta > 0)) \to +\infty$ as $\zeta \to 0^+$), the undamped determinant $1/\omega_n^2$ is not larger than the damped determinant $1/(16\zeta^2\omega_n^4)$.
- **Formalization & Counterexample**:
  - Sharp threshold equivalences: `Papers.arxiv_2507_08847.det_dampedOscillatorGramian_lt_undamped_iff` (`Papers/arxiv_2507_08847/GramianGeometry.lean`) and `Papers.arxiv_2507_08847.det_undampedOscillatorFIM_lt_damped_iff` (`Papers/arxiv_2507_08847/FisherInformation.lean`) prove $\det(W_c(\omega_n, \zeta)) < \det(W_c(\omega_n, 0)) \iff 1 < 4\zeta\omega_n$ and $\det(I(\omega_n, 0)) < \det(I(\omega_n, \zeta)) \iff 1 < 4\zeta\omega_n$ for all $\omega_n > 0$ and $\zeta > 0$.
  - Explicit counterexample: `Papers.arxiv_2507_08847.counterexample_section5_3_undamped_det_gt_damped` (`Papers/arxiv_2507_08847/FisherInformation.lean`) exhibits the underdamped oscillator with $\omega_n = 1 > 0$ and $\zeta = 1/8 > 0$ (where $4\zeta\omega_n = 1/2 < 1$) and proves $\det(W_c(1, 0)) = 1 < 4 = \det(W_c(1, 1/8))$ and $\det(I(1, 1/8)) = 1/4 < 1 = \det(I(1, 0))$.

### 2. Section 6.5 (Interpretation for the Harmonic Oscillator): Unqualified Entropy Inequality Between Undamped and Damped Regimes

- **Source location**: `english_article_Da_Controlabilidade____Informa____o__Uma_An__lise_Unificada_via_Gramiana,_Energia_M__nima,_Matriz_de_Fischer.tex:406` (`arXiv:2507.08847v1`, Section 6.5, *Interpretation for the Harmonic Oscillator*, paragraph following Equation (29)):
  > *"For the undamped case ($\zeta = 0$), $\det(W_c) = 1/\omega_n^2$, leading to $S \propto -2\log(\omega_n)$. The entropy would be higher than in the damped case (for the same $\omega_n$), perhaps reflecting the greater 'unpredictability' or difficulty of estimation associated with the lack of damping."*
- **Issue**: By the same determinant comparison as in Section 5.3, under $\omega_n > 0$ and $\zeta > 0$,
  $$\log \det(W_c(\zeta > 0)) < \log \det(W_c(\zeta = 0)) \iff \frac{1}{16 \zeta^2 \omega_n^4} < \frac{1}{\omega_n^2} \iff 4\zeta\omega_n > 1.$$
  When $0 < 4\zeta\omega_n < 1$, $\det(W_c(\zeta > 0)) > \det(W_c(\zeta = 0))$ and the associated Gaussian differential entropy $h$ and thermodynamic entropy $S = k_B h$ ($k_B > 0$) are strictly *higher* in the damped case than in the undamped case.
- **Formalization & Counterexample**:
  - Sharp threshold equivalence: `Papers.arxiv_2507_08847.shannonDiffEntropy_damped_lt_undamped_iff` in `Papers/arxiv_2507_08847/InformationAndEntropy.lean` proves $h(\mathcal{N}(\mu, W_c(\omega_n, \zeta))) < h(\mathcal{N}(\mu, W_c(\omega_n, 0))) \iff 1 < 4\zeta\omega_n$ for all $\omega_n > 0$ and $\zeta > 0$.
  - Explicit counterexample: `Papers.arxiv_2507_08847.counterexample_section6_5_undamped_entropy_gt_damped` exhibits the underdamped oscillator with $\omega_n = 1 > 0$ and $\zeta = 1/8 > 0$ (where $4\zeta\omega_n = 1/2 < 1$, $\det(W_c(1, 1/8)) = 4 > 1 = \det(W_c(\zeta = 0))$) and proves $S_{\text{undamped}} < S_{\text{damped}}$ for every $k_B > 0$ and $\mu \in \mathbb{R}^2$.
