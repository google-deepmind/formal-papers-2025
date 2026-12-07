# Limiting behavior of inertial manifolds for stochastic differential equations driven by non-Gaussian Lévy noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Limiting behavior of inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise*
- **Author(s)**: Longyu Wu, Ji Shu
- **Copyright**: Copyright © 2025 Longyu Wu, Ji Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18461 (`arXiv:2511.18461v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of Longyu Wu and Ji Shu, *"Limiting behavior of inertial manifolds for stochastic differential equations driven by non-Gaussian Lévy noise"* (`arXiv:2511.18461v1`), inside `namespace Papers.arxiv_2511_18461`, re-exported by [`Papers/arxiv-2511.18461.lean`](Papers/arxiv_2511_18461/).

All definitions, lemmas, and theorems in Sections 1–4 are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. The weakly singular Volterra–Gronwall inequality of Henry (1981, Lemma 7.1.1) used in Section 3 is formalized as a reusable prerequisite in [`PaperLib/Analysis/ODE/SingularGronwall.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/SingularGronwall.lean).

One minor normalization discrepancy in Section 1 of `arXiv:2511.18461v1` concerning the printed Lévy-measure prefactor $C(\alpha)$ is documented with a formalized counterexample and repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| --- | --- |
| [`RandomDynamicalSystem.lean`](Papers/arxiv_2511_18461/RandomDynamicalSystem.lean) | Metric dynamical systems, (C¹) random dynamical systems, exponential conjugacy, random sets, asymptotic completeness, Lipschitz and C¹ inertial manifolds (Definitions 2.1–2.5). |
| [`SpectralSetting.lean`](Papers/arxiv_2511_18461/SpectralSetting.lean) | Positive operator $A$ with discrete spectrum (Hypothesis 2.1), fractional power spaces $H^\sigma = D(A^\sigma)$, spectral projections $P_N, Q_N$, analytic semigroup estimates, global Lipschitz drift $F$ (Hypothesis 2.2), and uniform / Skorokhod $J_1$ metrics (Section 2.3). |
| [`SubordinatedLevyMoments.lean`](Papers/arxiv_2511_18461/SubordinatedLevyMoments.lean) | Section 1 Lévy-measure constant counterexample and unit-scale repair; canonical two-sided Wiener space $C(\mathbb{R}, \mathbb{R})$, shift invariance, sublinear growth, and Hölder/supremum moments. |
| [`SubordinatedLevySpace.lean`](Papers/arxiv_2511_18461/SubordinatedLevySpace.lean) | Coupled canonical product space of two-sided Brownian motion and $(\alpha/2)$-stable subordinators from a single Poisson random measure; skew-product shifts $\theta^\alpha$ and $\theta^2$. |
| [`SubordinatorConvergence.lean`](Papers/arxiv_2511_18461/SubordinatorConvergence.lean) | $L^q$ uniform convergence $\sup_{t \in [-T, T]} |\ell_t^\alpha - t| \to 0$ as $\alpha \to 2^-$ and sublinear growth of subordinated Brownian motion $L_t^\alpha = W_{\ell_t^\alpha}$. |
| [`OrnsteinUhlenbeck.lean`](Papers/arxiv_2511_18461/OrnsteinUhlenbeck.lean) | Shift-invariant full-measure tempered sets and stationary Ornstein–Uhlenbeck processes $z(\omega_{\ell^\alpha})$ and $z(\omega)$ solving the Langevin equations (Lemma 3.1). |
| [`OUConvergence.lean`](Papers/arxiv_2511_18461/OUConvergence.lean) | $L^p$ ($p \in (0, 2)$) and in-probability uniform convergence $\sup_{t \in [-T, T]} |z(\theta_t^\alpha \omega_{\ell^\alpha}) - z(\theta_t \omega)| \to 0$ as $\alpha \to 2^-$ (Lemma 3.2). |
| [`OUTailTightness.lean`](Papers/arxiv_2511_18461/OUTailTightness.lean) | Uniform-in-$\alpha \in [7/4, 2)$ backward growth envelopes and tail integral tightness estimates for the stationary Ornstein–Uhlenbeck processes (supporting Theorem 4.3). |
| [`DeterministicMildSol.lean`](Papers/arxiv_2511_18461/DeterministicMildSol.lean) | Deterministic mild solutions of the conjugated random PDE, uniform $H^\sigma$ bounds, and path-perturbation stability via Henry's singular Volterra–Gronwall inequality (Lemmas 3.3–3.4). |
| [`SolutionConvergence.lean`](Papers/arxiv_2511_18461/SolutionConvergence.lean) | Global mild solutions $u^\alpha, u$ and conjugated SDE solutions $v^\alpha, v$ forming random dynamical systems, and convergence in probability in $H^\sigma$, $D_U$, and $D_{J_1}$ as $\alpha \to 2^-$ (Theorem 3.1). |
| [`LyapunovPerron.lean`](Papers/arxiv_2511_18461/LyapunovPerron.lean) | Spectral gap condition `(3-4.2)`, weighted backward Banach spaces $\mathcal{C}_\beta^-$, Lyapunov–Perron contraction, and Lipschitz inertial manifold graph maps $\psi$. |
| [`LyapunovPerronForward.lean`](Papers/arxiv_2511_18461/LyapunovPerronForward.lean) | Measurability, forward invariance of the graph manifold, and weighted forward Lyapunov–Perron contraction (Theorem 4.1 Steps 2–3). |
| [`LyapunovPerronTracking.lean`](Papers/arxiv_2511_18461/LyapunovPerronTracking.lean) | Two-sided Lyapunov–Perron fixed point and exponential tracking / asymptotic completeness (Theorem 4.1 Step 3). |
| [`ConjugatedManifold.lean`](Papers/arxiv_2511_18461/ConjugatedManifold.lean) | Doss–Sussmann exponential conjugation transferring invariance, Lipschitz/C¹ regularity, and asymptotic completeness from $\mathscr{M}$ to $\widetilde{\mathscr{M}}$ (Theorem 4.1 Step 4). |
| [`C1InertialManifold.lean`](Papers/arxiv_2511_18461/C1InertialManifold.lean) | $C^1$ smoothness of the Lyapunov–Perron fixed point and graph maps via uniform fiber contraction when $F \in C^1$ (Theorem 4.1 Step 5). |
| [`InertialManifoldExistence.lean`](Papers/arxiv_2511_18461/InertialManifoldExistence.lean) | Backward variation-of-constants characterizations (Lemmas 4.1–4.2) and existence of Lipschitz and $C^1$ inertial manifolds for the $\alpha$-stable Lévy and Brownian systems (Theorems 4.1–4.2). |
| [`ManifoldPerturbation.lean`](Papers/arxiv_2511_18461/ManifoldPerturbation.lean) | Deterministic weighted perturbation bounds for the Lyapunov–Perron fixed points and their Fréchet derivatives under path perturbations (Theorem 4.3 Steps 1–2). |
| [`ManifoldConvergence.lean`](Papers/arxiv_2511_18461/ManifoldConvergence.lean) | Convergence in probability of the weighted fixed points, graph maps $\psi^\alpha, \tilde{\psi}^\alpha$, and Fréchet derivatives $D_\xi \psi^\alpha, D_\xi \tilde{\psi}^\alpha$ as $\alpha \to 2^-$ (Theorems 4.3–4.4). |
| [`NonVacuity.lean`](Papers/arxiv_2511_18461/NonVacuity.lean) | Concrete infinite-dimensional Dirichlet-Laplacian model on $\ell^2(\mathbb{N}, \mathbb{R})$ with a genuinely nonlinear $C^1$ drift jointly instantiating all standing hypotheses and Theorems 3.1 and 4.1–4.4. |

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2511.18461v1`) | Lean Declaration (`Papers.arxiv_2511_18461`) |
| --- | --- |
| Definition 2.1 (Metric dynamical system) | `IsMetricDynamicalSystem` |
| Definition 2.2 (Random dynamical system) | `IsRandomDynamicalSystem`, `IsC1RandomDynamicalSystem` |
| Definition 2.3 (Random set) | `IsRandomSet` |
| Definition 2.4 (Invariant random set) | `IsInvariantRandomSet` |
| Definition 2.5 (Lipschitz / $C^1$ inertial manifold) | `IsLipschitzInertialManifold`, `IsC1InertialManifold` |
| Hypothesis 2.1 (Positive operator $A$) | `DiscretePositiveOperator`, `FractionalPowerSpace` |
| Hypothesis 2.2 (Nonlinear drift $F$) | `IsNonlinearDrift` |
| Lemma 3.1 (Stationary OU processes) | `levyTemperedSet`, `brownianTemperedSet`, `ouLevy_langevin`, `ouBrownian_langevin`, `ouLevy_tendsto_div_abs_atTop`, `ouLevy_tendsto_cesaro_atTop`, `ouLevy_unique_of_langevin`, `ouBrownian_unique_of_langevin` |
| Lemma 3.2 ($L^p$ convergence of OU processes) | `tendsto_integral_sup_ouLevy_sub_ouBrownian_rpow`, `tendstoInMeasure_sup_ouLevy_sub_ouBrownian` |
| Lemma 3.3 (Uniform bound on mild solutions) | `norm_pathMildSol_le_const`, `norm_mildSolLevy_le_const`, `norm_mildSolBrownian_le_const` |
| Lemma 3.4 (Stability of mild solutions) | `norm_pathMildSol_sub_le`, `tendstoInMeasure_sup_mildSolLevy_sub_mildSolBrownian` |
| Theorem 3.1 (Convergence of SDE solutions in $H^\sigma$, $D_U$, $D_{J_1}$) | `tendstoInMeasure_uniformDistIcc_sdeSol`, `tendstoInMeasure_sup_sdeSolLevy_sub_sdeSolBrownian`, `tendstoInMeasure_skorokhodJ1DistIcc_sdeSol` |
| Lemma 4.1 (Characterization of $\mathscr{M}^\alpha$) | `mem_manifoldLevy_iff`, `isBackVariationOfConstants_iff_lpEquation_levy` |
| Lemma 4.2 (Characterization of $\mathscr{M}$) | `mem_manifoldBrownian_iff`, `isBackVariationOfConstants_iff_lpEquation_brownian` |
| Theorem 4.1 (Existence of Lipschitz / $C^1$ inertial manifolds $\mathscr{M}^\alpha, \widetilde{\mathscr{M}}^\alpha$) | `isLipschitzInertialManifold_manifoldLevy`, `isLipschitzInertialManifold_conjManifoldLevy`, `isC1InertialManifold_manifoldLevy`, `isC1InertialManifold_conjManifoldLevy` |
| Theorem 4.2 (Existence of Lipschitz / $C^1$ inertial manifolds $\mathscr{M}, \widetilde{\mathscr{M}}$) | `isLipschitzInertialManifold_manifoldBrownian`, `isLipschitzInertialManifold_conjManifoldBrownian`, `isC1InertialManifold_manifoldBrownian`, `isC1InertialManifold_conjManifoldBrownian` |
| Theorem 4.3 (Convergence in probability of $\psi^\alpha$ and $D_\xi \psi^\alpha$) | `tendstoInMeasure_weightedSup_lpFixedPointLevy_sub_brownian`, `tendstoInMeasure_weightedSup_fderiv_lpFixedPointLevy_sub_brownian`, `tendstoInMeasure_psiLevy`, `tendstoInMeasure_fderiv_psiLevy` |
| Theorem 4.4 (Convergence in probability of $\tilde{\psi}^\alpha$ and $D_\xi \tilde{\psi}^\alpha$) | `tendstoInMeasure_conjPsiLevy`, `tendstoInMeasure_fderiv_conjPsiLevy` |

## Formalization Notes

This file records mathematical discrepancies found in the compiled source of Longyu Wu and Ji Shu, *"Limiting behavior of inertial manifolds for stochastic differential equations driven by non-Gaussian Lévy noise"* (`arXiv:2511.18461v1`, `inertial_manifolds251010.tex`).

### 1. Normalization factor of 2 in the subordinator Lévy-measure constant $C(\alpha)$ (Section 1, Introduction)

- **Location**: `arXiv:2511.18461v1`, Section 1 (Introduction), unnumbered display equations defining $C(\alpha)$ and its limit as $\alpha \to 2$ (`inertial_manifolds251010.tex`, lines 80–87).
- **Statement in source**: The paper defines the $(\alpha/2)$-stable subordinator Lévy-measure prefactor as
  $$C(\alpha) := \frac{1}{2^{1 - \frac{\alpha}{2}}} \frac{\alpha}{\Gamma\left(1 - \frac{\alpha}{2}\right)}$$
  and immediately states
  $$\lim_{\alpha \to 2} \frac{2 C(\alpha)}{2 - \alpha} = 1.$$
- **Discrepancy**: Because $2^{-(1 - \alpha/2)} \to 1$, $\alpha \to 2$, and $(1 - \alpha/2)\Gamma(1 - \alpha/2) \to 1$ as $\alpha \to 2^-$, the printed formula satisfies
  $$\lim_{\alpha \to 2^-} \frac{2 C(\alpha)}{2 - \alpha} = \lim_{\alpha \to 2^-} \frac{1}{2^{1 - \alpha/2}} \frac{\alpha}{(1 - \alpha/2)\Gamma(1 - \alpha/2)} = 2 \neq 1.$$
  Equivalently, the printed prefactor is larger by a factor of $2^{\alpha/2}$ (limiting to $2$ as $\alpha \to 2^-$) than the unit-scale $(\alpha/2)$-stable subordinator Lévy-measure constant
  $$c(\alpha) := \frac{\alpha}{2\,\Gamma\left(1 - \frac{\alpha}{2}\right)}$$
  for which $\int_0^\infty (1 - e^{-ux})\, c(\alpha) x^{-1 - \alpha/2}\,dx = u^{\alpha/2}$, $\mathbb{E}[e^{-u S_t^\alpha}] = e^{-t u^{\alpha/2}}$, $S_t^\alpha \to t$ as $\alpha \to 2^-$, and $\lim_{\alpha \to 2^-} \frac{2 c(\alpha)}{2 - \alpha} = 1$.
- **Formalization**: Both the counterexample to the printed limit and the sharp repair are formalized in [`Papers/arxiv-2511.18461/SubordinatedLevyMoments.lean`](Papers/arxiv_2511_18461/SubordinatedLevyMoments.lean):
  - `Papers.arxiv_2511_18461.tendsto_printedSubordinatorConst_ratio` and `Papers.arxiv_2511_18461.printedSubordinatorConst_ratio_limit_ne_one` prove that for `printedSubordinatorConst`, $2 C(\alpha) / (2 - \alpha) \to 2 \neq 1$ as $\alpha \to 2^-$.
  - `Papers.arxiv_2511_18461.tendsto_unitSubordinatorConst_ratio` proves that for `unitSubordinatorConst`, $2 c(\alpha) / (2 - \alpha) \to 1$ as $\alpha \to 2^-$, and the coupled subordinator construction in `SubordinatedLevySpace.lean` uses the unit-scale normalization so that $\ell_t^\alpha \to t$ and all results in Sections 2–4 hold as stated.
