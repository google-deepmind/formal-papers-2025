# Frequentist Asymptotics of Variational Laplace (`arXiv:2507.17697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Janis Keck, *Frequentist Asymptotics of Variational Laplace*
(`arXiv:2507.17697v1`, July 2025).

## Formalization Notes

Three repairable discrepancies in `thesis.tex` (`arXiv:2507.17697v1`) were identified during
formalization. For each item, the formalization provides a formal counterexample under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), a sharp amended statement or proof, and
complete proofs of all downstream results in the paper:

1. **Lemma A.2** (Appendix A, `thesis.tex:1873-1882`): omitted local regularity hypothesis for
   asymptotic equivalence of two asymptotically efficient estimators.
2. **Proof of Proposition 2** (Section 7.1 and Appendix A, `thesis.tex:1328-1333`): intermediate
   claim about the existence and value of $\lim_{\theta \to \pm\infty} f(\theta)$ fails for general
   continuous identifiable $f$ (Proposition 2 itself holds unconditionally via Gaussian prior
   coercivity).
3. **Theorem 7.1, Part 2** (Section 7.3 and Appendix A, `thesis.tex:1028-1033, 1981-1999`): stated
   conditions do not prevent a non-regular score whose population derivative $D\Psi(\theta_0)$
   differs from $-\mathcal{I}(\theta_0)$.

---

### Note 1: Missing Local Regularity in Lemma A.2

- **Source location**: Appendix A, `thesis.tex`, lines 1873–1882 (`arXiv:2507.17697v1`).
- **Source claim**: Assuming $\theta \mapsto \sqrt{p(y \mid \theta)}$ is continuously differentiable,
  $\theta \mapsto \mathcal{I}(\theta)$ is continuous with $\mathcal{I}(\theta_0)$ invertible,
  $\mu^{(n)}$ and $\hat{\theta}^{(n)}$ are asymptotically efficient estimators (i.e.,
  $\sqrt{n}(\mu^{(n)} - \theta_0) \xrightarrow{d} \mathcal{N}(0, \mathcal{I}(\theta_0)^{-1})$ and
  $\sqrt{n}(\hat{\theta}^{(n)} - \theta_0) \xrightarrow{d} \mathcal{N}(0, \mathcal{I}(\theta_0)^{-1})$),
  and $\widetilde{\Sigma}^{(n)} \xrightarrow{\mathbb{P}} \widetilde{\Sigma}$ (symmetric positive
  definite), the lemma concludes that
  $$\|\mathcal{N}(\cdot; \sqrt{n}(\mu^{(n)} - \theta_0), \widetilde{\Sigma}^{(n)}) -
    \mathcal{N}(\cdot; \sqrt{n}(\hat{\theta}^{(n)} - \theta_0), \widetilde{\Sigma})\|_{TV}
    \xrightarrow{\mathbb{P}} 0.$$
  In the proof (lines 1881–1882), Lemma 8.14 of van der Vaart (2000) is invoked to deduce
  $\sqrt{n}(\mu^{(n)} - \theta_0) - \sqrt{n}(\hat{\theta}^{(n)} - \theta_0) \xrightarrow{\mathbb{P}} 0$.
- **Note**: Lemma 8.14 of van der Vaart (2000) requires both estimators to be
  *locally regular* (and asymptotically efficient) in a locally asymptotically normal (LAN) model,
  not merely marginally asymptotically normal at the single point $\theta_0$. Without local
  regularity, two estimators can share the same limiting distribution $\mathcal{N}(0, \mathcal{I}(\theta_0)^{-1})$
  at $\theta_0$ while failing to satisfy $\sqrt{n}(\mu^{(n)} - \hat{\theta}^{(n)}) \xrightarrow{\mathbb{P}} 0$,
  causing the total variation distance between the two random Gaussians not to converge to $0$ in
  probability.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2507_17697.erratum_totalvariationconvergencelemma_counterexample`
    (`TotalVariationLemma.lean`): for the 1D Gaussian location model $\mathcal{N}(\theta, 1)$ at
    $\theta_0 = 0$ with $\hat{\theta}^{(n)} = \bar{Y}_n$, the sign-flipped Hodges estimator
    `hodgesFlipped`, defined as $-\bar{Y}_n$ when $|\bar{Y}_n|^4 \le n^{-1}$ (i.e.
    $|\bar{Y}_n| \le n^{-1/4}$ for $n \ge 1$) and $+\bar{Y}_n$ otherwise, satisfies all stated
    hypotheses of Lemma A.2 globally for every $\theta \in \mathbb{R}$ (with
    $\widetilde{\Sigma}^{(n)} = \widetilde{\Sigma} = 1$), yet on $\{1 \le \sqrt{n}\bar{Y}_n \le 2\}$
    (for $n \ge 16$) we have $\mu^{(n)} = -\bar{Y}_n$ and
    $\sqrt{n}(\mu^{(n)} - \hat{\theta}^{(n)}) = -2\sqrt{n}\bar{Y}_n$, so the total variation
    distance does not converge to $0$ in probability.
  - `Papers.arxiv_2507_17697.erratum_totalvariationconvergencelemma_multivariate_counterexample`
    (`TotalVariationLemma.lean`): `multivariateGaussian` formulation on
    `EuclideanSpace ℝ (Fin 1)` with $S_1 = S_2 = I_1$.
- **Repair & downstream impact**:
  - `Papers.arxiv_2507_17697.totalvariationconvergencelemma_repaired` (`TotalVariationLemma.lean`)
    proves the conclusion under the Hájek–Le Cam LAN and local regularity hypotheses (`HasLAN` and
    `IsLocallyRegularEstimator` for both estimators), together with a non-vacuity witness on a 2D
    Gaussian location model.
  - The downstream application Proposition 5 (Section 7.2, `thesis.tex:961`) holds as stated and is
    proved in `LinearModelTotalVariation.lean` both directly via the Bahadur representations
    (`Papers.arxiv_2507_17697.prop_variationconvergence_linear`,
    `Papers.arxiv_2507_17697.prop_variationconvergence_linear_of_kl_minimizer`) and via the
    repaired LAN lemma (`Papers.arxiv_2507_17697.linear_vl_paperTVDist_optimalGaussian_of_hasLAN_isLittleOP`).

---

### Note 2: Limiting-Behavior Step in the Proof of Proposition 2

- **Source location**: `thesis.tex`, lines 1328–1333 (proof of Proposition 2, `arXiv:2507.17697v1`).
- **Source claim**: Within the proof of Proposition 2 for a continuous identifiable transform
  $f : \mathbb{R} \to \mathbb{R}$ (meaning $f(\theta) \neq f(\theta_0)$ for all $\theta \neq \theta_0$),
  the proof defines $m_{\pm\infty}(y) = \lim_{\theta \to \pm\infty} m_\theta(y)$ and asserts
  (line 1333):
  > "Note that by our identifiability assumption and continuity we have
  > $\lim_{\theta \to \pm\infty} f(\theta) \neq f(\theta_0)$."
- **Note**: Continuity of $f$ and the point identifiability condition
  $f(\theta) \neq f(\theta_0)$ for $\theta \neq \theta_0$ imply neither that
  $\lim_{\theta \to \pm\infty} f(\theta)$ exists nor, when it exists, that it differs from
  $f(\theta_0)$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2507_17697.erratum_prop2_limit_equals_true_value` (`SingleParameterModel.lean`):
    for $f(\theta) = \theta / (1 + \theta^2)$ and $\theta_0 = 0$, $f$ is continuous and satisfies
    $f(\theta) \neq f(0)$ for all $\theta \neq 0$, yet $\lim_{\theta \to \pm\infty} f(\theta) = 0 = f(0)$.
  - `Papers.arxiv_2507_17697.erratum_prop2_limit_does_not_exist` (`SingleParameterModel.lean`):
    for $f(\theta) = (2 + \sin \theta)\,\theta^2 / (1 + \theta^2)$ and $\theta_0 = 0$, $f$ is
    continuous and satisfies $f(\theta) \neq f(0)$ for all $\theta \neq 0$, yet neither
    $\lim_{\theta \to +\infty} f(\theta)$ nor $\lim_{\theta \to -\infty} f(\theta)$ exists in
    $\mathbb{R}$ (nor diverges to $\pm\infty$).
- **Repair & downstream impact**:
  - Proposition 2 itself (Section 7.1, `thesis.tex:911`) is **true as stated** without additional
    assumptions on the limits of $f$ at $\pm\infty$, because the Gaussian prior penalty
    $-\frac{(\theta - m)^2}{2 s^2}$ in the single-parameter log-joint provides coercivity at
    infinity and restricts maximizers (with probability tending to $1$) to a compact interval around
    $\theta_0$.
  - Proved unconditionally in `SingleParameterModel.lean` as
    `Papers.arxiv_2507_17697.prop2_singleParam_map_consistent` and
    `Papers.arxiv_2507_17697.prop2_singleParam_logJoint_map_consistent`.

---

### Note 3: Missing Regularity Hypothesis in Theorem 7.1, Part 2

- **Source location**: Section 7.3 and Appendix A, `thesis.tex`, lines 1015–1033 and 1981–1999
  (`arXiv:2507.17697v1`).
- **Source claim**: Part 1 of Theorem 7.1 assumes:
  1. $\mu^{(n)} \in \operatorname{int}(\Theta)$,
  2. $R^{(n)}(y, \mu^{(n)}) \xrightarrow{\mathbb{P}} 0$,
  3. $\sup_{\theta \in \Theta} \|\frac{1}{n}\nabla_\theta \ln p(y \mid \theta) + \nabla_\theta D_{\mathrm{KL}}(p(\cdot \mid \theta_0) \| p(\cdot \mid \theta))\| \xrightarrow{\mathbb{P}} 0$,
  4. $\inf_{d(\theta, \theta_0) \ge \varepsilon} \|-\nabla_\theta D_{\mathrm{KL}}(p(\cdot \mid \theta_0) \| p(\cdot \mid \theta))\| > 0$ for all $\varepsilon > 0$,
  5. $\nabla_\theta \int \ln p(y \mid \theta)\, p(y \mid \theta_0)\,dy = \int \nabla_\theta \ln p(y \mid \theta)\, p(y \mid \theta_0)\,dy$.

  Part 2 asserts that if, in addition, $\sqrt{n} R^{(n)}(y, \mu^{(n)}) \xrightarrow{\mathbb{P}} 0$,
  the Fisher information matrix $\mathcal{I}(\theta_0)$ exists and is invertible, and the
  derivative-integral interchange identities of Eq. (44) (lines 695–698) hold at $\theta_0$, then
  $$\sqrt{n}(\mu^{(n)} - \theta_0) \xrightarrow{d} \mathcal{N}(0, \mathcal{I}(\theta_0)^{-1}).$$
- **Note**: Even for a $C^3$ positive joint density $p(y, \theta)$ satisfying
  Conditions 1–5 globally on $\Theta = \mathbb{R}$, $\sqrt{n} R^{(n)}(y, \mu^{(n)}) \xrightarrow{\mathbb{P}} 0$,
  invertible $\mathcal{I}(\theta_0)$, **both** the literal and intended second Fisher interchange
  identities $\partial_\theta^2 \int p = \partial_\theta \int \partial_\theta p = \int \partial_\theta^2 p$
  of Eq. (44) globally on $\mathbb{R}$, and
  $\mathcal{I}(\theta_0) = -\mathbb{E}_{\theta_0}[\partial_\theta^2 \ln p(Y \mid \theta_0)] = 1$,
  the stated hypotheses do not guarantee a local Lipschitz / stochastic equicontinuity bound on
  the empirical score around $\theta_0$ (invoked in the proof at line 1990 via Theorem 5.21 of
  van der Vaart (2000)), nor differentiability of $\Psi(\theta)$ at $\theta_0$ with
  $D\Psi(\theta_0) = -\mathcal{I}(\theta_0)$. In fact, a $C^3$ non-regular shrinking-scale
  perturbation can make the Variational Laplace / MAP estimator super-efficient
  ($\sqrt{n}(\mu^{(n)} - \theta_0) \xrightarrow{\mathbb{P}} 0$), refuting asymptotic convergence to
  $\mathcal{N}(0, \mathcal{I}(\theta_0)^{-1})$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2507_17697.erratum_varlaptheorem_part2_counterexample`
    (`GeneralVariationalLaplaceCounterexampleDisproof.lean`, built across the five
    `GeneralVariationalLaplaceCounterexample*` modules): constructs an explicit $C^3$ family of
    probability densities `ceModel` on $\mathbb{R} \times \mathbb{R}$ with
    $q_Y(\theta, y) = \phi_0(y) + \varepsilon\,\chi(\theta)\,\mathrm{ceBump}(y / |\theta|^{3/2})$
    at $\theta_0 = 0$, a smooth quadratic log-prior `ceLogPrior`, and a Borel-measurable global
    Variational Laplace / MAP maximizer `μ_ce` satisfying **every** standing and local hypothesis
    of Theorem 7.1 Part 1 and Part 2
    (`Papers.arxiv_2507_17697.varlaptheorem_ce_standing_witness`), including both literal and
    intended Eq. (44) globally on $\mathbb{R}$ and
    $\mathcal{I}(0) = -\mathbb{E}_{P_0}[\partial_\theta^2 \ln p(Y \mid 0)] = 1$, yet
    $\sqrt{n}(\mu_{\mathrm{ce}}^{(n)} - 0) \xrightarrow{\mathbb{P}} 0$
    (`Papers.arxiv_2507_17697.isLittleOP_sqrt_μ_ce`), so $\sqrt{n}(\mu_{\mathrm{ce}}^{(n)} - 0)$
    does not converge in distribution to $\mathcal{N}(0, 1)$.
- **Repair & downstream impact**:
  - Part 1 (consistency) holds as stated and is proved in `GeneralVariationalLaplace.lean` as
    `Papers.arxiv_2507_17697.varlaptheorem_consistency` and
    `Papers.arxiv_2507_17697.varlaptheorem_consistency_of_envelope`.
  - Part 2 is amended in `Papers.arxiv_2507_17697.varlaptheorem_asymptotic_efficiency`
    (`GeneralVariationalLaplace.lean`) by explicitly adding the Fréchet derivative identity
    $D\Psi(\theta_0) = -\mathcal{I}(\theta_0)$ and shrinking-neighborhood stochastic equicontinuity
    of the centered empirical score process (matching Theorem 5.21 of van der Vaart (2000)), with a
    joint non-vacuity witness `Papers.arxiv_2507_17697.exists_general_vl_coupled_gaussian_witness`.
  - All downstream applications in the paper — including the natural exponential family derivations
    (`thesis.tex:2006-2176`) — satisfy these strengthened hypotheses automatically and are proved in
    `ExponentialFamilyProp4.lean` and `ExponentialFamilyAsymptotics.lean`
    (`Papers.arxiv_2507_17697.prop4_expFam`,
    `Papers.arxiv_2507_17697.varlaptheorem_expFam_consistency`,
    `Papers.arxiv_2507_17697.varlaptheorem_expFam_asymptotic_efficiency`).

## Source & Attribution

- **Title**: *Frequentist Asymptotics of Variational Laplace*
- **Author(s)**: Janis Keck
- **Copyright**: Copyright © 2025 Janis Keck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17697v1 (`arXiv:2507.17697v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This formalization covers every compiled mathematical definition, construction, lemma, proposition,
theorem, and derivation authored in `thesis.tex`, together with explicit counterexamples and
adjusted formulations for three repairable discrepancies discovered during formalization
(documented in [Formalization Notes](#formalization-notes)).

- **Auxiliary Appendix C textbook theorems (van der Vaart 2000; Etemadi 1981)**: Appendix C
  (*Auxiliary Material*, `thesis.tex:2736-2786`) recalls standard textbook theorems — Continuous
  Mapping (Theorem C.1), Slutsky's Lemma (Theorem C.2), Strong Law of Large Numbers (Theorem C.3),
  Multivariate Central Limit Theorem (Theorem C.4), M-estimator consistency (Theorem C.5), and
  Z-estimator consistency and asymptotic normality (Theorem C.6) — as background. Their formalized
  counterparts are provided in `Mathlib`, `TauCeti`, and `PaperLib`
  (`PaperLib.Statistics.Asymptotic.MEstimator`,
  `PaperLib.Statistics.Asymptotic.UniformSLLN`,
  `PaperLib.Probability.CentralLimitTheorem.MultivariateDelta`,
  `PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`, `TauCeti.Probability.StrongLaw`)
  and used directly throughout the paper proofs.
- **Canonical carriers**: Built directly on `Mathlib`, `TauCeti`, and `PaperLib` carriers
  (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.multivariateGaussian`,
  `MeasureTheory.Measure.infinitePi`, `InformationTheory.klDiv`, `MeasureTheory.tvDist`,
  `ProbabilityTheory.TendstoInDistribution`, `TauCeti.covMatrix`, `PaperLib` Lambert $W$,
  exponential families, Gaussian KL divergence, log-det derivatives, multivariate delta/Slutsky
  theorems, M-estimator consistency, and Hájek–Le Cam LAN/regularity).
- **Empirical simulation plots (Section 8)**: The figures `nonlinearplot_{0,1,2}.pdf`,
  `theta_convergence.pdf`, `lambda_convergence.pdf`, `dist_{theta,lambda}.pdf`, and
  `densities.pdf` are numerical Monte Carlo illustrations of the paper's theoretical models. The
  underlying nonlinear models ($f(\theta) = e^\theta$, $\theta^3$, $e^{2\theta} + \theta^3$) and
  linear model parameter configuration ($a = 3$, $\theta_0 = 2$, $\lambda_0 = 2$, $m = 1$, $s = 1$)
  are formally verified to satisfy the paper's theorems in
  `singleParam_simulation_models_consistent` and `linear_simulation_model_witness`.

## Module Map

Root import: `Papers/arxiv_2507_17697.lean` (exports all 22 leaf modules under
`namespace Papers.arxiv_2507_17697`).

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `AuxFoundations.lean` | Section 2, Appendix A, Appendix C | `IsLittleOP`, `IsBigOP`, `lambertW_exp_linear_unique` (Lemma C.1), `isLittleOP_div_add_nonneg` (Lemma A.1), matrix trace/log-det derivatives, Gaussian quadratic expectations and differential entropy, ELBO–KL identity (Eq. (7)), uniform test consistency. |
| `UnderdispersionAndNonEquivalence.lean` | Section 6, Appendices (Entropy, Non-Equivalence, Disambiguation) | Optimal diagonal Gaussian KL approximation (`optDiagCov`), entropy underdispersion (Eq. (61)), exact Gaussian VI vs. MAP non-equivalence for $y \mid \theta \sim \mathcal{N}(e^\theta, 1)$, completing-the-square & conjugate Gamma disambiguation. |
| `SingleParameterModel.lean` | Section 4.1, Section 7.1, Appendix A, Section 8 | Single-parameter nonlinear transform model, Gauss–Newton updates, `prop1_map_consistent` & `prop1_mle_gap_isLittleOP` (Proposition 1), `prop2_singleParam_map_consistent` & `prop2_singleParam_logJoint_map_consistent` (Proposition 2), Note 2 counterexamples, simulation model witnesses. |
| `TotalVariationLemma.lean` | Appendix A (Lemma A.2) | Paper TV norm (`paperTVDist`), Pinsker bounds, Gaussian TV convergence, repaired `totalvariationconvergencelemma_repaired` (under LAN + local regularity), Note 1 sign-flipped Hodges counterexamples (`erratum_totalvariationconvergencelemma_counterexample`, `_multivariate_counterexample`). |
| `LinearModelUpdates.lean` | Section 4.2, Appendix A | Variational Laplace update equations (Eq. (38)), `IsLinearVLFixedPoint`, `linearFisherInfo`, `linearFisherInfoInv`, universal fixed-point existence. |
| `LinearModelConsistency.lean` | Section 7.2, Appendix A (Proposition 3) | Lambert $W$ asymptotic argument limit, sample-moment strong laws, $O_P(1)$ bounds, `prop3_linear_vl_consistent` (Proposition 3). |
| `LinearModelRatesAndDirac.lean` | Section 7.2, Appendix A | Rescaled variance limits $n \sigma_\theta^{(n)} \to_P e^{\lambda_0}/a^2$ and $n \sigma_\lambda^{(n)} \to_P 2$, weak convergence to the Dirac mass at $(\theta_0, \lambda_0)$. |
| `LinearModelAsymptotics.lean` | Section 7.2, Appendix A (Proposition 4) | Score stochastic equicontinuity, Bahadur representation `linear_vl_bahadur_representation`, `prop_asymptotic_efficiency_linear` (Proposition 4). |
| `LinearModelExactVI.lean` | Section 7.2, Appendix A | Exact mean-field Gaussian VI joint density, posterior, exact ELBO, KL minimization equivalence, fixed-point existence, initial $O_P(1)$ and $\mu_\theta$/$\sigma_\lambda$ asymptotics. |
| `LinearModelExactVIAsymptotics.lean` | Section 7.2, Appendix A | Exact Gaussian VI consistency, rescaled covariance limits, Bahadur representation `linear_exact_vi_bahadur_representation`, `linear_exact_vi_asymptotic_efficiency`. |
| `LinearModelTotalVariation.lean` | Section 6, Section 7.2 (Eq. (58), Proposition 5) | Optimal diagonal Fisher-inverse Gaussian (`klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_le`), `prop_variationconvergence_linear`, `prop_variationconvergence_linear_of_kl_minimizer`, and LAN-based TV convergence. |
| `LinearModelSelectors.lean` | Section 7.2, Section 8 | Measurable fixed-point selectors (`exists_measurable_linearVLFixedPoint`, `exists_measurable_linearExactGaussianMinimizer`), joint full-asymptotics witness, and linear simulation parameter witness. |
| `GeneralVariationalLaplace.lean` | Section 7.3, Appendix A | Modified energy, `prop4_varlap_limit_eq_true` (Proposition 6), block updates, `varlaptheorem_consistency` & `varlaptheorem_consistency_of_envelope` (Theorem 7.1 Part 1), repaired `varlaptheorem_asymptotic_efficiency` & `_of_eventually_interior` (Theorem 7.1 Part 2), `asymptotic_covariance_of_det_ne_zero`, `asymptotic_covariance_posDef`, non-vacuity witness. |
| `GeneralVariationalLaplaceCounterexampleModel.lean` | Section 7.3 (Note 3) | Explicit $C^3$ counterexample family (`bump4`, `ceBump`, `smoothstep3`, `cutoffChi`, `ceScale`, `qY`, `pJoint`, `ceModel`) and product probability measures `P0_single`, `P0_prod`, `P0_inf`. |
| `GeneralVariationalLaplaceCounterexampleDerivs.lean` | Section 7.3 (Note 3) | Exact score/Hessian calculus and verification of both literal and intended Eq. (44) (`fisherconditions_first`, `fisherconditions_second`, `integral_d2pJoint_eq_zero`). |
| `GeneralVariationalLaplaceCounterexampleBounds.lean` | Section 7.3 (Note 3) | Shrinking-scale score bounds, $L^2$ integrability of the score, zero score mean, Fisher information $\mathcal{I}(0) = 1$, and $-\mathbb{E}_{P_0}[\partial_\theta^2 \ln p(Y \mid 0)] = 1$. |
| `GeneralVariationalLaplaceCounterexample.lean` | Section 7.3 (Note 3) | Population score $\Psi$ (`cePsi`), well-separatedness (Cond 4), KL gradient interchange (Cond 5), uniform score convergence on $\mathbb{R}$ (Cond 3). |
| `GeneralVariationalLaplaceCounterexampleDisproof.lean` | Section 7.3 (Note 3) | Measurable global VL/MAP maximizer `μ_ce`, joint standing-hypothesis witness `varlaptheorem_ce_standing_witness`, super-efficiency `isLittleOP_sqrt_μ_ce`, and Note 3 disproof `erratum_varlaptheorem_part2_counterexample`. |
| `ExponentialFamilyCalculus.lean` | Appendix (Exponential Families) | Natural exponential family domain, cumulant function, log-likelihood, mean and covariance maps, gradient/Hessian/smoothness identities. |
| `ExponentialFamilyVL.lean` | Appendix (Exponential Families) | KL divergence as Bregman divergence, strict convexity, Fisher information identity, identifiability–PosDef equivalence, block-partitioned Hessian. |
| `ExponentialFamilyProp4.lean` | Appendix (Exponential Families) | Uniform convergence of block trace terms and modified energy, `prop4_expFam` (verification of Proposition 6 on compact subsets of the natural parameter domain). |
| `ExponentialFamilyAsymptotics.lean` | Appendix (Exponential Families) | Uniform score convergence, $O(n^{-1})$ VL remainder bound, `varlaptheorem_expFam_consistency`, `varlaptheorem_expFam_asymptotic_efficiency`, and concrete 1D Gaussian witness `exists_expFam_vl_witness`. |

## Claim-to-Formalization Correspondence

| Source Claim (`thesis.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2507_17697.*`) | Notes |
| --- | --- | --- |
| Eq. (7) (L290) | `log_evidence_eq_elbo_add_klDiv` | Exact ELBO–KL identity |
| Eq. (61) (L845), Appendix (Entropy Underdispersion, L2594) | `klDiv_multivariateGaussian_optDiagCov_le`, entropy underdispersion theorems in `UnderdispersionAndNonEquivalence` | Strict underdispersion for non-diagonal $\Sigma$ |
| Appendix (VI vs. MAP Non-Equivalence, L2649) | Exact ELBO & VI ≠ MAP theorems in `UnderdispersionAndNonEquivalence` | $y \mid \theta \sim \mathcal{N}(e^\theta, 1)$ |
| Proposition 1 (L900), MLE–MAP criterion gap (L1254) | `prop1_map_consistent`, `prop1_mle_gap_isLittleOP`, `prop1_gaussian_location_witness` | General MAP consistency |
| Proposition 2 (L911) | `prop2_singleParam_map_consistent`, `prop2_singleParam_logJoint_map_consistent` | Proof repaired (Note 2; see `## Formalization Notes`) |
| Proposition 3 (L931) | `prop3_linear_vl_consistent`, `exists_measurable_linearVLFixedPoint` | Linear model VL consistency |
| Proposition 4 (L937) | `prop_asymptotic_efficiency_linear`, `linear_exact_vi_asymptotic_efficiency` | Both VL and exact Gaussian VI |
| Proposition 5 (L961), Eq. (58) (L824) | `prop_variationconvergence_linear`, `prop_variationconvergence_linear_of_kl_minimizer`, `linear_vl_paperTVDist_optimalGaussian_of_hasLAN_isLittleOP` | Uses repaired TV lemma & direct Bahadur equivalence |
| Lemma A.2 (L1873) | `totalvariationconvergencelemma_repaired` (repair), `erratum_totalvariationconvergencelemma_counterexample` (disproof) | Repaired with LAN + local regularity (Note 1; see `## Formalization Notes`) |
| Proposition 6 (L991) | `prop4_varlap_limit_eq_true`, `prop4_expFam` | General VL limit & exponential family specialization |
| Theorem 7.1 (L1015) | `varlaptheorem_consistency`, `varlaptheorem_asymptotic_efficiency` (repair), `erratum_varlaptheorem_part2_counterexample` (disproof), `varlaptheorem_expFam_consistency`, `varlaptheorem_expFam_asymptotic_efficiency` | Part 2 repaired with derivative-at-$\theta_0$ & equicontinuity hypotheses (Note 3; see `## Formalization Notes`) |
| Section 7.3 asymptotic covariance (L1059) | `asymptotic_covariance_of_det_ne_zero`, `asymptotic_covariance_posDef` | Rescaled block covariance limit |
| Lemma A.1 (L1563), Lemma C.1 (L2911) | `isLittleOP_div_add_nonneg`, `lambertW_exp_linear_unique` | Auxiliary lemmas in `AuxFoundations` |
| Appendix C: Theorems C.1–C.6 (L2736–2786) | Textbook background in `Mathlib`, `TauCeti`, `PaperLib` | `MEstimator`, `UniformSLLN`, `MultivariateDelta`, `PolyaSlutsky` |
