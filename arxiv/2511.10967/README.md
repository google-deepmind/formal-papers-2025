# Formalization of `arXiv:2511.10967v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Jingyi Zhang and James C. Spall,
*"Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm"*
(`arXiv:2511.10967v2`).

All proofs use only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
Every sound theoretical claim in Sections 2–4 and the density/ESS definitions in Section 5 are
formalized. Two claims in the source preprint—**Theorem 4.3** (`root.tex:489-519`) and the
**Section 1 counterexample claim** (`root.tex:71-78`)—are mathematically false as stated under
their own hypotheses; both are formally **refuted** under standard Lean axioms (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm*
- **Author(s)**: Jingyi Zhang, James C. Spall
- **Copyright**: Copyright © 2026 Jingyi Zhang, James C. Spall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10967 (`arXiv:2511.10967v2`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Coverage & Key Declarations |
| --- | --- |
| `Papers/arxiv_2511_10967.lean` | Umbrella re-exporting all modules in `namespace Papers.arxiv_2511_10967`. |
| `Defs.lean` | Section 2 setup: `IsProbDensity`, `IsTargetDensity`, `IsProposalDensity`, `IsSymmetric0`, `IsSymmetricAbout`, `IsSymmetricUnimodal0`, `IsSymmetricUnimodalAbout`, `rwProposal`, `mhAccept`, `overallAcceptProb`, `mhCondMean`, `mhUnitLagCov`. |
| `CovarianceFormula.lean` | Lemma 3.1 (`mhUnitLagCov_eq`, `mhUnitLagCov_eq_swap`, `mhUnitLagCov_rwProposal_of_symm`), Eq. (1)–(4), and Corollary 3.2 location invariance (`mhUnitLagCov_shiftedTarget_rwProposal`, `mhJointSecondMoment_shiftedTarget_rwProposal`). |
| `SymmetricUnimodal.lean` | Lemma 3.3 (`abs_mul_le_half_of_isSymmetricUnimodal0`, `ae_one_sub_four_mul_pos_of_isSymmetricUnimodal0`), Theorem 3.4 (`mhUnitLagCov_eq_four_mul_integral_Ioi`), and Theorem 3.5 (`one_ninth_targetVar_le_mhUnitLagCov_of_isSymmetric0`, `mhUnitLagCov_pos_of_isSymmetric0`, `mhUnitLagCov_pos_of_isSymmetricUnimodal`). |
| `OptimalDesign.lean` | Section 4.1 optimal design: `proposalWeight`, EVT existence (`exists_isMaxOn_proposalWeight_Ici`), Remark 4.1 log-concave hazard uniqueness (`monotoneOn_targetHazardRate_of_logConcave`, `existsUnique_first_order_condition_of_logConcave`), and Proposition 4.2 (`proposalMeasureObjective_twoPointProposalMeasure_eq_max`, `proposalObjective_lt_proposalWeightMax_of_isolated`, `tendsto_proposalObjective_bimodalGaussianDensity`, `sSup_proposalObjective_eq_proposalWeightMax`). |
| `HighDimensional.lean` | Section 4.2 & Section 5: `productTargetDensity`, `fisherInfo`, `avgFisherInfo`, Eq. (14) (`mhProductUnitLagCovMatrix_eq_sub_half_acceptedIncrementMatrix`), Weyl perturbation bound (`weyl_quadratic_lower_bound_leadingCovMatrix`, `eventually_diag_pos_and_posDef_leadingCovMatrix_add`), Roberts efficiency maximization (`existsUnique_robertsEfficiency_maximizer`), and Section 5 density families (`gaussianTarget`, `logisticTarget`, `ghsTarget`, `bimodalGaussianProposal`) and `effectiveSampleSize`. |
| `IntroCounterexample.lean` | Section 1 counterexample refutation: `introProposal`, `mhUnitLagCov_introProposal_zero_pos`, `continuous_mhUnitLagCov_introProposal`, `not_intro_cov_neg_for_all_c`. |
| `HighDimGaussianRW.lean` | Gaussian random-walk product proposal `gaussianRWProposalDensity`, Eq. (14) specialization (`mhProductUnitLagCovMatrix_gaussianRW_eq`), and unconditional positive definiteness for $d > \ell^2 / (2\sigma_{\min}^2)$ (`eventually_posDef_mhProductUnitLagCovMatrix`). |
| `HighDimStandardGaussian.lean` | Non-vacuity witness (`theorem43_hypotheses_nonvacuous`) and positive verification of Theorem 4.3 on i.i.d. standard Gaussian product targets (`gaussian_satisfies_theorem43`). |
| `HighDimRefutation.lean` | Oscillating-Gaussian counterexample `oscillatingGaussian` and disproofs of literal Theorem 4.3 (`eventually_oscillatingGaussian_remainder_le`, `not_theorem43_diagonal_remainder`, `not_theorem43_literal`). |

## Scope Notes

- **Section 5 (Numerical Study)** presents empirical Monte Carlo simulations (Figures 1–3 comparing
  ESS, unit-lag autocorrelation, and sample histograms across Gaussian, Logistic, and GHS targets)
  together with the explicit density formulas and ESS definition. The mathematical density families
  (including symmetry, unimodality, and closed-form CDFs for Gaussian and Logistic targets) and
  the ESS definition are formalized in `HighDimensional.lean`; the empirical simulation plots
  themselves are not formal theorems.
- **Section 6 (Concluding Remarks and Future Work)** is discursive prose with no additional
  mathematical claims.

## Formalization Notes

Source pinned to: Jingyi Zhang and James C. Spall, *"Autocovariance and Optimal Design for
Random Walk Metropolis-Hastings Algorithm"*, `arXiv:2511.10967v2`
(`root.tex`).

All disproofs below are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with every standing and local hypothesis intact.

### 1. Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`)

- **Claim in preprint**: For a sequence of strictly positive $C^2$ univariate densities $p_i$ with
  $\sigma_i^2 = \mathrm{Var}_{p_i}(X_i) \in (0, \infty)$,
  $m_i = \mathbb{E}_{p_i}[((\log p_i)'(X_i))^2] \in (0, \infty)$,
  $\mathbb{E}_{p_i}[|(\log p_i)'(X_i)|^3] < \infty$,
  $\mathbb{E}_{p_i}[|(\log p_i)''(X_i)|] < \infty$, and $\bar m_d = \frac{1}{d}\sum_{i=1}^d m_i \to \bar m \in (0, \infty)$,
  the stationary random-walk Metropolis chain for $\pi_d(\boldsymbol{X}) = \prod_{i=1}^d p_i(X_i)$
  with proposal $\boldsymbol{Z} \sim \mathcal{N}(\boldsymbol{0}, (\ell^2/d)\boldsymbol{I}_d)$
  ($\ell > 0$) has unit-lag covariance matrix
  $$\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1}) = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2) - \frac{\ell^2}{2d}\cdot 2\Phi\!\left(-\frac{\ell\sqrt{\bar m}}{2}\right)\boldsymbol{I}_d + \boldsymbol{R}_d$$
  with diagonal remainder entries $(R_d)_{ii} = o(d^{-1})$.
- **Issue**: The stated hypotheses impose moment and smoothness conditions *coordinatewise* for
  each fixed $i$, with no uniform regularity or uniform integrability across $i$ (such as
  uniformly bounded higher derivatives or an i.i.d. / uniformly regular triangular array
  assumption). Consequently, the acceptance probability $\mathbb{E}[\alpha(\boldsymbol{X}, \boldsymbol{X} + \boldsymbol{Z})]$
  need not converge to $2\Phi(-\ell\sqrt{\bar m}/2)$, and the diagonal remainder $(R_d)_{ii}$
  need not be $o(d^{-1})$.
- **Counterexample**: Consider the oscillating-Gaussian sequence
  $$p_i(x) \propto \exp\!\left(-\frac{x^2}{2} + \frac{\cos(\omega_i x)}{\omega_i}\right), \qquad \omega_i = 1000 \cdot 2^i,$$
  formalized as `Papers.arxiv_2511_10967.oscillatingGaussian 1000 i` in `HighDimRefutation.lean`, with $\ell = 2$.
  Each $p_i$ is symmetric about $0$, strictly positive, and $C^\infty$, with variance bounded
  uniformly below by $e^{-2/1000} > 0$, finite score moments $\mathbb{E}_{p_i}[((\log p_i)')^2]$
  and $\mathbb{E}_{p_i}[|(\log p_i)'|^3]$, finite $\mathbb{E}_{p_i}[|(\log p_i)''|]$, and
  average Fisher information converging to $\bar m = 3/2 \in (0, \infty)$. However, because
  $\sum_{i=0}^{d-1} 2 / \omega_i \le 1 / 250$ uniformly in $d$, the product density $\pi_d$ stays
  pointwise within $e^{\pm 1/250}$ of the standard Gaussian product density $\mathcal{N}(0, 1)^{\otimes d}$.
  Hence the accepted-increment rate tracks the Gaussian value (corresponding to $\bar m = 1$)
  rather than $\bar m = 3/2$, giving $d\,(R_d)_{00} \le -1/100$ for all sufficiently large $d$.
- **Formalized declarations**:
  - Disproof (existential form): `Papers.arxiv_2511_10967.not_theorem43_diagonal_remainder`
  - Disproof (negated universal form): `Papers.arxiv_2511_10967.not_theorem43_literal`
  - Asymptotic gap bound: `Papers.arxiv_2511_10967.eventually_oscillatingGaussian_remainder_le`
  - Joint non-vacuity of the hypotheses: `Papers.arxiv_2511_10967.theorem43_hypotheses_nonvacuous`
  - Positive verification on i.i.d. standard Gaussian product targets:
    `Papers.arxiv_2511_10967.gaussian_satisfies_theorem43`
  - Unconditional positive definiteness for $d > \ell^2 / (2\sigma_{\min}^2)$:
    `Papers.arxiv_2511_10967.eventually_posDef_mhProductUnitLagCovMatrix`
- **Downstream results not formalized**: None (no subsequent numbered theorem or corollary in
  `arXiv:2511.10967v2` depends on the $o(d^{-1})$ diagonal remainder; all sound high-dimensional
  results in Section 4.2—Eq. (14), the Weyl perturbation lower bound, unconditional positive
  definiteness for large $d$, and the Roberts efficiency criterion maximization—are formalized).

### 2. Section 1 Counterexample Claim (`root.tex:71-78`)

- **Claim in preprint**: For target density $\pi(x) = \mathcal{N}(0, 1)$ and proposal density
  $q_c(y \mid x) = \mathcal{N}(-cx, 2)$, the stationary unit-lag covariance $\mathrm{Cov}(X_t, X_{t+1})$
  is strictly negative for *all* $c \in (0, 1)$.
- **Issue**: At $c = 0$, the proposal $q_0(y \mid x) = \mathcal{N}(0, 2)$ is an independence
  sampler whose unit-lag covariance is strictly positive:
  $\mathrm{Cov}_0(X_t, X_{t+1}) = \mathbb{E}[X_t^2 (1 - r(X_t))] > 0$ because the rejection
  probability $1 - r(x)$ is strictly positive on a set of positive measure. By dominated
  convergence, $c \mapsto \mathrm{Cov}_c(X_t, X_{t+1})$ is continuous on $\mathbb{R}$, so
  $\mathrm{Cov}_c(X_t, X_{t+1}) > 0$ for all sufficiently small $c \in (0, 1)$.
  (Negative correlation does occur for larger $c$ closer to $1$, but not for all $c \in (0, 1)$.)
- **Formalized declarations** (in `IntroCounterexample.lean`):
  - Disproof: `Papers.arxiv_2511_10967.not_intro_cov_neg_for_all_c`
  - Strict positivity at $c = 0$: `Papers.arxiv_2511_10967.mhUnitLagCov_introProposal_zero_pos`
  - Continuity in $c$: `Papers.arxiv_2511_10967.continuous_mhUnitLagCov_introProposal`
- **Downstream results not formalized**: None.
