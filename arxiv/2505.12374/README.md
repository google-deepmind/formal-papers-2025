# Lévy's Second Arcsine Law via the Ballot Theorem (`arXiv:2505.12374`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut H. Pitters, *Lévy's second arcsine law via the ballot theorem*,
`arXiv:2505.12374v1` (`main2.tex`).

## Scope & Verification

All definitions, propositions, theorems, remarks, and proofs in the paper are formalized inside
`namespace Papers.arxiv_2505_12374` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib` (`ProbabilityTheory.IsBrownianReal`, `ProbabilityTheory.IsPreBrownianReal`,
`TauCeti.Probability.arcsineMeasure`, `TauCeti.Probability.arcsinePDF`,
`TauCeti.Probability.uniformMeasure`, `TauCeti.orderStatistic`,
`TauCeti.Probability.asymmetricLaplaceMeasure`, `TauCeti.Probability.laplaceMeasure`,
`TauCeti.Probability.negativeBinomialWeightReal`, `TauCeti.Probability.IsPoissonRandomMeasure`,
`MeasureTheory.Measure.infinitePi`, and `ProbabilityTheory.uniformOn`). See
`## Formalization Notes` for a mathematical note on the non-zero drift occupation-time
moment statement in Remark 6 (`main2.tex:178-184`).

## Module Map

| Module | Contents & Main Declarations |
|:--- |:--- |
| `Papers/arxiv-2505.12374/Defs.lean` | Core carriers and API: `posIndicator`, `occupationTime` (Equation (1)), `unitOccupationTime` (bridged to `ContinuousMap.posOccupation`), `driftedBrownianMotion` (bridged to `ProbabilityTheory.driftedBrownian`), `driftParamKappa`, `driftSuccessProb`, `countedSequence`, `staysPositive`, `staysNonneg`, `walkPrefixSum`, `blackBallCount`, `blackBallHittingTime`, and `exists_continuous_measurable_modification_of_isBrownianReal`. |
| `Papers/arxiv-2505.12374/Ballot.lean` | **Theorem 2** (`bertrand_ballot_theorem`, `bertrand_ballot_theorem_toReal`, `bertrand_ballot_theorem_prefix`), the weak ballot theorem with ties (`weak_ballot_theorem`, `weak_ballot_theorem_toReal`, `weak_ballot_theorem_prefix`, `weak_ballot_prob_hitting_slice`, `weak_ballot_prob_hitting_slice_prefix`), the negative-binomial ballot sum `ballotMomentSum` and telescoping evaluation (`ballot_choose_step_identity`, `ballotMomentSum_half`, `telescoping_ballot_sum_zpow`), and the Beta/Gamma evaluation of the arcsine moments (`gamma_half_add_nat_div_pi_gamma`, `integral_pow_arcsineMeasure_eq_centralBinom`). |
| `Papers/arxiv-2505.12374/SamplingAndOrderStats.lean` | Brownian scaling of occupation time (`rescaledProcess`, `isPreBrownianReal_rescaledProcess`, `isBrownianReal_rescaledProcess`, `hasLaw_occupationTime_of_unitOccupationTime`), **Proposition 3** (`prop_sampling_bounded_measurable`, `prop_sampling_bounded_measurable_of_isBrownianReal`, `prop_sampling_occupation_time`, `prop_sampling_occupation_time_of_isBrownianReal`, `prop_sampling_occupation_time_prod`), and the First Step reduction to unit-rate Poisson arrival times via Pyke's uniform order statistics representation (`map_normalizedPartialSum_prod_last_pi_expMeasure`, `map_smul_gammaMeasure_prod_orderStatistics`, `first_step_vector_law_eq_rescaled_poisson_arrivals`, `first_step_persistence_eq_poisson_arrivals_of_isBrownianReal`, `first_step_persistence_rv_eq_poisson_arrivals_of_isBrownianReal`). |
| `Papers/arxiv-2505.12374/PoissonAndLaplace.lean` | The Second Step (part 1): Poisson random measure mark thinning (`isPoissonRandomMeasure_thinned_unit_intensity`, `indepFun_restrict_posMark_negMark`, `indepFun_map_fst_posMark_negMark`), hitting-time prefix-sum bounds (`walkPrefixSum_eq_of_blackBallHittingTime_eq_add`, `lt_of_blackBallHittingTime_eq_add_of_walkPrefixSum_nonneg`), and the Laplace / asymmetric-Laplace representation of Brownian increments at exponential times (Equation (3), `laplace_representation_zero_drift`, `map_sqrt_two_mul_driftedIncrementMeasure_zero`, `bind_expMeasure_gaussianReal_eq_driftedIncrementMeasure`, `map_expMeasure_prod_gaussianReal_eq_driftedIncrementMeasure`, `hasLaw_driftedBrownianMotion_sampled`, `integral_prob_driftedBrownianMotion_pos_eq_expMeasure_prod`). |
| `Papers/arxiv-2505.12374/BallotWalk.lean` | The Second Step (part 2): i.i.d. Rademacher colored-ball urn process on `Measure.infinitePi (fun _ : ℕ ↦ rademacherBiasMeasure p)`, the negative-binomial hitting-time law (`prob_blackBallHittingTime_eq_add`), the conditional weak ballot theorem given $\tau_m = m + w$ (`cond_prob_walkPrefixSum_nonneg_given_blackBallHittingTime`), the hitting-time survival formula (`infinitePi_walkPrefixSum_nonneg_upto_hittingTime`), and the ballot walk survival recurrence (`walkSurviveProb_self_eq_upto_hittingTime`). |
| `Papers/arxiv-2505.12374/ClockRace.lean` | The Second Step (part 3): memoryless exponential clock-race reduction to the Rademacher ballot walk (`expMeasure_prod_clockRace_eq_walk_survival`), evaluation via the weak ballot theorem (`expMeasure_prod_clockRace_eq_ballot_sum`, `expMeasure_prod_clockRace_driftParamKappa_eq_ballot_sum`), and the resulting drifted Brownian persistence integral (`integral_prob_driftedBrownianMotion_pos_eq_ballot_sum`). |
| `Papers/arxiv-2505.12374/ArcsineLaw.lean` | **Theorem 1** (Equation (2)) (`integral_unitOccupationTime_pow_eq_centralBinom`, `hasLaw_unitOccupationTime_arcsineMeasure`, `levy_second_arcsine_law`, `levy_second_arcsine_law_density_and_support`), Remark 6 analysis (`remark6_drifted_poisson_persistence_eq_ballot_sum`, `remark6_zero_drift_recovers_arcsine_moment`, `erratum_remark6_drifted_occupation_first_moment_lt`), and the concrete joint witness `levy_second_arcsine_law_gluedWienerProcess_witness`. |
| `Papers/arxiv-2505.12374.lean` | Top-level umbrella module re-exporting all submodules. |

## Formalization Notes

### Formalization notes for `arXiv:2505.12374v1`

This file records a mathematical discrepancy identified during the formalization of Helmut H.
Pitters, *Lévy's second arcsine law via the ballot theorem*, `arXiv:2505.12374v1`
(`main2.tex`).

### 1. Remark 6 (`main2.tex:178-184`): Scaling Step for Brownian Motion with Non-Zero Drift

- **Source location**: Remark 6 (`main2.tex:178-184`, displayed equation on line 181).
- **Claimed statement in the preprint**: For a fixed real number $\mu$ and Brownian motion with
  drift $B^{(\mu)}_t \coloneqq B_t + \mu t$, the $m$-th moment of the occupation time on $[0, 1]$
  is stated as
  $$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{\{B^{(\mu)}_t > 0\}} \, dt\right)^m\right] =
    p^m \sum_{w=0}^{m-1} (1 - p)^w \frac{m - w}{m} \binom{m + w - 1}{m - 1},$$
  where $\kappa \coloneqq (\sqrt{2 + \mu^2} - \mu) / \sqrt{2}$ and $p \coloneqq 1 / (1 + \kappa^2)$.
- **Mathematical issue**: The right-hand side is the exact persistence probability
  $\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\}$ of the drifted Brownian motion
  $B^{(\mu)}$ sampled at the arrival times $0 < T'_1 < \dots < T'_m$ of an independent unit-rate
  Poisson process (whose increments $B^{(\mu)}_{T'_k} - B^{(\mu)}_{T'_{k-1}}$ are i.i.d. asymmetric
  Laplace random variables distributed as $(\kappa^{-1} E'_1 - \kappa E''_1) / \sqrt{2}$). However,
  the First Step bridge (`main2.tex:118-121`) equating the uniform-sampling persistence probability
  $\mathbb{P}\{B^{(\mu)}_{U_1} > 0, \dots, B^{(\mu)}_{U_m} > 0\}$ with the Poisson-arrival
  persistence probability $\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\}$ relies
  on the scale invariance $(T'_{m+1})^{-1/2} B_{U_{(k)} T'_{m+1}} =_d (T'_{m+1})^{-1/2} B_{T'_k}$.
  When $\mu \ne 0$, the drift term $\mu t$ scales linearly rather than as $t^{1/2}$:
  $$B^{(\mu)}_{U_{(k)}} \ne_d
    (T'_{m+1})^{-1/2} B^{(\mu)}_{U_{(k)} T'_{m+1}} =_d
    (T'_{m+1})^{-1/2} \left(B_{T'_k} + \mu T'_k\right).$$
  Consequently, for $\mu \ne 0$, $\mathbb{E}[(\int_0^1 \mathbf{1}_{\{B^{(\mu)}_t > 0\}} \, dt)^m] =
  \mathbb{P}\{B^{(\mu)}_{U_1} > 0, \dots, B^{(\mu)}_{U_m} > 0\}$ does not equal
  $\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\}$.
- **Formalized counterexample**: In `Papers/arxiv-2505.12374/ArcsineLaw.lean`,
  `Papers.arxiv_2505_12374.erratum_remark6_drifted_occupation_first_moment_lt` (instantiated on
  `ProbabilityTheory.gluedWienerProcess` under `ProbabilityTheory.stdWienerInfinitePi` in
  `Papers.arxiv_2505_12374.levy_second_arcsine_law_gluedWienerProcess_witness`) proves that at
  $\mu = 1 / 2$ and $m = 1$,
  $$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{\{B^{(1/2)}_t > 0\}} \, dt\right)^1\right] \le
    \frac{1}{2} + \frac{3}{8\sqrt{2\pi}} < \frac{2}{3} = p(1/2).$$
- **Formalization**: In `Papers/arxiv-2505.12374/ArcsineLaw.lean`,
  `Papers.arxiv_2505_12374.remark6_drifted_poisson_persistence_eq_ballot_sum` proves the exact
  Poisson-sampled persistence formula for all $\mu \in \mathbb{R}$ and $m \ge 1$:
  $$\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\} =
    p(\mu)^m \sum_{w=0}^{m-1} (1 - p(\mu))^w \frac{m - w}{m} \binom{m + w - 1}{m - 1},$$
  and `Papers.arxiv_2505_12374.remark6_zero_drift_recovers_arcsine_moment` proves that at
  $\mu = 0$ this formula coincides with the occupation-time moment
  $\mathbb{E}[(\int_0^1 \mathbf{1}_{\{B_t > 0\}} \, dt)^m] = 2^{-2m} \binom{2m}{m}$.

## Source & Attribution

- **Title**: *Levy's second arcsine law via the ballot theorem*
- **Author(s)**: Helmut H. Pitters
- **Copyright**: Copyright © 2025 Helmut H. Pitters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12374 (`arXiv:2505.12374v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
