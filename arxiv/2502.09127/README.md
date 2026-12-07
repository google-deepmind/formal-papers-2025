# Universal Criterion for Selective Outcomes under Stochastic Resetting

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** *Universal criterion for selective outcomes under stochastic resetting*
- **Authors:** Suvam Pal, Leonardo Dagdug, Dibakar Ghosh, Denis Boyer, Arnab Pal
- **Reference:** `arXiv:2502.09127v2` ([https://arxiv.org/abs/2502.09127](https://arxiv.org/abs/2502.09127)); published in *Phys. Rev. E* **112**, 034116 (2025), DOI: [10.1103/p3yc-kmt1](https://doi.org/10.1103/p3yc-kmt1)
- **Umbrella Module:** `Papers.arxiv_2502_09127` (`Papers/arxiv-2502.09127.lean`)

## Overview

This package formalizes all definitions, renewal identities, asymptotic expansions, universal optimization criteria, trade-off phase diagrams, preferential biasing rules, Fokker–Planck Green's function calculations, and probabilistic Brownian-motion exit derivations of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`).

Specifically:

1. **General Multi-Outcome Renewal Formalism (Section 2.1, Appendix A):**
   - Multi-outcome and set-conditioned survival probabilities, exit/splitting probabilities $\epsilon_r^\sigma$, probability currents $J_r^\sigma$, and conditional/unconditional first-passage Laplace transforms (`ResettingObservables`).
   - Canonical Poisson-resetting renewal space on $\mathbb{N} \to \Omega_0 \times \mathbb{R}_{\ge 0}$ via `Measure.infinitePi` and `TauCeti.Probability.nnrealExpMeasure`, establishing the current and survival renewal equations (`Eqs. (3)`, `(4)`, `(9)`) and the Volterra Laplace-domain equivalence (`ResettingRenewal`, `ResettingProcess`).
   - Unconditional resetting MFPT $\langle T_r \rangle = \frac{1 - \widetilde{T}_0(r)}{r \widetilde{T}_0(r)}$ (`Eq. (11)`), convex-combination decomposition $\langle T_r \rangle = \sum_\sigma \epsilon_r^\sigma \langle T_r^\sigma \rangle$ (`Eq. (8)`), and the logarithmic-derivative identity $\langle T_r^\sigma \rangle = \langle T_r \rangle + \partial_r \ln(\widetilde{T}_0(r) / \widetilde{T}_0^\sigma(r))$ (`Eq. (10)`, Appendix A) (`ResettingMFPT`).

2. **Universal Criterion, Second-Order Expansion, Trade-Offs & Preferential Biasing (Sections 2.2–2.4, Appendix B, Fig. 1):**
   - Small-$r$ Taylor expansion $\langle T_{\delta r}^\sigma \rangle = \langle T_0^\sigma \rangle + a_1 \delta r + a_2 \delta r^2 + o(\delta r^2)$ (`Eq. (13)`, Appendix B) with $a_1 = \langle T_0^\sigma \rangle^2 [(\Lambda^\sigma)^2 - (CV^\sigma)^2]$ and exact $a_2$.
   - Universal conditional criterion $CV^\sigma > \Lambda^\sigma$ (`Eqs. (2)`, `(14)`), unconditional criterion $CV > 1$ (`Eq. (1)`), critical intersection line $(1, \Lambda_c^\sigma)$ (`Eq. (15)`), dynamical Regions I–IV (Section 2.3, Fig. 1(c)), and outcome- and set-conditioned preferential biasing (`Eq. (16)`, Section 2.4) (`UniversalCriterion`).

3. **One-Dimensional Diffusion in an Absorbing Interval $[0, l]$ under Resetting (Section 3, Appendices C–D, Figs. 2, 2-minus, 5):**
   - Fokker–Planck eigenfunction series density $\partial_t p_0 = D \partial_x^2 p_0$ (`Eq. (C1)`), Laplace-space Green's function $\widetilde{p}_0(x, s)$ with derivative jump $-1/D$, boundary fluxes (`Eq. (C2)`), and conditional/unconditional first-passage Laplace transforms (`Eqs. (C3)–(C4)`) with small-$s$ limits recovering all 1st and 2nd moments (`Eqs. (C5)–(C6)`) (`FokkerPlanckGreen`, `FokkerPlanckExit`).
   - Exact Brownian two-sided exit stopping time on filtered pre-Brownian motion (`IsFilteredPreBrownianReal`), splitting probabilities $u = x_0/l$ and $1 - u$ (Appendix C), martingale/optional-sampling Laplace transforms, 1st/2nd/3rd moment integrability and exact moments, CVs/thresholds (`Eq. (C7)`), and concrete witness on `stdWienerInfinitePi` and `gluedWienerProcess` (`BrownianExitBasics`, `BrownianExitLaw`, `BrownianExitMoments`, `BrownianExitCV`).
   - Closed-form resetting MFPTs $\langle T_r \rangle$, $\langle T_r^+ \rangle$, $\langle T_r^- \rangle$ (`Eqs. (17)–(19)`), exact cubic boundary equations $4 - 11u - 11u^2 + 19u^3 = 0$ and $1 - 24u + 46u^2 - 19u^3 = 0$ (`Eqs. (22)–(23)`) with certified decimal root enclosures $(0.318051, 0.318052)$, $(0.954427, 0.954428)$, $(0.0455723, 0.045573)$, $(0.681948, 0.681949)$, complete partition into Regions I–IV for both right exit (Section 3.2, Fig. 2) and left exit (Appendix D, Fig. 2-minus), preferential biasing intervals (Section 3.3, `Eq. (24)`, Fig. 5), and end-to-end dynamical speedup/prolongation theorems (`DiffusionObservables`, `DiffusionCriticalRoots`, `DiffusionPhaseDiagram`, `DiffusionResetMFPT`, `DiffusionResetting`, `DiffusionDynamicalCriteria`).

## Module Structure & Source Mapping

| Module | Source Reference (`clear-new-ms.tex`) | Key Formalized Declarations |
| --- | --- | --- |
| `ResettingObservables` | Sec. 2.1, `Eqs. (5)–(7)` | `uncondSurvival`, `uncondFPTLaplace`, `uncondSurvivalLT`, `exitProb`, `currentLaplace`, `condFPTLaplace`, `*Set`, `uncondSurvivalLT_eq` |
| `ResettingRenewal` | Sec. 2.1, `Eqs. (4), (8), (9)` | `resetStepMeasure`, `resetSpaceMeasure`, `resetCycleCount`, `resetExitTime`, `resetExitOutcome`, `currentLaplace_reset`, `exitProb_reset_eq`, `condFPTLaplace_reset` |
| `ResettingProcess` | Sec. 2.1, `Eq. (3)`, line 191 | `uncondSurvival_reset_eq`, `uncondSurvivalLT_reset`, `currentDensity_renewal_laplace`, `currentDensity_renewal_laplace_eq`, `exists_resettingProcess_witness` |
| `ResettingMFPT` | Sec. 2.1, `Eqs. (10)–(11)`, App. A | `uncondMFPT`, `uncondMoment`, `condMFPT`, `condMoment`, `uncondMFPT_reset_eq`, `uncondMFPT_reset_eq_sum`, `condMFPT_reset`, `condMFPT_reset_eq` |
| `UniversalCriterion` | Secs. 2.2–2.4, `Eqs. (1)–(2), (13)–(16)`, App. B, Fig. 1 | `uncondCV`, `condCV`, `condThreshold`, `condThresholdCrit`, `hasDerivWithinAt_condMFPTResetCurve_zero`, `isLittleO_condMFPTResetCurve_taylor_two`, `condMFPT_reset_lt_of_condThreshold_lt_condCV`, `universalRegionI_dynamical`..`universalRegionIV_dynamical`, `preferentialBias_outcome`, `preferentialBias_set_favor`, `preferentialBias_set_both` |
| `FokkerPlanckGreen` | App. C, `Eqs. (C1)–(C2)` | `ExitSide`, `fpDensity`, `fpDensity_pde`, `fpGreenLaplace`, `fpGreenLaplace_deriv_jump`, `fpRightCurrentLaplace`, `fpLeftCurrentLaplace`, `fpGreenLaplace_right_flux`, `fpGreenLaplace_left_flux` |
| `FokkerPlanckExit` | App. C, `Eqs. (C3)–(C6)` | `fpRightCondLaplace`, `fpLeftCondLaplace`, `fpUncondLaplace`, `tendsto_fpRightCurrentLaplace_zero`, `tendsto_one_sub_fpRightCondLaplace_div`, `tendsto_fpRightCondLaplace_secondMoment_quot` |
| `DiffusionObservables` | Sec. 3, `Eqs. (20)–(21)`, App. C | `diffUncondMean`, `diffUncondSecondMoment`, `diffRightMean`, `diffRightSecondMoment`, `diffLeftMean`, `diffLeftSecondMoment`, `diffUncondCV`, `diffRightCondCV`, `diffRightThreshold`, `diffLeftCondCV`, `diffLeftThreshold`, `diffUncondCritMinus`, `diffUncondCritPlus`, `one_lt_diffUncondCV_iff` |
| `DiffusionCriticalRoots` | Sec. 3.1, `Eqs. (22)–(23)` | `rightBoundaryPoly`, `leftBoundaryPoly`, `rightCrit₁`, `rightCrit₂`, `leftCrit₁`, `leftCrit₂`, `rightCrit₁_bounds`, `rightCrit₂_bounds`, `leftCrit₁_bounds`, `leftCrit₂_bounds`, `crit_ordering` |
| `DiffusionPhaseDiagram` | Secs. 3.2–3.3, `Eq. (24)`, App. D, Figs. 2, 2-minus, 5 | `PhaseRegion`, `rightRegion`, `leftRegion`, `rightRegionI_iff`..`rightRegionIV_iff`, `leftRegionI_iff`..`leftRegionIV_iff`, `preferRightOverLeft_iff`, `preferLeftOverRight_iff`, `rightRegion_partition`, `leftRegion_partition` |
| `DiffusionResetMFPT` | Sec. 3, `Eqs. (17)–(19)` | `diffResetUncondMFPT`, `diffF`, `diffResetRightMFPT`, `diffResetLeftMFPT`, `diffResetUncondMFPT_eq_inv_cosh`, `diffResetUncondMFPT_add_deriv_eq_right`, `diffResetUncondMFPT_add_deriv_eq_left`, `tendsto_diffResetRightMFPT_zero` |
| `BrownianExitBasics` | App. C (Brownian exit stopping time) | `diffusedPath`, `upperExitTime`, `lowerExitTime`, `intervalExitTime`, `intervalExitTimeNNReal`, `intervalExitOutcome`, `isStoppingTime_intervalExitTime`, `prob_intervalExitTime_lt_top` |
| `BrownianExitLaw` | App. C, `Eqs. (C2)–(C4)` | `probReal_intervalExitOutcome_right`, `probReal_intervalExitOutcome_left`, `integral_exp_neg_mul_intervalExitTime_right`, `integral_cond_right_exp_neg_mul_intervalExitTime`, `integral_exp_neg_mul_intervalExitTime` |
| `BrownianExitMoments` | App. C, `Eqs. (C5)–(C6)` | `integrable_intervalExitTimeNNReal`, `integral_intervalExitTimeNNReal`, `integrable_sq_intervalExitTimeNNReal`, `integral_sq_intervalExitTimeNNReal`, `integrable_cube_intervalExitTimeNNReal`, `integral_cond_right_intervalExitTimeNNReal`, `integral_sq_cond_right_intervalExitTimeNNReal` |
| `BrownianExitCV` | App. C, `Eq. (C7)` | `cv_intervalExitTimeNNReal`, `cond_right_cv_intervalExitTimeNNReal`, `cond_right_threshold_intervalExitTimeNNReal`, `cond_left_cv_intervalExitTimeNNReal`, `cond_left_threshold_intervalExitTimeNNReal`, `exists_gluedWiener_intervalExit_witness` |
| `DiffusionResetting` | Sec. 3, `Eqs. (17)–(19)`, App. D | `brownian_uncondMFPT_reset_eq`, `brownian_rightMFPT_reset_eq`, `brownian_leftMFPT_reset_eq`, `brownian_exitProb_reset_right`, `brownian_uncondMFPT_reset_eq_convex_comb`, `tendsto_brownian_rightMFPT_reset_zero`, `exists_diffusionResetting_wiener_witness` |
| `DiffusionDynamicalCriteria` | Secs. 3.1–3.3, App. D, Figs. 2, 2-minus, 5 | `brownian_uncondCV_eq`, `brownian_right_condCV_eq`, `brownian_right_condThreshold_eq`, `diffusion_right_expedited`, `diffusion_right_prolonged`, `diffusion_rightRegionI_dynamical`..`diffusion_rightRegionIV_dynamical`, `diffusion_leftRegionI_dynamical`..`diffusion_leftRegionIV_dynamical`, `diffusion_preferRightOverLeft_dynamical`, `diffusion_preferLeftOverRight_dynamical`, `exists_diffusionDynamical_witness` |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Universal criterion for selective outcomes under stochastic resetting*
- **Author(s)**: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh, Denis Boyer, Arnab Pal
- **Copyright**: Copyright © 2025 Suvam Pal, Leonardo Dagdug, Dibakar Ghosh, Denis Boyer, Arnab Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09127 (`arXiv:2502.09127v2`); DOI: https://doi.org/10.1103/p3yc-kmt1; Phys. Rev. E 112, 034116, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
