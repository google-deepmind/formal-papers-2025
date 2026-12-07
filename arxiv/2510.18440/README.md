# Performance of Modified Fractional Frequency Reuse Algorithm in Random Ultra Dense Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.18440v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Proposition 1, Equation (5) (`manuscript.tex`, lines 89–95)

- **Source location**: `manuscript.tex`, Section 2.1, Proposition 1,
  lines 89–95 (Equation 5), in `arXiv:2510.18440v1`.
- **Note**: In the displayed statement of Proposition 1, the cell-edge user (CEU)
  and cell-center user (CCU) classification probabilities for a given distance scenario $(r_1, r_2)$
  are printed as
  $$p_e = \frac{T L(r_2)}{1 + T L(r_2)} \qquad \text{and} \qquad p_c = 1 - p_e = \frac{L(r_1)}{1 + T L(r_2)},$$
  with $1$ in the first term of the denominator in place of $L(r_1)$. In the proof immediately
  following Proposition 1 (`manuscript.tex`, line 110, Equation 8) and in the integrand of
  Equation (10) in Proposition 2 (`manuscript.tex`, line 124), the paper derives and
  uses the denominator $L(r_1) + T L(r_2)$:
  $$p_e = 1 - \frac{L(r_1)}{L(r_1) + T L(r_2)} = \frac{T L(r_2)}{L(r_1) + T L(r_2)}, \qquad p_c = 1 - p_e = \frac{L(r_1)}{L(r_1) + T L(r_2)}.$$
  Whenever $L(r_1) \neq 1$ (which holds for every $r_1 > 0$ under the paper's stretched exponential
  path-loss model $L(r) = \exp(-\alpha r^\beta)$ with $\alpha, \beta > 0$) and $T, L(r_2) > 0$, the
  printed ratio $\frac{T L(r_2)}{1 + T L(r_2)}$ in Equation (5) does not equal the probability
  $\mathbf{P}\left(\frac{g_1 L(r_1)}{g_2 L(r_2)} < T\right) = \frac{T L(r_2)}{L(r_1) + T L(r_2)}$
  for independent unit-mean exponential random variables $g_1, g_2$, and the two printed expressions
  in Equation (5) sum to $\frac{L(r_1) + T L(r_2)}{1 + T L(r_2)} \neq 1$.
- **Lean counterexample and sharp amended statements**:
  - Amended definitions and probability identities (matching Equation 8 of the proof and
    Proposition 2, Equation 10):
    `Papers.arxiv_2510_18440.ceuClassProb`,
    `Papers.arxiv_2510_18440.ccuClassProb`,
    `Papers.arxiv_2510_18440.measureReal_isCEUGainRatio_eq`,
    `Papers.arxiv_2510_18440.measureReal_isCCUGainRatio_eq`,
    `Papers.arxiv_2510_18440.ceuClassProb_add_ccuClassProb`
    in `Papers/arxiv-2510.18440/SystemModel.lean`.
  - Formal counterexample theorems on genuine unit-mean exponential laws
    (`ProbabilityTheory.expMeasure 1`) and stretched exponential path loss
    (`stretchedPathLoss (1 / 100) (3 / 2)` at $r_1 = 1, r_2 = 2, T = 1$):
    `Papers.arxiv_2510_18440.ceuClassProb_ne_printedEq5_of_ne_one`,
    `Papers.arxiv_2510_18440.measureReal_isCEUGainRatio_ne_printedEq5`, and
    `Papers.arxiv_2510_18440.printedEq5_sum_ne_one_of_ne_one` in
    `Papers/arxiv-2510.18440/SystemModel.lean`, instantiated on the concrete network scenario in
    `Papers.arxiv_2510_18440.intended_domain_nonvacuity_witness` in
    `Papers/arxiv-2510.18440/PerformanceAnalysis.lean`.

## Source & Attribution

- **Title**: *Performance of Modified Fractional Frequency Reuse Algorithm in Random Ultra Dense Networks*
- **Author(s)**: Bach Hung Luu, Samuel Harry Gardner, Sinh Cong Lam, Trong Minh Hoang
- **Copyright**: Copyright © 2025 Bach Hung Luu, Samuel Harry Gardner, Sinh Cong Lam, Trong Minh Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18440 (`arXiv:2510.18440v1`); The 4th International Conference on Intelligence of Things 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical models, definitions, propositions, and analytical
identities of `arXiv:2510.18440v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems or conjecture axioms:

1. **Planar Poisson Point Process and Joint Nearest-Neighbor Distance Law (Section 2,
   Equation 1)**:
   - Homogeneous planar Poisson Point Process on `Plane2D = EuclideanSpace ℝ (Fin 2)` with
     nearest- and second-nearest-base-station distances (`nearestBSDist`, `secondNearestBSDist`),
     spherical contact distribution `1 - \exp(-\pi \lambda r^2)`
     (`toReal_sphericalContact_planar_ppp`), and Rayleigh marginal density
     `2 \pi \lambda r_1 \exp(-\pi \lambda r_1^2)` (`nearestDistPDF`).
   - Joint probability density function `f(r_1, r_2) = (2\pi\lambda)^2 r_1 r_2 \exp(-\pi\lambda r_2^2)`
     on `0 < r_1 < r_2` (`jointNearestDistRawPDF`, `jointNearestDistPDF`), its inner integral over
     `r_2 \in (r_1, \infty)` recovering `nearestDistPDF` (`integral_jointNearestDistRawPDF_Ioi`),
     normalization of the double integral to `1` (`iteratedIntegral_jointNearestDistRawPDF`), the
     induced probability measure `jointNearestDistMeasure`
     (`isProbabilityMeasure_jointNearestDistMeasure`), and the full planar PPP joint law theorem
     (`hasLaw_nearestBSDist_secondNearestBSDist`).
2. **Modified Fractional Frequency Reuse Classification (Section 2.1,
   Equations 2–11, Propositions 1–3)**:
   - Broadcast-channel SINRs `S_1, S_2` (`broadcastSINR`, Equation 2) and equivalence of the
     signal-ratio criterion `S_1 / S_2 < T` (Equation 3) with the channel-gain path-loss ratio
     criterion `g_1 L(r_1) / (g_2 L(r_2)) < T` (Equation 4) for `P \neq 0` and
     `I + \sigma^2 \neq 0` (`isCEUSignalRatio_broadcastSINR_iff`).
   - **Proposition 1** (Equations 5–8): scenario cell-edge user (CEU) and cell-center user (CCU)
     classification probabilities `p_e = T L(r_2) / (L(r_1) + T L(r_2))` (`ceuClassProb`) and
     `p_c = 1 - p_e = L(r_1) / (L(r_1) + T L(r_2))` (`ccuClassProb`), proved for independent
     unit-mean exponential channel power gains `g_1, g_2` (`ProbabilityTheory.expMeasure 1`) via the
     exponential Laplace transform `\mathbf{E}[\exp(-g_2 s)] = 1 / (1 + s)`
     (`integral_exp_neg_mul_expMeasure_one`, `one_sub_integral_exp_neg_mul_expMeasure_one`,
     `measureReal_isCEUGainRatio_eq`, `measureReal_isCCUGainRatio_eq`). See `## Formalization Notes` for the
     formalized statement discrepancy regarding the printed denominator `1 + T L(r_2)` in
     Equation (5) versus `L(r_1) + T L(r_2)` in Equation (8) and Proposition 2.
   - Simultaneous CEU and CCU transmitting base-station densities `\lambda_e = \lambda p_e` and
     `\lambda_c = \lambda p_c` (`ceuBSDensity`, `ccuBSDensity`, `ceuBSDensity_add_ccuBSDensity`,
     Equation 9) together with independent thinning of a marked planar PPP into
     independent CEU and CCU Poisson Point Processes (`planar_ppp_thinning_ceu_ccu`).
   - **Proposition 2** and **Equation (10)**: unconditional CEU and CCU classification
     probabilities `\overline{p}_e` (`overallCEUClassProb`) and
     `\overline{p}_c = 1 - \overline{p}_e` (`overallCCUClassProb`) across all network scenarios,
     proved equal to the expectation of `p_e(r_1, r_2)` under `jointNearestDistMeasure`, to the
     unconditional event probability on the joint distance-and-fading product space, and directly
     on a homogeneous planar PPP (`overallCEUClassProb_eq_integral_jointNearestDistMeasure`,
     `measureReal_overall_isCEUGainRatio_eq`, `measureReal_overall_isCEUGainRatio_planar_ppp`,
     `measureReal_overall_isCCUGainRatio_planar_ppp`).
   - **Proposition 3** (Equation 11): average serving base-station transmission power
     `\overline{P} = P (p_c + \phi p_e)` in both fixed-distance and unconditional planar PPP
     settings (`txPowerRV`, `avgTxPower`, `overallAvgTxPower`,
     `integral_txPowerRV_eq_avgTxPower`, `integral_txPowerRV_planar_ppp_eq_overallAvgTxPower`).
3. **Downlink SIR and Coverage Probability (Sections 2.2 and 3, Equations 12–19)**:
   - Downlink desired signals (`ccuDesiredSignal`, `ceuDesiredSignal`, `downlinkDesiredSignal`,
     Equations 12–13), finite-set and planar PPP shot-noise intercell interference with its exact
     Laplace functional (`intercellInterference`, `intercellInterference_same_power_disjoint`,
     `pppIntercellInterference`, `lintegral_expNeg_pppIntercellInterference`,
     Equation 14), and downlink SIRs (`ccuRawSIR`, `ceuRawSIR`, `downlinkSIR`,
     Equations 15–16).
   - Fixed-distance and unconditional planar PPP coverage probabilities
     `\mathcal{P}(\hat{T}) = \mathbf{P}(SIR > \hat{T})` (`coverageProb`, `overallCoverageProb`,
     Equation 17) and conditional CCU/CEU coverage probabilities (`ccuCondCoverageProb`,
     `ceuCondCoverageProb`, `overallCCUCondCoverageProb`, `overallCEUCondCoverageProb`), with full
     measure-theoretic proofs of the joint-event decomposition (`coverageProb_eq_add_joint`,
     `overallCoverageProb_eq_add_joint`, Equation 19), Bayes-rule decomposition
     (`coverageProb_eq_cond_mul_add`, `coverageProb_eq_cond_mul_classProb`,
     `overallCoverageProb_eq_cond_mul_add`, `overallCoverageProb_eq_cond_mul_classProb`,
     Equation 18), random-interference Rayleigh-fading Laplace-transform coverage identity
     (`coverageProb_eq_integral_exp_randomInterference`), and constant-interference specialization
     (`rayleighCoverageFormula`, `coverageProb_eq_rayleighCoverageFormula`).
4. **Performance Analysis and Stretched Exponential Path Loss (Section 4, Figures 1–4)**:
   - Section 4 simulation sub-band interference coefficient `\min(1, N_u / N)` (`interferenceCoeff`,
     `interferenceCoeff_eq_min`, Figure 2 `simmode.pdf`) and stretched exponential path-loss model
     `L_{\alpha,\beta}(r) = \exp(-\alpha r^\beta)` (`stretchedPathLoss`), including closed-form
     scenario CEU probability (`ceuClassProb_stretchedPathLoss_eq`), the strict `< 1/2` CEU
     fraction at `T = 0 dB` (`ceuClassProb_stretchedPathLoss_one_lt_half`,
     `overallCEUClassProb_stretchedPathLoss_one_lt_half`, Figure 1 `ceudens.png`), strict
     monotonicity of desired-to-interferer path-loss isolation in `\alpha` and `\beta`
     (`stretchedPathLoss_ratio_strictMono_alpha`, `stretchedPathLoss_ratio_strictMono_beta`,
     Figure 4 `Figure_10.PNG`), strict antitonicity of the CEU probability in `\alpha` and `\beta`
     (`ceuClassProb_stretchedPathLoss_strictAnti_alpha`,
     `ceuClassProb_stretchedPathLoss_strictAnti_beta`), and intended-domain joint non-vacuity
     witnesses (`intended_domain_nonvacuity_witness`, `planar_ppp_nonvacuity_witness`).
   - Empirical Monte Carlo simulation curves in Figures 1, 3, and 4 are numerical plots rather than
     proved theorems; the formalization captures their underlying analytical models and qualitative
     monotonicity laws.

## Notational Clarifications in the Source TeX

The source manuscript (`arXiv:2510.18440v1`, `manuscript.tex`) contains several minor typographic
or notational conventions resolved consistently in the formalization:

- **Equation (1), line 67**: prints `\exp(-\pi\lambda r^2)` with an unbound `r` in place of `r_2`;
  formalized with `r_2` (`jointNearestDistRawPDF`, proved equal to the exact planar PPP joint law
  in `hasLaw_nearestBSDist_secondNearestBSDist`).
- **Equation (14), line 167**: writes transmission power `P` instead of `a P` inside the CEU
  intercell interference sum, whereas Section 2.2 (line 152) and Figure 2 (`simmode.pdf`) specify
  power `a P` (`\phi P`) for CEU transmissions; formalized with general powers `(Pc, Pe)`.
- **Equation (19), lines 198–199**: omits `> \hat{T}` in both summands `P(SIR_c, ...)` and
  `P(SIR_e, ...)` while Equation (18) includes it; formalized with `T_hat < ccuRawSIR ...` in the
  CCU summand and `T_hat < ceuRawSIR ...` in the CEU summand (`coverageProb_eq_add_joint`,
  `overallCoverageProb_eq_add_joint`).
- **Power-boost factor `a` / `\phi`**: Section 2.2 (line 152) remarks `0 < a < 1`, whereas the
  abstract, Proposition 3, Section 4, and Figure 3 (`Figure_1.png`) use `\phi = a \in \{5, 10, 15\} > 1`;
  all analytical theorems accept arbitrary positive `a > 0` without restricting `a < 1`.
- **Prose CCU/CEU wording (lines 57, 219) and `\beta` trend (line 140)**: prose lines 57 and 219
  occasionally swap CCU/CEU labels relative to Equations (3)–(4), Proposition 1, Equations (12)–(19),
  and Figure 2, and line 140 remarks that CEU density "increases with `T` and `\beta`" while the
  remainder of the paragraph and Figure 1 (`ceudens.png`) show it decreasing in `\beta` (proved in
  `ceuClassProb_stretchedPathLoss_strictAnti_beta`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Equation (1) | `Papers/arxiv-2510.18440/PlanarPPP.lean` | `nearestBSDist`, `secondNearestBSDist`, `toReal_sphericalContact_planar_ppp`, `nearestDistPDF`, `jointNearestDistRawPDF`, `jointNearestDistPDF`, `jointNearestDistMeasure`, `integral_jointNearestDistRawPDF_Ioi`, `iteratedIntegral_jointNearestDistRawPDF`, `isProbabilityMeasure_jointNearestDistMeasure`, `hasLaw_nearestBSDist_secondNearestBSDist` |
| Section 2.1, Equations (2)–(4) | `Papers/arxiv-2510.18440/SystemModel.lean` | `broadcastSINR`, `IsCEUSignalRatio`, `IsCEUGainRatio`, `IsCCUGainRatio`, `broadcastSINR_div_broadcastSINR`, `isCEUSignalRatio_broadcastSINR_iff` |
| Section 2.1, Proposition 1, Equations (5)–(8) | `Papers/arxiv-2510.18440/SystemModel.lean` | `ceuClassProb`, `ccuClassProb`, `ceuClassProb_add_ccuClassProb`, `integral_exp_neg_mul_expMeasure_one`, `one_sub_integral_exp_neg_mul_expMeasure_one`, `measureReal_isCEUGainRatio_eq`, `measureReal_isCCUGainRatio_eq`, `ceuClassProb_ne_printedEq5_of_ne_one`, `measureReal_isCEUGainRatio_ne_printedEq5`, `printedEq5_sum_ne_one_of_ne_one` |
| Section 2.1, Equation (9) | `Papers/arxiv-2510.18440/SystemModel.lean` | `ceuBSDensity`, `ccuBSDensity`, `ceuBSDensity_add_ccuBSDensity`, `planar_ppp_thinning_ceu_ccu` |
| Section 2.1, Proposition 2, Equation (10) | `Papers/arxiv-2510.18440/SystemModel.lean` | `overallCEUClassProb`, `overallCCUClassProb`, `overallCEUClassProb_eq_integral_jointNearestDistMeasure`, `measureReal_overall_isCEUGainRatio_eq`, `measureReal_overall_isCEUGainRatio_planar_ppp`, `measureReal_overall_isCCUGainRatio_planar_ppp`, `overallCEUClassProb_bounds`, `overallCEUClassProb_monoOn` |
| Section 2.1, Proposition 3, Equation (11) | `Papers/arxiv-2510.18440/SystemModel.lean` | `txPowerRV`, `avgTxPower`, `overallAvgTxPower`, `integral_txPowerRV_eq_avgTxPower`, `integral_txPowerRV_planar_ppp_eq_overallAvgTxPower` |
| Section 2.2, Equations (12)–(16) | `Papers/arxiv-2510.18440/CoverageAnalysis.lean` | `ccuDesiredSignal`, `ceuDesiredSignal`, `downlinkDesiredSignal`, `intercellInterference`, `intercellInterference_same_power_disjoint`, `pppIntercellInterference`, `lintegral_expNeg_pppIntercellInterference`, `ccuRawSIR`, `ceuRawSIR`, `downlinkSIR` |
| Section 3, Equations (17)–(19) | `Papers/arxiv-2510.18440/CoverageAnalysis.lean` | `coverageProb`, `ccuCondCoverageProb`, `ceuCondCoverageProb`, `coverageProb_eq_add_joint`, `coverageProb_eq_cond_mul_add`, `coverageProb_eq_cond_mul_classProb`, `coverageProb_eq_integral_exp_randomInterference`, `rayleighCoverageFormula`, `coverageProb_eq_rayleighCoverageFormula`, `overallCoverageProb`, `overallCoverageProb_eq_add_joint`, `overallCoverageProb_eq_cond_mul_add`, `overallCoverageProb_eq_cond_mul_classProb` |
| Section 4, Figures 1–4 | `Papers/arxiv-2510.18440/PerformanceAnalysis.lean` | `interferenceCoeff`, `interferenceCoeff_eq_min`, `stretchedPathLoss`, `ceuClassProb_stretchedPathLoss_eq`, `ceuClassProb_stretchedPathLoss_one_lt_half`, `overallCEUClassProb_stretchedPathLoss_one_lt_half`, `stretchedPathLoss_ratio_strictMono_alpha`, `stretchedPathLoss_ratio_strictMono_beta`, `ceuClassProb_stretchedPathLoss_strictAnti_alpha`, `ceuClassProb_stretchedPathLoss_strictAnti_beta`, `intended_domain_nonvacuity_witness`, `planar_ppp_nonvacuity_witness` |
