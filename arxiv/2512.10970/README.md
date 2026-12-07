# Uplink Rate Maximization for Pinching Antenna-Assisted Covert Backscatter Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the mathematical model, detection error analysis, and alternating rate-maximization theorems from Yulei Wang, Yalin Liu, Yaru Fu, and Yuanwei Liu, *"Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter Communication"*, `arXiv:2512.10970v1`.

## Formalization Notes

The notes below record minor mathematical discrepancies identified while formalizing Yulei Wang, Yalin Liu, Yaru Fu, and Yuanwei Liu, *"Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter Communication"*, `arXiv:2512.10970v1` (`PBSC_251126_Yulei.tex`). Each item below is accompanied by a compiling counterexample and a amended statement under standard Lean axioms.

### 1. Noise Uncertainty Support-Overlap Regime (`lemma1`, Appendix `\label{appx}`)

- **Source location**: Section III-A, Lemma 1, and Appendix (`\label{appx}`, equations (13)–(15)).
- **Note**: The piecewise formula for the total detection error probability $\mathcal{P}_{\text{total}}$ in equation (15) and the closed-form minimum $\mathcal{P}_{\text{total}}^* = \frac{1}{2\ln \varrho} \ln\bigl(\frac{\hat{x}}{\check{x} + \Delta_2 - \Delta_1}\bigr)$ at $\Gamma_{\text{th}}^* = \check{x} + \Delta_2$ implicitly require the noise-uncertainty support overlap condition $\check{x} + \Delta_2 \le \hat{x} + \Delta_1$, i.e., $\Delta_2 - \Delta_1 \le \hat{x} - \check{x}$. When $\Delta_2 - \Delta_1 > \hat{x} - \check{x}$, the supports $[\check{x} + \Delta_1, \hat{x} + \Delta_1]$ and $[\check{x} + \Delta_2, \hat{x} + \Delta_2]$ are disjoint; any threshold $\Gamma_{\text{th}} \in (\hat{x} + \Delta_1, \check{x} + \Delta_2)$ achieves $\mathcal{P}_{\text{total}}(\Gamma_{\text{th}}) = 0$, whereas the logarithmic expression in Lemma 1 becomes strictly negative. In addition, the third branch of equation (13) in the Appendix prints $\Gamma_{\text{th}} > \varrho \hat{x} + \Delta_1$ rather than the support upper endpoint $\Gamma_{\text{th}} > \hat{x} + \Delta_1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_10970.lemma1_unbounded_power_counterexample`, `totalDEP_eq_zero_of_disjoint`, and `minTotalDEPFormula_neg_of_disjoint` in `Papers/arxiv_2512_10970/Detection.lean`.
  - Repair: `Papers.arxiv_2512_10970.isLeast_totalDEP_lemma1` and `falseAlarmProb_of_gt` in `Papers/arxiv_2512_10970/Detection.lean`, which include the explicit overlap hypothesis $\Delta_2 - \Delta_1 \le \hat{x} - \check{x}$ and use the exact support boundary $\hat{x} + \Delta_1$.

### 2. Backscattering Efficiency Factor $\zeta$ in Detection and Power Expressions (`lemma1`, Equation (9), Section IV-B, Appendix `\label{appx}`)

- **Source location**: Section III-A, Section III-B, Section IV-B ($\check{P}_{\text{SNR}}$ and $\hat{P}_{\text{Covert}}$), and Appendix.
- **Note**: Section II-C defines the backscattering efficiency $\zeta \in [0, 1]$ and sets $P_a = \zeta \kappa P_b |h_b^{f_{\mathrm{R}}}|^2$ (equation (4)) and $\Delta_2 = \Delta_1 + \zeta \kappa P_0 |h_{f_{\mathrm{T}}}^b|^2 |h_b^e|^2$ (equation (6)). However, Lemma 1, equation (9), the power thresholds $\check{P}_{\text{SNR}}$ and $\hat{P}_{\text{Covert}}$ in Section IV-B, and the Appendix monotonicity step omit the factor $\zeta$ (corresponding to the unit-efficiency specialization $\zeta = 1$ used in Section V). For $\zeta \in (0, 1)$, omitting $\zeta$ underestimates $\check{P}_{\text{SNR}}$ and overestimates $\hat{P}_{\text{Covert}}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_10970.theo_power_zeta_omission_counterexample` in `Papers/arxiv_2512_10970/Optimization.lean` (at $\zeta = 1/2$, the unscaled threshold `sourceMinPowerSNR` fails to satisfy the reliability constraint $\gamma_a \ge \gamma_{\text{th}}$).
  - Repair: `Papers.arxiv_2512_10970.minTotalDEPFormula_eveSignals`, `worstCaseMinDEP`, `minPowerSNR`, `maxPowerCovert`, and `optimalTransmitPower_isGreatest` retain $\zeta$, while `minTotalDEPFormula_eveSignals_unit_efficiency`, `minPowerSNR_one_eq_source`, and `maxPowerCovert_one_eq_source` verify agreement at $\zeta = 1$.

### 3. Additive vs. Multiplicative Small-Scale CSI Uncertainty Bound (Section III-B)

- **Source location**: Section III-B, bounded CSI estimation error model $|g_b^e - \tilde{g}_b^e| \le \delta$ and worst-case amplitude $\hat{g}_b^e = (1 + \delta)\tilde{g}_b^e$.
- **Note**: Over the additive ball $\{g \in \mathbb{C} : |g - \tilde{g}_b^e| \le \delta\}$, the sharp supremum of $|g|$ is $|\tilde{g}_b^e| + \delta$ rather than $(1 + \delta)|\tilde{g}_b^e|$; the two coincide for $\delta > 0$ only when $|\tilde{g}_b^e| = 1$. When $|\tilde{g}_b^e| < 1$, $(1 + \delta)|\tilde{g}_b^e| < |\tilde{g}_b^e| + \delta$, so $(1 + \delta)\tilde{g}_b^e$ does not upper-bound $|g_b^e|$ across the uncertainty disk.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_10970.csi_multiplicative_vs_additive_counterexample` and `norm_sourceWorstCaseCSI_eq_additive_iff` in `Papers/arxiv_2512_10970/Detection.lean`.
  - Repair: `Papers.arxiv_2512_10970.additiveWorstCaseCSI`, `norm_le_additiveWorstCaseCSI`, and `worstCaseMinDEP_le_minTotalDEP` in `Papers/arxiv_2512_10970/Detection.lean`.

### 4. Sign Conventions in the Transverse-Vertical Offset $\Delta_3$ (Section IV-C)

- **Source location**: Section IV-C, definition of $\Delta_3$ in $\check{r}_{\text{SNR}}, \hat{r}_{\text{SNR}}, \check{r}_{\text{Covert}}, \hat{r}_{\text{Covert}}$.
- **Note**: Since $(d_{p_{\mathrm{T}}}^b)^2 = (x_p^t - x_b)^2 + (y_w^t - y_b)^2 + H^2$, isolating $(x_p^t - x_b)^2$ requires subtracting $\Delta_3 = (y_w^t - y_b)^2 + H^2$. The source text prints $\Delta_3 = (y_w^t + y_b)^2 - H^2$, reversing both signs.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_10970.sourceDelta3_counterexample` in `Papers/arxiv_2512_10970/Optimization.lean` (evaluating both expressions on the Section V room parameters).
  - Repair: `Papers.arxiv_2512_10970.transverseOffsetSq`, `snrRadiusSq`, and `covertRadiusSq` in `Papers/arxiv_2512_10970/Optimization.lean`.

### 5. TPA Position Subproblem Feasibility, Overlapping Branches, and Interior Regime (`Theo-Position`, Section IV-C)

- **Source location**: Section IV-C, Subproblem **P3** and Theorem 2.
- **Note**:
  1. When the covertness exclusion radius squared (`covertRadiusSq`) is non-positive, the covertness constraint holds even directly above the backscatter device ($x_p^t = x_b$), so the unique optimal position is $x_p^{t*} = x_b$ rather than the boundary of a non-existent exclusion interval (a regime utilized in Section V's numerical comparison when $x_p^t = L/2$).
  2. When `covertRadiusSq > 0`, the two guard conditions $\check{r}_{\text{Covert}} \ge \max(0, \check{r}_{\text{SNR}})$ and $\hat{r}_{\text{Covert}} \le \min(L, \hat{r}_{\text{SNR}})$ are not mutually exclusive (both hold simultaneously when $x_b = L/2$ and both exterior branches are feasible, in which case both $\check{r}_{\text{Covert}}$ and $\hat{r}_{\text{Covert}}$ achieve the same global minimum), and each branch requires its corresponding upper/lower interval feasibility bound ($\check{r}_{\text{Covert}} \le \min(L, \hat{r}_{\text{SNR}})$ and $\max(0, \check{r}_{\text{SNR}}) \le \hat{r}_{\text{Covert}}$).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2512_10970.theo_position_interior_counterexample` and `theo_position_overlap_and_boundary_counterexample` in `Papers/arxiv_2512_10970/Optimization.lean`.
  - Repair: `Papers.arxiv_2512_10970.optimalPosition_exterior_left`, `optimalPosition_exterior_right`, `optimalPosition_interior`, and `optimalTPAPosition` in `Papers/arxiv_2512_10970/Optimization.lean`.

## Source & Attribution

- **Title**: *Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter Communication*
- **Author(s)**: Yulei Wang, Yalin Liu, Yaru Fu, Yuanwei Liu
- **Copyright**: Copyright © 2025 Yulei Wang, Yalin Liu, Yaru Fu, Yuanwei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10970 (`arXiv:2512.10970v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical models, derivations, lemmas, and theorems in Sections II–IV and Appendix of `arXiv:2512.10970v1`, including the 3D Euclidean room and waveguide channel model, harvested and backscattered power equations, log-uniform noise uncertainty distribution at the eavesdropper (Eve), piecewise detection error probabilities, optimal detection threshold and minimum detection error probability (`lemma1`), RPA-perspective worst-case location and CSI uncertainty bounds (`Eq-Pro-total-error`), joint covert rate maximization (`Eq-Goal-1`), closed-form optimal transmit power (`Theo-Power`), repaired closed-form optimal transmit pinching antenna position (`Theo-Position`), single-step alternating optimization monotonicity, concrete benchmark non-vacuity (`joint_nonvacuity_room_benchmark`), and formal counterexamples for the minor source discrepancies cataloged in `## Formalization Notes`. Empirical simulation figures in Section V are outside formal theorem scope.

## Module Overview

- [`Papers/arxiv_2512_10970.lean`](Papers/arxiv_2512_10970/): Root umbrella importing all submodules.
- [`Papers/arxiv_2512_10970/Defs.lean`](Papers/arxiv_2512_10970/Defs.lean):
  - 3D spatial geometry (`RoomGeometry`, `point3D`, `tpaPoint`, `rpaPoint`, `tpaFeedPoint`, `rpaFeedPoint`, `floorPoint`, `IsInRoomFloor`) in `EuclideanSpace ℝ (Fin 3)`.
  - Complex waveguide/free-space downlink and uplink channels (`guidedWavelength`, `refPathLoss`, `phaseFactor`, `downlinkChannel`, `uplinkChannel`, `bdToEveLargeScale`, `bdToEveChannel`), harvested power (`harvestedPower`, `harvestedPower_eq`), received signal power (`receivedSignalPower`, `receivedSignalPower_eq`), SNR (`uplinkSNR`), and rate (`uplinkRate`).
  - Log-uniform noise uncertainty measure (`noiseUncertaintyDensity`, `noiseUncertaintyMeasure`), detection error probabilities (`falseAlarmProb`, `missDetectionProb`, `totalDEP`, `minTotalDEPFormula`), and bounded location/CSI uncertainty sets (`locationUncertaintySet`, `csiUncertaintySet`, `worstCaseLargeScale`, `closestUncertaintyPoint`, `additiveWorstCaseCSI`, `worstCaseMinDEP`).
- [`Papers/arxiv_2512_10970/Detection.lean`](Papers/arxiv_2512_10970/Detection.lean):
  - Probability measure normalization (`noiseUncertaintyMeasure_univ`, `isProbabilityMeasure_noiseUncertaintyMeasure`).
  - Appendix piecewise closed-form formulas for false-alarm, miss-detection, and total detection error probabilities (`falseAlarmProb_of_lt`, `falseAlarmProb_of_mem_Icc`, `falseAlarmProb_of_gt`, `missDetectionProb_of_lt`, `missDetectionProb_of_mem_Icc`, `missDetectionProb_of_gt`, `totalDEP_eq_piecewise`) and monotonicity across all three interior intervals (`strictAntiOn_totalDEP_firstRegime`, `strictMonoOn_totalDEP_middleRegime`, `strictMonoOn_totalDEP_thirdRegime`).
  - Optimal detection threshold and minimum total detection error probability (`totalDEP_at_optimalThreshold`, `isLeast_totalDEP_lemma1`, `eq_optimalThreshold_of_totalDEP_eq_min`, `minTotalDEPFormula_eveSignals`), disjoint-support regime (`totalDEP_eq_zero_of_disjoint`, `lemma1_unbounded_power_counterexample`), and RPA worst-case uncertainty lower bound (`closestUncertaintyPoint_mem_locationUncertaintySet`, `bdToEveLargeScale_le_worstCaseLargeScale`, `norm_le_additiveWorstCaseCSI`, `worstCaseMinDEP_le_minTotalDEP`).
- [`Papers/arxiv_2512_10970/Optimization.lean`](Papers/arxiv_2512_10970/Optimization.lean):
  - Joint covert rate maximization problem (`IsFeasibleP1`, `uplinkRate_strictMonoOn_Ioi`, `max_uplinkRate_iff_max_uplinkSNR`).
  - Transmit power subproblem (`covertSlack`, `covertSlack_pos_iff`, `minPowerSNR`, `maxPowerCovert`, `isFeasibleP1_iff_power_mem_Icc`) and closed-form optimal transmit power (`optimalTransmitPower_isGreatest`).
  - TPA position subproblem (`transverseOffsetSq`, `snrRadiusSq`, `covertRadiusSq`, `rCheckSNR`, `rHatSNR`, `rCheckCovert`, `rHatCovert`, `isFeasibleP1_iff_position_constraints`) and repaired optimal TPA position across exterior and interior regimes (`optimalPosition_exterior_left`, `optimalPosition_exterior_right`, `optimalPosition_interior`, `optimalTPAPosition`).
  - Alternating optimization monotonicity (`ao_step_monotone`), benchmark instantiation (`benchmarkRoom`, `joint_nonvacuity_room_benchmark`), and formalization notes counterexamples (`theo_power_zeta_omission_counterexample`, `sourceDelta3_counterexample`, `theo_position_interior_counterexample`, `theo_position_overlap_and_boundary_counterexample`).

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2512.10970v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section II-A, 3D coordinates | `RoomGeometry`, `tpaPoint`, `rpaPoint`, `tpaFeedPoint`, `rpaFeedPoint`, `floorPoint` |
| Section II-B, Eqs. (1)–(2) | `downlinkChannel`, `uplinkChannel`, `bdToEveLargeScale`, `bdToEveChannel` |
| Section II-C, Eq. (3) | `harvestedPower`, `harvestedPower_eq` |
| Section II-C, Eq. (4) | `receivedSignalPower`, `receivedSignalPower_eq`, `uplinkSNR`, `uplinkRate` |
| Section III-A, Eqs. (6)–(8) & Appendix | `noiseUncertaintyMeasure_univ`, `falseAlarmProb_of_mem_Icc`, `missDetectionProb_of_mem_Icc`, `totalDEP_eq_piecewise` |
| Section III-A, Lemma 1 | `totalDEP_at_optimalThreshold`, `isLeast_totalDEP_lemma1`, `minTotalDEPFormula_eveSignals` |
| Section III-B, Eq. (9) | `bdToEveLargeScale_le_worstCaseLargeScale`, `norm_le_additiveWorstCaseCSI`, `worstCaseMinDEP_le_minTotalDEP` |
| Section IV-A, Problem **P1** | `IsFeasibleP1`, `max_uplinkRate_iff_max_uplinkSNR` |
| Section IV-B, Subproblem **P2** & Theorem 1 | `isFeasibleP1_iff_power_mem_Icc`, `optimalTransmitPower_isGreatest` |
| Section IV-C, Subproblem **P3** & Theorem 2 | `isFeasibleP1_iff_position_constraints`, `optimalPosition_exterior_left`, `optimalPosition_exterior_right`, `optimalPosition_interior`, `optimalTPAPosition` |
| Section IV / V, AO monotonicity & benchmark | `ao_step_monotone`, `benchmarkRoom`, `joint_nonvacuity_room_benchmark` |
