# On the Performance of Uplink Pinching Antenna Systems (PASS) (`arXiv:2502.12365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`).
All locations and equation numbers below refer to this compiled source.

1. **SPMU High-SNR Approximation (Corollary 4, Equation `(36)`, `Perform_PA_LoS.tex:510-521`, Appendix D `(D.2)`–`(D.11)`)**:
   - **Printed claim**: Equation `(36)` states under $h > D$:
     $$\hat{R}_{i,\mathrm{A1}} \approx \frac{1}{I}\log_2\!\left(1 + \frac{\gamma P_i}{2D^2+h^2}\right) - \frac{\sqrt{4 I D^2 + h^2}}{D \ln 2} \arctan \frac{D}{\sqrt{4 D^2 + h^2}}.$$
   - **Note**: In deriving Equation `(36)` from `(D.1)`–`(D.11)`, the second term omits the time-division factor $\frac{1}{I}$, inserts an unmotivated factor $I$ under the square root $\sqrt{4 I D^2 + h^2}$, and applies an inaccurate evaluation of the inner $x_{ui}$-integral in `(D.2)` (cf. `ergodicRateSPMU_innerIntegral_x`, which evaluates $\int_0^D \log_2((D/2 - x_u)^2 + a)\,dx_u$ exactly). For $I = 2$, $D = 1$, $h = 10$, $\gamma = 1$, $P = 1$ (which satisfies $h > D$), the printed formula is strictly negative whereas the true SPMU ergodic rate is strictly positive; moreover, for every $I \ge 1$ and $\gamma, P, D, h > 0$, the printed formula lies strictly below the true SPMU ergodic rate by at least its positive $\arctan$ term and therefore does not approach `ergodicRateSPMU` as $P \to \infty$.
   - **Lean verification and repair**:
     - `ergodicRateSPMUPrintedApprox_neg_counterexample` proves `ergodicRateSPMUPrintedApprox 2 1 1 1 10 < 0 ∧ 0 < ergodicRateSPMU 2 1 1 1 10`.
     - `ergodicRateSPMUPrintedApprox_lt_ergodicRateSPMU` proves `ergodicRateSPMUPrintedApprox I gamma P D h < ergodicRateSPMU I gamma P D h` universally for all `I ≥ 1` and `γ, P, D, h > 0`.
     - `ergodicRateSPMUPrintedApprox_not_asymptotic` proves `¬ Tendsto (fun P => ergodicRateSPMU I gamma P D h - ergodicRateSPMUPrintedApprox I gamma P D h) atTop (nhds 0)`.
     - `corollary_ergodicRateSPMU_highSNR_exact` proves the exact high-SNR limit `ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h → 0` as `P → ∞`, keeping the non-elementary two-dimensional integral `L_4` explicit.

2. **Theorem 3 Outer Integration Limits (Equation `(35)`, `Perform_PA_LoS.tex:497-506`, Appendix D `(D.1)`)**:
   - **Printed claim**: Equation `(35)` writes outer integration limits $\int_{-D/2}^{D/2}$ around $(D/2 - x_{ui})^2 + y_{ui}^2 + h^2$, whereas Section II specifies uniform floor placement $(x_{ui}, y_{ui}) \in [0, D] \times [0, D]$.
   - **Note**: Under the change of variable $u = x_{ui} - D/2$, $u \in [-D/2, D/2]$ transforms the shifted quadratic $u^2$ to the physical floor coordinate integrand $(D/2 - x_{ui})^2$ over $x_{ui} \in [0, D]$; integrating $(D/2 - x_{ui})^2$ over $x_{ui} \in [-D/2, D/2]$ instead would misplace the antenna at a corner offset rather than the room center.
   - **Lean verification and repair**: `theorem_ergodicRateSPMU` integrates over the physical floor domain `[0, D] × [0, D]`, and `integral_centered_sq_eq_floor` proves `∫ u in (-D / 2)..(D / 2), f (u ^ 2) = ∫ x_u in (0 : ℝ)..D, f ((D / 2 - x_u) ^ 2)`.

3. **Two-User Equal-$y$ Optimal PA Position (Corollary 5, Equation `(39)`, `Perform_PA_LoS.tex:568-578`)**:
   - **Printed claim**: Equation `(39)` states without side condition that when $y_{u1} = y_{u2}$, the optimal PA position is the midpoint $x = \frac{x_{u1} + x_{u2}}{2}$.
   - **Note**: Substituting $x = \frac{x_{u1} + x_{u2}}{2}$ into the first-order condition `(38)` (Theorem 4) makes the derivative of the high-SNR sum-rate objective `twoUserHighSNRSumRate` vanish (`corollary_twoUserOptPosition_equalY_crit`), but for $y^2 + h^2 < \left(\frac{x_{u2} - x_{u1}}{2}\right)^2$ the midpoint is a strict local minimum and placing the PA at $m + \sqrt{\left(\frac{x_{u2} - x_{u1}}{2}\right)^2 - y^2 - h^2}$ achieves a strictly larger global maximum (double-well Cassini-oval regime).
   - **Lean verification and repair**: `corollary_twoUserOptPosition_equalY_iff` proves for every `h > 0` that the midpoint globally maximizes `twoUserHighSNRSumRate` if and only if `((x2 - x1) / 2) ^ 2 ≤ y ^ 2 + h ^ 2` (equivalently $|x_{u2} - x_{u1}| \le 2\sqrt{y^2 + h^2}$), and `corollary_twoUserOptPosition_equalY_better` proves that when `y^2 + h^2 < ((x2 - x1) / 2)^2`, placing the PA at `m + Real.sqrt (d ^ 2 - (y ^ 2 + h ^ 2))` strictly beats the midpoint and globally maximizes `twoUserHighSNRSumRate`.

4. **Typographical Label Swap in Proposition 7 (Section III-C, `Perform_PA_LoS.tex:524-529`, Appendix E)**:
   - **Printed text**: Proposition 7 states that the ergodic sum rate of the "SPSU scenario is strictly greater than that of the SPSU scenario", while the preceding sentence, Remark 6, and Appendix E make clear the intended comparison is SPSU vs. SPMU.
   - **Lean formalization**: `proposition_spsu_gt_spmu_rate` and `proposition_spsu_gt_spmu_sumRate` prove strict dominance of SPSU over SPMU unconditionally for all `I ≥ 1` and `γ, P, D, h > 0`.

5. **Far-Zone Continuous-Aperture and High-SNR Analytical Bridges (Sections III-A and III-C, Appendices B and F)**:
   - **Discrete-to-continuous MPSU bridge (`MPSU.lean`)**: `discreteEffectiveChannelGain_cophased` connects the discrete coherent channel sum of `SystemModel.passChannel` over `[-N, N]` at the optimal positions `optimizedPALocation` `(10)` (`Lemma 1`) to the far-zone discrete sum `(13)`; `tendsto_fzEffectiveArrayGainIntegral_mul` establishes the far-zone scaling limit `(B.1)`; and `snr_fzEffective_eq` links the integral effective channel gain `(15)` (`Lemma 2`) via `(18)` and `(B.1)` to the continuous-aperture SNR expression in `(B.2)` used by `theorem_ergodicRateMPSU` (`Theorem 1`).
   - **Finite-SNR and global-maximization Theorem 4 bridge (`SPMU.lean`)**: `twoUserSumRate` formalizes the exact finite-SNR two-user sum rate `(F.1)`–`(F.2)`, `tendsto_twoUserSumRate_sub_highSNR` proves `twoUserSumRate - twoUserHighSNRSumRate → 0` under high-SNR power scaling `(F.4)`, and `theorem_twoUserOptPosition_of_isMax` deduces both strict interiority `x_{u1} < x < x_{u2}` (`(F.3)`) and the distance-ratio optimality equation `(38)` (`Theorem 4`) from any global maximizer of `twoUserHighSNRSumRate`.

## Source & Attribution

- **Title**: *On the Performance of Uplink Pinching Antenna Systems (PASS)*
- **Author(s)**: Tianwei Hou, Yuanwei Liu, Arumugam Nallanathan
- **Copyright**: Copyright © 2025 Tianwei Hou, Yuanwei Liu, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12365 (`arXiv:2502.12365v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the analytical definitions, lemmas, propositions, theorems, and corollaries of Sections II and III (with Appendices A–F) of Tianwei Hou, Yuanwei Liu, and Arumugam Nallanathan, *"On the Performance of Uplink Pinching Antenna Systems (PASS)"* (`arXiv:2502.12365v1`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- Monte Carlo numerical plots and bandwidth-noise figure parameters from Section IV (`Numerical Results`) are simulation illustrations and are outside the formalized theorem scope.
- Compiled source discrepancies in `arXiv:2502.12365v1`—specifically the invalid printed SPMU approximation in Corollary 4 (`eq. (36)`), Theorem 3 outer integral limit notation (`eq. (35)`), the Proposition 7 label swap, and the missing side condition `((x_{u2} - x_{u1})/2)^2 ≤ y^2 + h^2` for global optimality of the midpoint in Corollary 5 (`eq. (39)`)—are proved with counterexamples and exact adjusted formulations in `## Formalization Notes` and [`SPMU.lean`](Papers/arxiv_2502_12365/SPMU.lean).

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2502_12365/SystemModel.lean) | Section II, eqs. (1)–(5), (18), (25) | `apPoint`, `userPoint`, `paPoint`, `dist_userPoint_paPoint`, `losChannelGain`, `smallScalePhase`, `passChannel`, `channelGainConst`, `floorCoordMeasure`, `floorAreaMeasure` |
| [`MPSU.lean`](Papers/arxiv_2502_12365/MPSU.lean) | Section III-A, Appendices A–B (Lemma 1, Props. 1–4, Lemma 2, Theorem 1, Corollary 1) | `isCoPhased`, `discreteEffectiveChannelGain_cophased`, `optimizedPALocation`, `lemma_optimizedPALocation`, `prop_nonUniformDistribution_deriv_strictAnti`, `prop_nonUniformDistribution_spacing_strictAnti`, `prop_asymmetricDistribution`, `prop_farFieldLocation_tendsto`, `lemma_fzEffectiveChannelGain`, `tendsto_fzEffectiveArrayGainIntegral_mul`, `snr_fzEffective_eq`, `integral_logb_two_sq_add`, `theorem_ergodicRateMPSU`, `corollary_ergodicRateMPSU_highSNR`, `proposition_highSNRSlope_MPSU` |
| [`SPSU.lean`](Papers/arxiv_2502_12365/SPSU.lean) | Section III-B, Appendix C (Theorem 2, Corollaries 2–3, Props. 5–6) | `instRateSPSU`, `ergodicRateSPSU`, `theorem_ergodicRateSPSU`, `corollary_ergodicRateSPSU_series`, `corollary_ergodicRateSPSU_highSNR`, `strictMono_sqrt_mul_arctan_div`, `proposition_mpsu_gt_spsu_sumRate`, `proposition_mpsu_gt_spsu_multiUserSumRate`, `proposition_highSNRSlope_SPSU` |
| [`SPMU.lean`](Papers/arxiv_2502_12365/SPMU.lean) | Section III-C, Appendices D–F (Theorem 3, Corollary 4, Props. 7–8, Theorem 4, Corollary 5) | `instRateSPMU`, `ergodicRateSPMU`, `integral_centered_sq_eq_floor`, `theorem_ergodicRateSPMU`, `ergodicRateSPMU_innerIntegral_x`, `corollary_ergodicRateSPMU_highSNR_exact`, `ergodicRateSPMUPrintedApprox_neg_counterexample`, `ergodicRateSPMUPrintedApprox_lt_ergodicRateSPMU`, `ergodicRateSPMUPrintedApprox_not_asymptotic`, `proposition_spsu_gt_spmu_rate`, `proposition_highSNRSlope_SPMU`, `twoUserSumRate`, `tendsto_twoUserSumRate_sub_highSNR`, `theorem_twoUserOptPosition`, `theorem_twoUserOptPosition_of_isMax`, `corollary_twoUserOptPosition_equalY_crit`, `corollary_twoUserOptPosition_equalY_iff`, `corollary_twoUserOptPosition_equalY_better` |
