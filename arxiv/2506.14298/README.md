# Capacity Characterization of Pinching-Antenna Systems (`arXiv:2506.14298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the information-theoretic capacity and orthogonal multiple access (OMA)
rate-region characterization for two-user pinching-antenna systems (PASS) over a single pinched
dielectric waveguide.

## Source & Attribution

- **Title**: *Capacity Characterization of Pinching-Antenna Systems*
- **Authors**: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu, and Zhiguo Ding
- **Copyright**: Copyright © 2025 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2506.14298> (`arXiv:2506.14298v1`, submitted June 17, 2025;
  revised June 18, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Non-Endorsement Notice**: The Lean 4 files in `Papers/arxiv_2506_14298/`
  (together with `Papers/arxiv_2506_14298.lean` and `README.md`) are an AI-generated
  formalization adapted from `arXiv:2506.14298v1`, translating the paper's mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope

- **Covered mathematics**: Formalizes all analytical system models, definitions, lemmas,
  theorems, remarks, and appendix proofs in **Sections II–IV** and **Appendices A–D** of
  `Manuscript.tex` (`arXiv:2506.14298v1`), covering:
  1. 3D Euclidean geometry, free-space line-of-sight (LoS) path loss, in-waveguide phase shifts,
     and feasible pinching beamformer sets $\mathcal{P}$ and $\mathcal{P}_{\mathrm{spacing}}$
     (Section II, Section III-A);
  2. Uplink multiple-access channel (MAC) capacity regions $\mathcal{C}_{\mathrm{f}}^{\mathrm{U}}$,
     $\mathcal{C}^{\mathrm{U}}(\mathbf{q})$, and $\mathcal{C}^{\mathrm{U}}$, Pareto frontier
     maximum-power optimality (Lemma 1), and rate-profile characterization (Section III-A–B);
  3. Single-pinch uplink capacity region $\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$ (Lemma 2,
     Remark 2, Theorem 1), closed-form TDMA rate region
     $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}}$, $[x_1, x_2]$ clamping reduction and
     closed-form FDMA rate region $\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}$ (Theorem 2),
     and the inclusion chain $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq
     \mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}} \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$
     (Theorem 3) along with $\mathcal{C}_{\mathrm{f}}^{\mathrm{U}} \subseteq
     \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$ (Section III-C, Appendices A–C);
  4. Multiple-pinch uplink element-wise alternating optimization and uniform 1D grid-search inner
     bound $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}$ (Algorithm 1), Cauchy–Schwarz
     relaxation outer bound $\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$, multiple-pinch
     TDMA and FDMA rate regions $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}}$ and
     $\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$ (including Problem (47) and exact
     rate-profile equivalence), and the inclusion chain
     $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}} \subseteq
     \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
     \mathcal{C}_{\mathrm{M}}^{\mathrm{U}} \subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$
     (Section III-D-1–4);
  5. Coherent-combining array-gain scaling $A_k^{\triangleleft} = \mathcal{O}((\ln N)^2 / N)$
     (Lemma 3) and asymptotic collapse of the uplink capacity and OMA rate regions to
     $\{(0, 0)\}$ as $N \to \infty$ along expanding waveguide sequences
     (`IsExpandingWaveguideSeq`, `expandingWaveguideSeq`) and over spacing-feasible beamformers
     (`spacingUplinkCapacityRegion`, `spacingMultiPinchFDMARegion`) (Section III-D-4, Appendix D);
  6. Downlink broadcast channel (BC) capacity region $\mathcal{C}^{\mathrm{D}}$ via
     uplink–downlink duality $\mathcal{C}^{\mathrm{D}} = \mathrm{Conv}(\bigcup_{P_1 + P_2 = P}
     \mathcal{C}^{\mathrm{U}})$, single- and multiple-pinch downlink capacity bounds, TDMA/FDMA
     regions, inclusion chains, $N \to \infty$ collapse (`spacingDownlinkCapacityRegion`,
     `spacingMultiPinchDownlinkFDMARegion`, and expanding-waveguide sequences), joint
     intended-domain positive-rate non-vacuity (`asymptotic_benchConfig_nonvacuous`), and
     non-monotonicity in $N \ge 1$ together with existence of an optimal finite antenna count
     $N^\star \ge 1$ (Remark 6) (Section IV).
- **Unformalized empirical content**: Numerical Monte Carlo simulations and figures in
  Section V are empirical evaluations and are not formalized, although the paper's benchmark
  geometric parameter configurations are instantiated and proven admissible (`benchConfig` and
  `asymBenchConfig` in `Defs.lean`, with asymptotic positive-rate and Remark 6 non-vacuity proved
  in `asymptotic_benchConfig_nonvacuous` and `remark6_benchConfig_nonvacuous`).

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2506_14298`.

| Lean Module | Paper Sections & Labels | Principal Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2506_14298.lean` | Umbrella re-export (Sections II–IV) | Re-exports all 11 submodules below |
| `Papers/arxiv_2506_14298/Defs.lean` | Section II, Section III-A–B, Section V parameters | `WaveguideConfig`, `effectiveChannel`, `fixedChannel`, `IsFeasibleBeamformer`, `IsSpacingFeasible`, `DecodingOrder`, `fixedCapacityRegion`, `uplinkSpecificCapacityRegion`, `uplinkCapacityRegion`, `uplinkSpecificCapacityRegion_eq_convexHull_cornerBox`, `fixedCapacityRegion_subset_uplinkCapacityRegion_single` |
| `Papers/arxiv_2506_14298/OMAPrimitives.lean` | Section III-C-3–4 & III-D-2–4 shared OMA primitives | `fdmaUserRate₁`, `fdmaUserRate₂`, `fdmaBox`, `specificFDMARegion`, `specificFDMARegion_subset_uplinkSpecificCapacityRegion`, `convex_specificFDMARegion`, `tdmaRegionOfEndpointRates`, `tdmaRegionOfEndpointRates_subset_convexHull_fdma` |
| `Papers/arxiv_2506_14298/UplinkRateProfile.lean` | Section III-B (`Lemma_Power_Condition`, Eqs. (15)–(17)) | `IsParetoOptimal`, `iUnion_power_uplinkCapacityRegion_eq`, `isParetoOptimal_uplinkCapacityRegion_of_mem_power_union`, `IsRateProfileOptimal`, `IsSimplifiedRateProfileOptimal`, `exists_isSimplifiedRateProfileOptimal`, `uplinkCapacityRegion_eq_convexHull_rateProfile`, `exists_isParetoOptimal_nonzero_benchConfig`, `rateProfile_eq15_to_eq16_counterexample`, `rateProfile_eq15_to_eq16_counterexample_interior` |
| `Papers/arxiv_2506_14298/SinglePinchCapacity.lean` | Section III-C-1 (`Lemma_Single_PA_Basic_Step`, `Theorem_PASS_Uplink_Capacity_Region_SP_Closed-Form`), Appendices A–B | `singlePinchBeamformer`, `uplinkCapacityRegion_single_eq_convexHull_userIcc`, `singlePinchOptPosOrderII`, `singlePinchOptPosOrderI`, `singlePinchOptPos`, `singlePinchOptPosOrderI_eq_x₁_of_gt`, `singlePinchOptPosOrderII_crossing_unique`, `isSinglePinchRateProfileOptimal_singlePinchOptPos`, `uplinkCapacityRegion_single_eq_convexHull_closedForm` |
| `Papers/arxiv_2506_14298/SinglePinchUplink.lean` | Section III-C-2–4 (`Theorem_PASS_Uplink_Single_Pinch_FDMA`, `Theorem_Comparision_TDMA_FDMA`), Appendix C Eq. (64) | `singlePinchTDMARegion`, `singlePinchFDMARegion`, `singlePinchFDMARegion_eq_convexHull_Icc`, `singlePinchFDMAOptPos`, `singlePinchFDMAOptPos_crossing_unique`, `isSinglePinchFDMARateProfileOptimal_singlePinchFDMAOptPos`, `singlePinchTDMARegion_subset_convexHull_fdma_endpoints`, `singlePinchTDMARegion_subset_singlePinchFDMARegion`, `singlePinch_region_inclusion_chain` |
| `Papers/arxiv_2506_14298/ArrayGainAsymptotics.lean` | Section III-D-4 (`Lemma_Array_Gain_Upper_Limitation`, Eqs. (49)–(56)), Appendix D | `arrayGainObjective`, `arrayGainUpperBound`, `spacingArrayGainUpperBound`, `eq49a_missing_los_phase_counterexample`, `exists_isFeasibleBeamformer_arrayGainObjective_eq_arrayGainUpperBound`, `isBigO_spacingArrayGainUpperBound_log_sq_div`, `isBigO_arrayGainUpperBound_log_sq_div`, `tendsto_arrayGainUpperBound_zero`, `tendsto_normSq_effectiveChannel_zero`, `tendsto_perUserRate_zero`, `tendsto_sumRateBound_zero`, `IsExpandingWaveguideSeq`, `expandingWaveguideSeq`, `exists_feasibleBeamformer_normSq_effectiveChannel_pos`, `spacingUplinkCapacityRegion`, `tendsto_zero_of_mem_spacingUplinkCapacityRegion`, `tendsto_zero_of_mem_uplinkCapacityRegion`, `exists_optimal_antenna_count_spacingArrayGainUpperBound`, `exists_optimal_antenna_count_arrayGainUpperBound` |
| `Papers/arxiv_2506_14298/MultiPinchInnerBound.lean` | Section III-D-1 (`Algorithm1`, Eqs. (31)–(34)) | `elemSubproblemOptPos`, `uniformGridFinset`, `feasibleGridFinset`, `elemGridSearchPos`, `algo1Sweep`, `algo1GridSweep`, `exists_tendsto_rateProfileMaxMinObj_algo1_iterate`, `exists_stabilize_algo1Grid_iterate`, `uplinkInnerBoundOfBeamformers`, `uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion`, `algo1SweepInnerBound_subset_uplinkCapacityRegion`, `algo1GridInnerBound_subset_uplinkCapacityRegion`, `uplinkInnerBound_single_eq_uplinkCapacityRegion`, `benchConfig_gridFeasible_nonempty` |
| `Papers/arxiv_2506_14298/MultiPinchBounds.lean` | Section III-D-1 (`Per_User_Channel_Gain_Maximization`, `Sum_Rate_Capacity_Upper_Bound_Mediate`, Eqs. (35)–(45)) | `maxGainBeamformer`, `quinticStationaryPoly`, `deriv_sumRateRelaxObj_eq_zero_iff`, `quintic_eq43_misprint_counterexample`, `outerBoundSumRate`, `uplinkOuterBound`, `uplinkCapacityRegion_subset_uplinkOuterBound`, `uplinkInnerBound_subset_capacity_subset_outerBound` |
| `Papers/arxiv_2506_14298/MultiPinchUplink.lean` | Section III-D-2–4 (`TDMA_Uplink_Multiple_Pinch_Region_Expression`, `Rate_Profile_Uplink_Multiple_Pinch_FDMA`, `Region_Uplink_Multiple_Relationship`, Table I) | `multiPinchTDMARegion`, `singlePinchTDMARegion_eq_multiPinchTDMARegion`, `tdma_line524_misprint_counterexample`, `multiPinchFDMARegion`, `singlePinchFDMARegion_eq_multiPinchFDMARegion`, `IsMultiPinchFDMARateProfileFeasible`, `IsMultiPinchFDMARateProfileOptimal`, `exists_isMultiPinchFDMARateProfileOptimal`, `multiPinchFDMARegion_eq_innerBound_of_optimal`, `spacingMultiPinchFDMARegion`, `multiPinch_region_inclusion_chain`, `multiPinchFDMAInnerBound_subset_fdma_subset_outerBound`, `tendsto_zero_of_mem_spacingMultiPinchFDMARegion`, `tendsto_zero_of_mem_multiPinchFDMARegion`, `tendsto_zero_of_mem_multiPinchTDMARegion` |
| `Papers/arxiv_2506_14298/Downlink.lean` | Section IV-A–C (`Downlink_Capacity_Region_General`, `Asymptotic_Rate_Capacity_Region_Downlink_Multiple`, Table II) | `downlinkPowerUnion`, `fixedDownlinkCapacityRegion`, `downlinkSpecificCapacityRegion`, `downlinkCapacityRegion`, `downlinkCapacityRegion_eq_convexHull_powerUnion`, `singlePinchDownlinkCapacityRegion`, `singlePinchDownlinkCapacityRegion_eq_closedForm`, `singlePinchDownlinkTDMARegion`, `singlePinchDownlinkFDMARegion`, `singlePinchDownlinkFDMARegion_eq_closedForm`, `singlePinchDownlink_region_inclusion_chain`, `singlePinchDownlinkTDMARegion_eq_multiPinchDownlinkTDMARegion`, `singlePinchDownlinkFDMARegion_eq_multiPinchDownlinkFDMARegion`, `multiPinchDownlinkCapacityRegion`, `multiPinchDownlinkInnerBoundOfBeamformers`, `multiPinchDownlinkOuterBound`, `multiPinchDownlinkTDMARegion`, `multiPinchDownlinkFDMARegion`, `multiPinchDownlink_region_inclusion_chain`, `spacingDownlinkCapacityRegion`, `spacingMultiPinchDownlinkFDMARegion`, `tendsto_zero_of_mem_spacingDownlinkCapacityRegion`, `tendsto_zero_of_mem_spacingMultiPinchDownlinkFDMARegion`, `tendsto_zero_of_mem_downlinkCapacityRegion`, `tendsto_zero_of_mem_multiPinchDownlinkFDMARegion`, `tendsto_zero_of_mem_multiPinchDownlinkTDMARegion`, `asymptotic_benchConfig_nonvacuous` |
| `Papers/arxiv_2506_14298/OptimalAntennaCount.lean` | Section IV-C (`Remark_Optimal_Antenna_Capacity_Region`) | `maxAchievableSumRate`, `maxAchievableUserRate`, `not_monotoneOn_uplinkCapacityRegion`, `not_monotoneOn_downlinkCapacityRegion`, `exists_optimal_antenna_count_uplink_sumRate`, `exists_optimal_antenna_count_downlink_sumRate`, `exists_optimal_antenna_count_uplink_userRate`, `exists_optimal_antenna_count_downlink_userRate`, `remark6_benchConfig_nonvacuous` |

## Formalization Notes

Four minor discrepancies in the compiled LaTeX source (`Manuscript.tex`,
`arXiv:2506.14298v1`) were identified during formalization and are recorded below together with
compiling standard-Lean-axioms counterexamples and repaired statements:

1. **Per-$(\bm{\pi}, \alpha)$ full-power reduction in the rate-profile problem (Section III-B, `Manuscript.tex:246–250`, `arXiv:2506.14298v1`, Lemma 1 → Eq. (16))**:
   Following Lemma 1, line 246 simplifies the variable-power
   rate-profile problem (15) (`IsRateProfileOptimal`) to the full-power problem (16)
   (`IsSimplifiedRateProfileOptimal`) by fixing $p_k = P_k$ for a given $(\bm{\pi}, \alpha)$.
   Because the second-decoded user's transmit power acts as interference in the first-decoded
   user's SIC rate $\mathcal{R}_1^{\mathrm{U}}(\bm{\pi}, \mathbf{q}, \mathbf{p})$, reducing $p_2$
   strictly below $P_2$ under $\bm{\pi}^{\mathrm{II}}$ can strictly increase the achievable sum
   rate $R$ for a fixed $(\bm{\pi}, \alpha)$. Both boundary ($\alpha = 1$, $p_2 = 0$) and interior
   ($\alpha \in (0, 1)$, $0 < p_2 < P_2$) counterexamples on `benchConfig` are formalized in
   `Papers.arxiv_2506_14298.rateProfile_eq15_to_eq16_counterexample` and
   `Papers.arxiv_2506_14298.rateProfile_eq15_to_eq16_counterexample_interior`
   (`UplinkRateProfile.lean`). The resulting convex hull over both decoding orders and all
   $\alpha \in [0, 1]$ nevertheless recovers the full uplink capacity region $\mathcal{C}^{\mathrm{U}}$
   unconditionally (`Papers.arxiv_2506_14298.uplinkCapacityRegion_eq_convexHull_rateProfile`).

2. **Repeated denominator factor in the quintic stationary equation (Section III-D-1, `Manuscript.tex:478–483`, `arXiv:2506.14298v1`, Eq. (43))**:
   Clearing denominators in $\mathrm{d}f_\diamond(x)/\mathrm{d}x = 0$ (Eq. (42)) is printed in
   Eq. (43) as $P_1(x - x_1)(d_2^2 + (x - x_2)^2)^2 + P_2(x - x_2)(d_2^2 + (x - x_2)^2)^2 = 0$,
   repeating $(d_2^2 + (x - x_2)^2)^2$ in the second term instead of $(d_1^2 + (x - x_1)^2)^2$.
   On `asymBenchConfig` ($d_1^2 = 10 \ne 13 = d_2^2$, $x_1 = 4$, $x_2 = 6$) with $P_1 = P_2 = 1$
   and $x = 5 \in [x_1, x_2]$, the printed polynomial vanishes while $\mathrm{d}f_\diamond(5)/\mathrm{d}x \ne 0$
   (`Papers.arxiv_2506_14298.quintic_eq43_misprint_counterexample` in `MultiPinchBounds.lean`).
   The repaired polynomial `Papers.arxiv_2506_14298.quinticStationaryPoly` is proven equivalent to
   $\mathrm{d}f_\diamond(x)/\mathrm{d}x = 0$ in
   `Papers.arxiv_2506_14298.deriv_sumRateRelaxObj_eq_zero_iff`, and all outer-bound results
   follow cleanly.

3. **Omitted `1 + ` term in the parenthetical rate recall for multiple-pinch TDMA (Section III-D-2, `Manuscript.tex:524`, `arXiv:2506.14298v1`, following Eq. (46))**:
   Line 524 writes $r_k^{\mathrm{U}}(\mathbf{q}_k^\diamond) = \log_2(P_k \lvert h_k(\mathbf{q}_k^\diamond)\rvert^2 / \sigma^2)$,
   omitting the `1 + ` term present in Eq. (12a) (`Manuscript.tex:206`). At low SNR
   ($0 < P_k \lvert h_k(\mathbf{q}_k^\diamond)\rvert^2 / \sigma^2 < 1$), the recalled expression is
   negative and collapses Eq. (46) to $\emptyset$ (`Papers.arxiv_2506_14298.tdma_line524_misprint_counterexample`
   on `asymBenchConfig` with $N = 2$ in `MultiPinchUplink.lean`). Using the Eq. (12a) rate
   `perUserRate` defines `Papers.arxiv_2506_14298.multiPinchTDMARegion`, restoring nonemptiness,
   convexity, and the inclusion chain `Papers.arxiv_2506_14298.multiPinch_region_inclusion_chain`.

4. **Omitted free-space LoS propagation phase in Eq. (49a) (Section III-D-4, `Manuscript.tex:546–550`, `arXiv:2506.14298v1`, Eq. (49a))**:
   Printed Eq. (49a) writes $\lvert h_k(\mathbf{q})\rvert^2 = \frac{\eta}{N}\left\lvert \sum_{n=1}^N \frac{\mathrm{e}^{-\mathrm{j}\phi_n}}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right\rvert^2$,
   omitting the free-space LoS propagation phase factor
   $\mathrm{e}^{-\mathrm{j} k_0 \lVert \mathbf{u}_k - \bm{\psi}_n \rVert}$ from Eq. (1)
   (`Manuscript.tex:122`). Whenever elements experience distinct free-space phases modulo $2\pi$,
   Eq. (49a) disagrees with $\lvert h_k(\mathbf{q})\rvert^2$
   (`Papers.arxiv_2506_14298.eq49a_missing_los_phase_counterexample` on `benchConfig` with $N = 2$
   in `ArrayGainAsymptotics.lean`), while the triangle-inequality upper bound in Eq. (49b)
   (`Papers.arxiv_2506_14298.normSq_effectiveChannel_le_arrayGainObjective`) remains
   unconditionally valid.
