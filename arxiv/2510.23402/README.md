# Formalization of `arXiv:2510.23402v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies in the compiled LaTeX source of `arXiv:2510.23402v1`
(`main.tex` and included TikZ figures) were identified during
formalization and resolved with compiling counterexamples and amended statements.

### 1. Trailing-Bin Boundary Spillover in Post-Regulation Rolling-Hour Demand

- **Source location**: `arXiv:2510.23402v1`, Section 3.3.1 (*Definitions*, `main.tex`
  lines 240–249) together with Section 3.3.2 (*FPFS Slot Allocation (FIFO Queue)*, `main.tex`
  lines 258–291).
- **Source statement**: For a regulation $\rho = (v_c, t_{i,c}, t_{f,c}, \tau_c)$ with margins
  $0 \le \Delta_e \le 3$ and $\Delta_r \ge 1$, Section 3.3.1 defines the discrete effective active
  window $I_c^{\mathrm{eff}} = [t_{i,c} - \Delta_e, t_{f,c} + \Delta_r]_{\mathbb{Z}} \cap
  \mathcal{T}$ and states that
  $$D_{v_c, t}^{(\rho)} \le \tau_c \qquad \forall\, t \in I_c^{\mathrm{eff}}.$$
- **Note**: In Section 3.3.2, the continuous effective window is $W_c^{\mathrm{eff}} =
  [a_c, b_c)$ with $b_c = (t_{f,c} + \Delta_r + 1)\Delta$, and flights entering $v_c$ outside
  $W_c^{\mathrm{eff}}$ (in particular at or after $b_c$) remain unregulated with $\hat{e}_{v_c, f}^{(\rho)}
  = e_{v_c, f}$. For the final three bins $t \in \{t_{f,c} + \Delta_r - 2, t_{f,c} + \Delta_r - 1,
  t_{f,c} + \Delta_r\} \cap I_c^{\mathrm{eff}}$, the 60-minute rolling window $[t\Delta,
  (t + 4)\Delta)$ extends past $b_c$ into $[b_c, b_c + 3\Delta)$. Unregulated flights entering in
  $[b_c, b_c + 3\Delta)$ can therefore combine in the same 60-minute rolling sum with regulated
  flights from $W_c^{\mathrm{eff}}$, causing $D_{v_c, t}^{(\rho)}$ to exceed $\tau_c$.
- **Lean counterexample and amended statements** (`SlotAllocation.lean`):
  - Counterexample: `Papers.arxiv_2510_23402.exists_trailingBin_regulated_demand_gt_rate`
    exhibits an initial-day `TrafficSchedule` (`IsInitialDaySchedule`), an admissible regulation
    `r = (0, 10, 10, 1)` (`r.IsAdmissible`), margins `Δ_e = 0, Δ_r = 1`, and bin
    `t = 11 ∈ r.effectiveActiveBins m` for which `(S.applyRegulation r m).rollingDemand 0 11 = 2 > 1
    = r.rate`.
  - Amended statements:
    1. `Papers.arxiv_2510_23402.TrafficSchedule.card_regulatedFlights_entering_rollingWindow_le_rate`
       proves that regulated flights from $\mathcal{F}_c$ alone contribute at most $\tau_c$ entries
       to every 60-minute rolling window $[t\Delta, (t + 4)\Delta)$ for all $t \in \mathbb{Z}$.
    2. `Papers.arxiv_2510_23402.TrafficSchedule.applyRegulation_rollingDemand_le_rate_of_interior`
       proves $D_{v_c, t}^{(\rho)} \le \tau_c$ unconditionally on every interior bin $t$ satisfying
       $t_{i,c} - \Delta_e \le t$ and $t + 3 \le t_{f,c} + \Delta_r$ (which covers the entire
       nominal active period $[t_{i,c}, t_{f,c}]_{\mathbb{Z}}$ whenever $\Delta_r \ge 3$).
    3. `Papers.arxiv_2510_23402.TrafficSchedule.applyRegulation_rollingDemand_le_rate_of_no_postWindow_entries`
       proves $D_{v_c, t}^{(\rho)} \le \tau_c$ across all $t \in I_c^{\mathrm{eff}}$ whenever no
       flight enters $v_c$ during the 45-minute post-window interval $[b_c, b_c + 3\Delta)$.

### 2. Jaccard Distance vs. Jaccard Similarity in Worked Footprint Example (Figure 5)

- **Source location**: `arXiv:2510.23402v1`, Section 3.4.2 (*Flight footprints*,
  `main.tex` Eq. `eq:jaccard` on line 374 and prose on lines 378–379) and Figure 5
  (`jaccard_example.tex` line 79).
- **Source statement**: Equation (`eq:jaccard`) defines the demand-impact distance between flight
  footprints as the Jaccard distance
  $$d_h(f, g) \equiv 1 - \frac{|L_f \cap L_g|}{|L_f \cup L_g|} \in [0, 1].$$
  Immediately following Eq. (`eq:jaccard`), the prose and Figure 5 evaluate two four-volume routes
  sharing 2 out of 6 union volumes (`{LFMWMFDZ, EGLMU}` out of
  `{LFMWMFDZ, EGLMU, LFMAIET, LFMMFDZ, LFMRAES, LFFOPKZ}`) by dividing $|L_f \cap L_g| = 2$ by
  $|L_f \cup L_g| = 6$ without subtracting from $1$, writing $d_h(f, g) = 1/3$.
- **Note**: For $|L_f \cap L_g| = 2$ and $|L_f \cup L_g| = 6$, the ratio $2/6 = 1/3$ is the
  Jaccard similarity, whereas the Jaccard distance defined in Eq. (`eq:jaccard`) evaluates to
  $1 - 2/6 = 2/3 \ne 1/3$.
- **Lean verification and formalization** (`ProposalEngine.lean`):
  - `Papers.arxiv_2510_23402.finsetJaccardDist` and
    `Papers.arxiv_2510_23402.TrafficSchedule.demandImpactDist` formalize Eq. (`eq:jaccard`) and
    verify its full metric properties (including `finsetJaccardDist_triangle`), alongside
    `Papers.arxiv_2510_23402.finsetJaccardSim` for the Jaccard similarity $|A \cap B| / |A \cup B|$.
  - On the six-volume schedule `Papers.arxiv_2510_23402.jaccardExampleSchedule`
    (`jaccardExampleSchedule_isInitialDaySchedule`), `jaccardExampleSchedule_sim_eq` proves that
    the Jaccard similarity is $1/3$, while `jaccardExampleSchedule_demandImpactDist_eq` and
    `jaccardExampleSchedule_demandImpactDist_ne_one_third` prove that $d_h(f, g) = 2/3 \ne 1/3$.

## Source & Attribution

- **Title**: *A Sequential Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations and Traffic Flow Programs*
- **Author(s)**: Thinh Hoang, Daniel Delahaye
- **Copyright**: Copyright © 2025 Thinh Hoang, Daniel Delahaye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23402 (`arXiv:2510.23402v1`, `arXiv:2510.23402v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical formulations, deterministic slot-allocation mechanics,
flow-proposal heuristics, diagram examples, KL-regularized policy-optimization theory, and anytime
sample-complexity bounds of Hoang and Delahaye (`arXiv:2510.23402v1`) in Lean 4.

- **Formalized sections**: Section 3 (*Methodology*, covering Sections 3.1–3.7 and worked diagram
  scenarios in Figures 4, 5, and 6) and Appendix A (*RegulationZero as Regularized Policy
  Optimization*, covering Proposition 1 and PUCT gradient tracking in Appendix A.1 and the
  high-probability anytime sample-complexity analysis in Appendix A.2).
- **Empirical sections outside formalization scope**: Section 4 (*Results*, reporting empirical
  Python/Numba simulation benchmarks on pan-European EUROCONTROL DDR2 flight schedules from July
  2023 against simulated-annealing and greedy baselines) and Appendix B (*Sample Regulation
  Solution Trajectory*, displaying a logged empirical 3-hour trajectory) contain empirical
  evaluations rather than mathematical theorems.

Two minor statement discrepancies in `arXiv:2510.23402v1` (trailing-bin boundary spillover in the
effective-window demand inequality of Section 3.3.1, and Jaccard similarity vs. Jaccard distance in
the Figure 5 example of Section 3.4.2) are documented with compiling witnesses and sharp repaired
theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2510.23402v1`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Section 3.3.1 (lines 185–219), Section 3.4.2 (lines 366–370) | `Papers.arxiv_2510_23402.Defs` | `binWidth`, `planningBins`, `entryBin`, `TrafficSchedule`, `TrafficSchedule.binEntryCount`, `TrafficSchedule.rollingDemand_eq_card_rollingWindowInterval`, `Hotspot`, `TrafficSchedule.IsHotspotSegment`, `TrafficSchedule.existsUnique_hotspot_of_excess_pos` |
| Section 3.3.1 (lines 220–263), Section 3.4.3 (lines 403–406) | `Papers.arxiv_2510_23402.Regulations` | `TrafficSchedule.instOccupancy`, `TrafficSchedule.binAvgOccupancy_eq_sum_overlap`, `TrafficSchedule.rollingAvgOccupancy`, `Regulation`, `FlowRegulation`, `RegulationMargins`, `Regulation.effectiveActiveBins`, `Regulation.effectiveWindow` |
| Sections 3.2, 3.3.1 (line 247), 3.3.2, 3.3.3 | `Papers.arxiv_2510_23402.SlotAllocation` | `TrafficSchedule.fpfsSlotIndices`, `TrafficSchedule.fpfsFlightDelay_nonneg`, `TrafficSchedule.fpfsRealizedEntryTime_lt_of_entryTime_lt`, `TrafficSchedule.applyRegulation_rollingDemand_le_rate_of_interior`, `TrafficSchedule.applyRegulation_rollingDemand_le_rate_of_no_postWindow_entries`, `exists_trailingBin_regulated_demand_gt_rate`, `planObjective`, `exists_optimal_plan_mem`, `exists_regulation_cascading_order_sensitive` |
| Sections 3.4.1–3.4.4, Section 3.5, Figures 5 & 6 | `Papers.arxiv_2510_23402.ProposalEngine` | `TrafficSchedule.hotspotFlights`, `finsetJaccardDist_triangle`, `TrafficSchedule.demandImpactDist`, `TrafficSchedule.demandImpactPseudoMetricSpace`, `jaccardExampleSchedule_sim_eq`, `jaccardExampleSchedule_demandImpactDist_eq`, `TrafficSchedule.similarityGraph`, `TrafficSchedule.communityModularity`, `flowPressure`, `exists_flowHeuristics_pressure_gt`, `TrafficSchedule.referenceTravelTime`, `TrafficSchedule.signedOffset_pos_of_upstream`, `TrafficSchedule.signedOffset_neg_of_downstream`, `flowSlack`, `residualCapacity_eq_cap_sub_compl_demand`, `flowDemandShare_mem_Icc`, `candidateRateGrid` |
| Sections 3.6–3.7, Appendix A.1 (`prop:pi_ref` & Eq. 19) | `Papers.arxiv_2510_23402.PolicyOptimization` | `discountedReturn_one_telescoping`, `hotspotSeverity_pos`, `hotspotSoftmaxPrior`, `puctScore`, `MCTSNodeStats.foldl_backup_zero_meanValue`, `policyRegularizer`, `existsUnique_innerDualAlpha`, `optInnerPolicy`, `innerOptimalValue`, `optOuterPolicy`, `proposition_one_pi_ref`, `deriv_innerObj_smoothedVisitPolicy`, `puctScore_argmax_iff_deriv_argmax` |
| Appendix A.2 (`eq:joint-reduction`–`eq:anytime-bound`) | `Papers.arxiv_2510_23402.SampleComplexity` | `norm_factorizedPolicy_sub_le`, `reverseKLTracking_linf_bound`, `constantTargetPUCT_linf_bound`, `outer_hotspot_hoeffding_bound`, `anytime_sample_complexity_bound`, `exists_atfm_regulationZero_witness` |
