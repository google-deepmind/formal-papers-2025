# `arxiv-2502.09290` — Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties*, *Renewable Energy* (2025), DOI `10.1016/j.renene.2025.122668`, `arXiv:2502.09290v2` (`main.tex`).

## Formalization Notes

Source: Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties*, *Renewable Energy* (2025), `arXiv:2502.09290v2` (`main.tex`).

The notes below record four localized statement discrepancies in the compiled LaTeX formulas of `arXiv:2502.09290v2`, together with compiling Lean counterexample/separation witnesses on physical parameters (`IsPhysicalCommunityParams` / `IsPhysicalStackingParams`) and the amended formulations used in the main theorems.

---

### 1. Free Community Index on Thermal Discomfort Sensitivity $\beta^i$ (Section 3.1.2)

1. **Compiled source location (`main.tex`, `arXiv:2502.09290v2`, Section 3.1.2, line 307)**:
   ```latex
   \mathbf{C}_{\text{AC}}^{t} = \beta^{i} \sum_{i \in \mathcal{I}} (T_{\text{InB}}^{i,t} - T_{\text{InB}}^{i,\text{Pref}})^{2}
   ```
2. **Note**:
   The sensitivity parameter $\beta^i$ is indexed by community $i \in \mathcal{I}$, yet is placed outside the summation $\sum_{i \in \mathcal{I}}$, leaving the outer index $i$ unbound. When communities have distinct sensitivity coefficients $\beta^{i_1} \ne \beta^{i_2}$ and nonzero temperature deviations, multiplying the unweighted sum of squared deviations by any single community's $\beta^{i_0}$ differs from the community-weighted sum $\sum_{i \in \mathcal{I}} \beta^i (T_{\text{InB}}^{i,t} - T_{\text{InB}}^{i,\text{Pref}})^2$.
3. **Compiling Lean witness (`Papers/arxiv-2502.09290/CommunityModel.lean`)**:
   - `Papers.arxiv_2502_09290.discomfortCostAtLiteral_ne_discomfortCostAt_witness`: exhibits physical parameters `P : CommunityParams 2 1 1` (`IsPhysicalCommunityParams P`) with $\beta = (1, 2)$ and a feasible state `V : CommunityVars 2 1 1` (`IsCommunityFeasible P V`) such that `discomfortCostAtLiteral P V i₀ 0 ≠ discomfortCostAt P V 0` for every choice of `i₀ : Fin 2`.
4. **Amended formulation (`Papers/arxiv-2502.09290/CommunityModel.lean`)**:
   - `Papers.arxiv_2502_09290.discomfortCostAt` defines $\mathbf{C}_{\text{AC}}^t = \sum_{i \in \mathcal{I}} \beta^i (T_{\text{InB}}^{i,t} - T_{\text{InB}}^{i,\text{Pref}})^2$, with nonnegativity (`discomfortCostAt_nonneg`) and convexity (`convexOn_discomfortCostAt`).

---

### 2. Two-Part Tariff (TPT) Per-Slot Peak-Charge Branch Formula (Section 3.1.3)

1. **Compiled source location (`main.tex`, `arXiv:2502.09290v2`, Section 3.1.3, lines 332–338)**:
   ```latex
   \mathbf{C}^{t}_{\text{grid}} =
   \begin{cases}
       \pi_g\sum_{i\in \mathcal{I}} p_{\text{grid}}^{i,t} \Delta t & \\
       \pi_g\sum_{i\in \mathcal{I}} p_{\text{grid}}^{i,t} \Delta t + \pi_{\text{peak}}\max p_{\text{grid}}^{i,t}, & \text{if } p_{\text{grid}}^{i,t} = \max p_{\text{grid}}^{i,t},
   \end{cases}
   ```
2. **Note**:
   The displayed piecewise formula for $\mathbf{C}_{\text{grid}}^t$ omits the guard on the first branch, leaves the community index $i$ unbound in the second-branch condition $p_{\text{grid}}^{i,t} = \max p_{\text{grid}}^{i,t}$, and — when summed over $t \in \mathcal{H}_t$ in `S1` (line 488) — either charges $\pi_{\text{peak}}$ multiple times whenever the peak grid demand is attained at more than one time slot, or misses the peak charge altogether if evaluated at a community index $i_0$ whose demand does not match the global maximum. Under a standard two-part tariff (as described in Section 6, lines 572 and 687: "energy price plus peak price"), the bill over the horizon consists of the volumetric energy cost summed across time slots plus a single demand charge $\pi_{\text{peak}} \max_{t \in \mathcal{H}} \sum_{i \in \mathcal{I}} p_{\text{grid}}^{i,t}$.
3. **Compiling Lean witness (`Papers/arxiv-2502.09290/CommunityModel.lean`)**:
   - `Papers.arxiv_2502_09290.totalGridCostTPT_ne_perSlotBranch_witness`: constructs physical parameters `P : CommunityParams 2 1 2` (`IsPhysicalCommunityParams P`) and a feasible schedule `V : CommunityVars 2 1 2` (`IsCommunityFeasible P V`) over two communities and two time slots for which `∑ t : Fin 2, gridCostAtTPTBranch P V i₀ t ≠ totalGridCostTPT P V` for every choice of `i₀ : Fin 2` (charging the peak twice for `i₀ = 0` and zero times for `i₀ = 1`).
4. **Amended formulation (`Papers/arxiv-2502.09290/CommunityModel.lean`, `ValueStacking.lean`)**:
   - `Papers.arxiv_2502_09290.totalGridCostTPT` and `Papers.arxiv_2502_09290.horizonCostTPT` formalize the horizon-wide two-part tariff objective with a single peak-demand term `P.tptPeakPrice * tptPeakDemand V`, preserving continuity (`continuous_horizonCostTPT`), global MIQP attainment (`exists_isMinOn_horizonCostTPT`), and convexity (`convexOn_horizonCostTPT`).

---

### 3. Decoupling of $p_{\text{V2B}}^{i,t}$ in the Algebraic Constraints of Problem `S1` (Sections 4.1.1 and 4.3)

1. **Compiled source location (`main.tex`, `arXiv:2502.09290v2`, Section 4.1.1 lines 385–390 and Section 4.3 lines 486–491)**:
   - Lines 386–390 (Eq. (21)): $0 \le p_{\text{V2B}}^{i,t} \le \overline{P}_{\text{V2B}}^i$, followed by prose specifying that when $p_{\text{EV,Ex}}^{i,t} > 0$, EVPL export is prioritized to cover the local building net deficit $P_{\text{Bd,load}}^{i,t} + p_{\text{AC}}^{i,t} - p_{\text{renew}}^{i,t}$ via V2B before exporting any surplus to V2G and local energy trading.
   - Lines 486–491 (Problem (27)): $\min \mathbf{C}_{\text{total}}^t = \sum_{t \in \mathcal{H}_t} (\mathbf{C}_{\text{grid}}^t + \mathbf{C}_{\text{battery}}^t + \mathbf{C}_{\text{AC}}^t - \mathbf{R}_{\text{V2G}}^t)$ subject to Eqs. (1)–(24) and Eq. (26).
2. **Note**:
   In the numbered constraint set Eqs. (1)–(24) and Eq. (26) of Problem (27) (`S1`), community net export Eq. (14) is written directly in terms of $p_{\text{EV,Ex}}^{i,t}$ as $p_{\text{Rc,Ex}}^{i,t} = p_{\text{EV,Ex}}^{i,t} - (P_{\text{Bd,load}}^{i,t} + p_{\text{AC}}^{i,t} - p_{\text{renew}}^{i,t})$, so the decision variable $p_{\text{V2B}}^{i,t}$ appears *only* in the box constraint Eq. (21) ($0 \le p_{\text{V2B}}^{i,t} \le \overline{P}_{\text{V2B}}^i$) and does not appear in Eq. (14), Eq. (26), or $\mathbf{C}_{\text{total}}^t$. Consequently, under the literal equation list of Problem (27), $p_{\text{V2B}}^{i,t}$ can be varied freely within $[0, \overline{P}_{\text{V2B}}^i]$ without affecting feasibility or objective cost, even when positive EVPL export is actively offsetting building load.
3. **Compiling Lean witness (`Papers/arxiv-2502.09290/ValueStacking.lean`)**:
   - `Papers.arxiv_2502_09290.v2b_decoupled_in_S1_witness`: exhibits physical parameters `S : StackingParams 1 1 1` (`IsPhysicalStackingParams S`) and two feasible solutions `X₁, X₂ : StackingVars 1 1 1` of `S1` (`IsVSFeasible S X₁`, `IsVSFeasible S X₂`) with positive EVPL export and building load where `X₁` satisfies the Section 4.1.1 priority law (`IsVSCoupledFeasible S X₁`, `X₁.pV2B 0 0 = 1`) while `X₂` sets `X₂.pV2B 0 0 = 0` (`¬ IsV2BPriorityCoupled S X₂`), yet both achieve identical `horizonCostTOU` and `horizonCostTPT` values.
4. **Amended formulation (`Papers/arxiv-2502.09290/ValueStackingModel.lean`, `ValueStacking.lean`)**:
   - `Papers.arxiv_2502_09290.v2bPriorityTarget` and `Papers.arxiv_2502_09290.IsV2BPriorityCoupled` formalize the exact priority allocation law from Section 4.1.1 (verified in both deficit and surplus regimes by `IsV2BPriorityCoupled.pV2B_eq_of_deficit` and `IsV2BPriorityCoupled.pV2B_eq_of_surplus`), and `Papers.arxiv_2502_09290.IsVSCoupledFeasible` couples `IsVSFeasible` with `IsV2BPriorityCoupled`, retaining closedness, compactness, and global optimum attainment (`exists_isMinOn_coupled_horizonCostTOU`, `exists_isMinOn_coupled_horizonCostTPT`).

---

### 4. Boundary Characterization of the Big-$M$ Binary Variable $y^{i,t}$ at $p_{\text{Rc,Ex}}^{i,t} = 0$ (Section 4.1.4)

1. **Compiled source location (`main.tex`, `arXiv:2502.09290v2`, Section 4.1.4, lines 428–438)**:
   - Line 428:
     > Note that $y^{i,t} = 0$ represents $p_{\text{Rc,Ex}}^{i,t} > 0$, and $y^{i,t} = 1$ indicates $p_{\text{Rc,Ex}}^{i,t} \leq 0$.
   - Lines 429–438 (Eq. (26)):
     $$0 \le p_{\text{V2G}}^{i,t} + p_{\text{ETs}}^{i,t} - p_{\text{Rc,Ex}}^{i,t} \le M y^{i,t}, \quad 0 \le p_{\text{grid}}^{i,t} + p_{\text{ETb}}^{i,t} \le M y^{i,t},$$
     $$0 \le p_{\text{V2G}}^{i,t} + p_{\text{ETs}}^{i,t} \le M(1 - y^{i,t}), \quad 0 \le p_{\text{ETb}}^{i,t} + p_{\text{grid}}^{i,t} + p_{\text{Rc,Ex}}^{i,t} \le M(1 - y^{i,t}).$$
2. **Note**:
   Because mixed-integer linear inequalities define closed polyhedral slices, Eq. (26) cannot enforce the strict inequality $p_{\text{Rc,Ex}}^{i,t} > 0$ when $y^{i,t} = 0$. At the boundary $p_{\text{Rc,Ex}}^{i,t} = 0$ (where all four import/export quantities $p_{\text{V2G}}^{i,t}, p_{\text{ETs}}^{i,t}, p_{\text{grid}}^{i,t}, p_{\text{ETb}}^{i,t}$ vanish), *both* $y^{i,t} = 0$ and $y^{i,t} = 1$ satisfy Eq. (26) and all constraints of Problem (27). Notably, however, Eq. (26) is still unconditionally sound for the conditional balance Eq. (25) (`isBigMV2XBalance_implies_isConditionalV2XBalance`), because at $p_{\text{Rc,Ex}}^{i,t} = 0$ the $y^{i,t} = 0$ branch forces $p_{\text{V2G}}^{i,t} + p_{\text{ETs}}^{i,t} = 0$ and $p_{\text{grid}}^{i,t} + p_{\text{ETb}}^{i,t} = 0$, matching the $p_{\text{Rc,Ex}}^{i,t} \le 0$ branch of Eq. (25).
3. **Compiling Lean witness (`Papers/arxiv-2502.09290/ValueStacking.lean`)**:
   - `Papers.arxiv_2502_09290.bigM_boundary_dual_yBin_witness`: constructs physical parameters `S : StackingParams 1 1 1` (`IsPhysicalStackingParams S`) and two `S1`-feasible points `X₀, X₁ : StackingVars 1 1 1` (`IsVSFeasible S X₀`, `IsVSFeasible S X₁`) with `pRcEx 0 0 = 0` such that `X₀.yBin 0 0 = 0` (`¬ (0 < X₀.comm.pRcEx 0 0)`) and `X₁.yBin 0 0 = 1`.
4. **Amended characterization (`Papers/arxiv-2502.09290/ValueStackingModel.lean`)**:
   - `Papers.arxiv_2502_09290.IsBigMV2XBalance.rcEx_nonneg_of_yBin_zero` proves the sharp implication $y^{i,t} = 0 \implies 0 \le p_{\text{Rc,Ex}}^{i,t}$ (alongside $y^{i,t} = 1 \implies p_{\text{Rc,Ex}}^{i,t} \le 0$ in `rcEx_nonpos_of_yBin_one`), while `Papers.arxiv_2502_09290.isBigMV2XBalance_implies_isConditionalV2XBalance` and `Papers.arxiv_2502_09290.exists_bigM_of_isConditional` establish exact soundness and completeness between Eq. (26) and Eq. (25) whenever $M \ge |p_{\text{Rc,Ex}}^{i,t}|$.

---

### 5. Network Variables in the `V2B Alone` Baseline (Section 5.1)

1. **Compiled source location (`main.tex`, `arXiv:2502.09290v2`, Section 5.1, lines 526–528)**:
   The prose list of decision variables for `V2B Alone` omits the distribution-network variables $p^{i,t}$, $q^{i,t}$, and $v^{i,t}$ that are explicitly included in `V2G Alone` and `Energy Trading Alone`.
2. **Formalized formulations (`Papers/arxiv-2502.09290/EvaluationAndBaselines.lean`)**:
   Both the unnetworked baseline (`Papers.arxiv_2502_09290.IsV2BAloneFeasible`) and the network-constrained baseline (`Papers.arxiv_2502_09290.IsV2BAloneNetworkFeasible`) are formalized, with `IsV2BAloneNetworkFeasible.v2bAlone` embedding the network-constrained formulation into the unnetworked one.

## Source & Attribution

- **Title**: *Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties*
- **Author(s)**: Canchen Jiang, Ariel Liebman, Bo Jie, Hao Wang
- **Copyright**: Copyright © 2025 Canchen Jiang, Ariel Liebman, Bo Jie, Hao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09290 (`arXiv:2502.09290`); DOI: https://doi.org/10.1016/j.renene.2025.122668; Renewable Energy, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in namespace `Papers.arxiv_2502_09290` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero open-conjecture assumptions, and zero imported megatheorems:

- **Analytical models, optimization formulations, architectures, and structural theorems (Sections 3–6)**:
  - Complete formalization of the multi-community EVPL, battery state-of-charge (SOC) dynamics, quadratic battery degradation, building RC thermal HVAC model, PV supply balance, and TOU/TPT electricity tariffs (Section 3.1).
  - Complete formalization of the linearized DistFlow radial power-flow equations (`eq16`–`eq22`) and the modified IEEE 33-bus radial feeder graph (`fig:IEEE33bus`) with its six residential community bus locations (Sections 3.2 and 6).
  - Complete formalization of the V2B, V2G, and Mid-Market Rate local energy trading value streams, Big-$M$ mixed-integer linearization (`eq25`–`eq26`), global MIQP compactness and Weierstrass minimum attainment for problem `S1`, and convexity on fixed-binary slices (Sections 4.1 and 4.3).
  - Complete formalization of the `GRU-EN-TFD` forecasting architecture (Min-Max scaling, GRU cell/layer, ProbSparse self-attention, 1D max pooling, Temporal Fusion Decoder with static enrichment, causal self-attention, and ReLU position-wise FFN), the `LSTM` baseline layer, and RMSE evaluation (Section 4.2 and Section 6).
  - Complete formalization of the dynamic shrinking-window rolling-horizon optimization loop (`Algorithm 1`), Bellman suffix decomposition, online execution feasibility, perfect-prediction optimality, and multi-slot forecast-error extra-cost separation (Section 4.3).
  - Complete formalization of all eight baseline and ablation optimization models (`ChargeOnly`, `WithoutV2G`, `WithoutET`, `WithoutV2B`, `V2BAlone`, `V2BAloneNetwork`, `V2GAlone`, `ETAlone`), behind-the-meter V2B dominance over `V2GAlone` and `WithoutV2B`, strict baseline-separation witnesses under both TOU and TPT, relative extra cost (`REC`, `eq27`) and relative $\ell^2$ forecast error metrics (`eq28`–`eq30`), and concrete NEM, NYISO, and ISO-NE tariff parameterizations (Sections 5 and 6).
- **Empirical scope boundary (Section 6)**: Numerical Gurobi/JuMP simulation outputs on external proprietary/historical 2019–2022 electricity market and load datasets (`NEM`, `ISO-NE`, `NYISO`) and empirical Adam training loss curves (`Tab: 1` and Figures 6–18) are numerical experiments whose raw datasets are not part of the `arXiv:2502.09290v2` LaTeX bundle; their governing mathematical formulations, network topology, tariff profiles, and analytical cost-dominance and error-sensitivity properties are formalized directly.

## Module Architecture

| Module | Source Coverage (`main.tex`) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.09290.lean` | Umbrella | Re-exports all eight modules of the formalization. |
| `Papers/arxiv-2502.09290/CommunityModel.lean` | Section 3.1 (lines 250–354, `eq1`–`eq5`, `eq_pv`, `eq23`, `eq31`) | `CommunityParams`, `IsPhysicalCommunityParams`, `CommunityVars`, `IsCommunityFeasible`, EVPL fleet partition, EV SOC telescoping, HVAC RC state rollout, quadratic battery/discomfort convexity, TOU and TPT grid cost functionals, and Section 3.1 discrepancy witnesses. |
| `Papers/arxiv-2502.09290/DistFlowNetwork.lean` | Section 3.2 (lines 356–367, `eq16`–`eq22`) & Section 6 (line 552, `fig:IEEE33bus`) | `FeederParams`, `FeederVars`, `IsDistFlowFeeder`, `IsSubstationAnchored`, telescoped active/reactive power and voltage-drop formulas, voltage antitonicity in `pRcEx`, voltage-violation witness, `ieee33Graph` (`IsTree`), community bus distances, and 33-bus 24-hour feasible flow witness. |
| `Papers/arxiv-2502.09290/ValueStackingModel.lean` | Section 4.1 (lines 379–439, `eq5_2`, `eq9`, `eq10`, `eq14`, `eq24`–`eq26`) | `StackingParams`, `StackingVars` (`TopologicalSpace`, `T2Space`, `AddCommGroup`, `Module ℝ`), `v2gRevenueAt`, `etNetCostAt_eq_zero_of_balance`, `IsConditionalV2XBalance`, `IsBigMV2XBalance` soundness and completeness, and `IsV2BPriorityCoupled` deficit/surplus laws. |
| `Papers/arxiv-2502.09290/ValueStacking.lean` | Section 4.3 (`S1`, lines 473–496) | `IsVSFeasible`, `IsVSCoupledFeasible`, `slotCostTOU`, `horizonCostTOU`, `horizonCostTPT`, closedness, compactness, global MIQP minimum attainment (`exists_isMinOn_*`), fixed-binary slice convexity (`convex_vsFeasible_slice`), Big-$M$ sharpness, and Section 4.1/4.3 discrepancy witnesses. |
| `Papers/arxiv-2502.09290/ForecastingModel.lean` | Section 4.2 (lines 441–470, `fig: GRU-EN-TFD`), Section 6 (lines 570, 788–819, `Tab: 1`) | Featurewise Min-Max scaling (`minMaxNormalizeVec`, `minMaxDenormalizeVec`, `seqRange_eq_gridRange`), `gruLayer` and `lstmLayer` rollouts, gate/state bounds and continuity, `probSparseScore` and `probSparseSelfAttention`, `maxPool1d`, `tfdLayer` (static enrichment, causal `temporalSelfAttention`, ReLU `positionWiseFFN`), `gruEnTfdForecast`, `forecastRMSE`, and `K = 48, H = 24` witnesses. |
| `Papers/arxiv-2502.09290/RollingHorizon.lean` | Section 4.3 (`Fig. 5`, `Algorithm 1`, lines 473–518) | `shrinkingWindow`, causal decision/parameter agreement (`AgreesBefore`, `AgreesAt`, `AgreesParamsUpTo`), `prefixFixedSet`, Bellman tail decomposition (`horizonCostTOU_eq_prefix_add_shrinkingCostTOU`), per-step MIQP attainment, `IsRHOExecutionTOU`/`IsRHOExecutionTPT`, realized feasibility, perfect-prediction optimality + converse, and multi-slot forecast-error extra-cost witness. |
| `Papers/arxiv-2502.09290/EvaluationAndBaselines.lean` | Section 4.1.3 (line 405), Section 5.1 (lines 523–530), Section 5.2 (`eq27`–`eq30`, lines 533–546), Section 6.1 & 6.5 (lines 590, 607, 886) | `midMarketRate`, `IsMidMarketETPrice`, all eight baseline feasible sets and network-constrained MIQP attainment, value-stacking inclusion inequalities, behind-the-meter V2B dominance (`v2x_dominates_v2gAlone_TOU`, `v2x_dominates_v2gAlone_TPT`), `relativeExtraCost` (`REC`), `reBdLoad`/`rePV`/`reEV`, `costReductionPercent`, and `marginalContribution`. |
| `Papers/arxiv-2502.09290/MarketTariffsAndWitnesses.lean` | Section 5.1 & Section 6 (lines 523–530, 552, 572, 576, 590, 613–615, 629, 748–768, 886) | `nemTOUPrice`, `nemTPTEnergyPrice`, `nemTPTPeakPrice`, `usIsoTOUPrice`, 6-community 300-EV 24-hour `sec6CommunityParams` physical admissibility and operational feasibility (`exists_communityFeasible_sec6CommunityParams`), V2B dominance over `WithoutV2B` (`v2x_dominates_withoutV2B_TOU`, `v2x_dominates_withoutV2B_TPT`), and concrete strict baseline-separation witnesses (`v2x_strictly_beats_baselines_TOU_witness`, `v2x_strictly_beats_baselines_TPT_witness`). |

## Source Correspondence Summary

- **Section 3.1 (`eq1`–`eq5`, `eq_pv`, `eq23`, `eq31`)**: `IsCommunityFeasible`, `evSet_pairwiseDisjoint`, `biUnion_evSet_eq_univ`, `sum_evEx_eq_sum_ev`, `ev_charge_mul_discharge_eq_zero`, `evSoc_telescope`, `hvacRcStep_eq`, `hvacTrajectory_eq_stateRollout`, `convexOn_batteryDegradationCostAt`, `convexOn_discomfortCostAt`, `totalGridCostTOU`, `totalGridCostTPT`.
- **Section 3.2 (`eq16`–`eq22`) & Section 6 (`fig:IEEE33bus`)**: `IsDistFlowFeeder`, `pFlow_eq_add_sum`, `qFlow_eq_sub_sum`, `voltage_eq_sub_sum`, `voltage_antitone_of_le_pRcEx`, `exists_voltage_violation_witness`, `ieee33Graph_isTree`, `ieee33CommunityBuses_injective`, `exists_feasible_distFlow_33`.
- **Section 4.1 (`eq5_2`, `eq9`, `eq10`, `eq14`, `eq24`–`eq26`)**: `v2gRevenueAt`, `midMarketRate`, `IsMidMarketETPrice`, `etNetCostAt_eq_zero_of_balance`, `isBigMV2XBalance_implies_isConditionalV2XBalance`, `exists_bigM_of_isConditional`, `et_buy_mul_sell_eq_zero`, `IsV2BPriorityCoupled.pV2B_eq_of_deficit`, `IsV2BPriorityCoupled.pV2B_eq_of_surplus`.
- **Section 4.2 (`GRU-EN-TFD` Architecture, Fig. 4)**: `minMaxDenormalizeVec_minMaxNormalizeVec`, `abs_gruRollout_le`, `abs_lstmLayer_lt_one`, `probSparseScore_nonneg`, `probSparseScore_eq_zero_iff`, `probSparseSelfAttention_mem_Icc`, `temporalSelfAttention_congr_causal`, `continuous_gruEnTfdForecastWithMask`, `forecastRMSE_eq_zero_iff`.
- **Section 4.3 (Problem (27), Algorithm 1)**: `exists_isMinOn_horizonCostTOU`, `exists_isMinOn_horizonCostTPT`, `exists_isMinOn_coupled_horizonCostTOU`, `exists_isMinOn_coupled_horizonCostTPT`, `convex_vsFeasible_slice`, `horizonCostTOU_eq_prefix_add_shrinkingCostTOU`, `exists_isMinOn_rhoStep_TOU`, `isVSFeasible_of_isRHOExecutionTOU`, `isRHOExecutionTOU_of_perfectPrediction`, `isMinOn_of_isRHOExecutionTOU_perfectPrediction`, `exists_rho_perfect_and_forecast_error_witness`.
- **Sections 5 & 6 (Section 5.1 Baselines, Eqs. (28)–(31))**: `exists_isMinOn_v2gAlone_horizonCostTOU`, `exists_isMinOn_etAlone_horizonCostTOU`, `exists_isMinOn_withoutV2B_horizonCostTOU`, `v2x_dominates_v2gAlone_TOU`, `v2x_dominates_v2gAlone_TPT`, `v2x_dominates_withoutV2B_TOU`, `v2x_dominates_withoutV2B_TPT`, `v2x_strictly_beats_baselines_TOU_witness`, `v2x_strictly_beats_baselines_TPT_witness`, `hundred_mul_relativeExtraCost_eq_relativeExcessPercent`, `reBdLoad_eq_double_sum`, `rePV_eq_double_sum`, `reEV_eq_double_sum`, `isPhysical_sec6CommunityParams_markets`, `exists_communityFeasible_sec6CommunityParams`.
