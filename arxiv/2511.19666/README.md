# Formalization of arXiv:2511.19666v1 — *Catalyzing System-level Decarbonization: An Analysis of Carbon Matching As An Accounting Framework*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Nikky Avila, Hank He, Reza Rastegar, Jamie Tolan, Tobias Tiecke, and Brian White, *Catalyzing System-level Decarbonization: An Analysis of Carbon Matching As An Accounting Framework* ([arXiv:2511.19666v1](https://arxiv.org/abs/2511.19666v1))
- **Root module**: `Papers/arxiv_2511_19666.lean` (`Papers.arxiv_2511_19666`)
- **Dependencies**: `Mathlib`, `TauCeti`, and `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, zero external megatheorems, and zero `native_decide`.

## Formalization Notes

Three localized discrepancies in `arXiv:2511.19666v1` (the quotient-derivative expression on the second line of Equation (5), the individual transmission-line entries in Table 2, and the inequality direction for negative storage footprints in Appendix A) are documented with compiling Lean counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

This document records three localized statement and table discrepancies encountered when formalizing
`main.tex` (`arXiv:2511.19666v1`, *Catalyzing System-level
Decarbonization: An Analysis of Carbon Matching As An Accounting Framework*, by Nikky Avila, Hank
He, Reza Rastegar, Jamie Tolan, Tobias Tiecke, and Brian White). Each item is paired with a
machine-checked Lean 4 counterexample on genuine power-network carriers satisfying the paper's
standing assumptions, together with the amended statement used in the paper's downstream
derivations.

---

### 1. Quotient Derivative vs. Emissions Partial Derivative in Equation (5)

- **Source location**: Section 2.2.1, Equation (5) (`\label{eqn:mer}`, `main.tex`, lines 151–156)
  in `arXiv:2511.19666v1`:
  $$MER_i = \frac{\Delta \textnormal{System-wide emissions}}{\Delta \textnormal{Demand}} = \frac{\partial}{\partial i} \left(\frac{\textnormal{Emissions}}{\textnormal{Demand}}\right).$$
- **Note**: While the first line $\Delta \textnormal{System-wide emissions} / \Delta \textnormal{Demand}$
  and all calculations in Sections 3–4 define $MER_i$ as the partial derivative of total system
  emissions with respect to demand at bus $i$, $\partial (\textnormal{Emissions}) / \partial l_i$
  (units: $\text{tons CO}_2\text{e}/\text{MWh}$), the second line places $\textnormal{Demand}$
  inside the differentiated fraction, $\frac{\partial}{\partial l_i}\!\left(\frac{\textnormal{Emissions}}{\textnormal{Demand}}\right)$
  (units: $\text{tons CO}_2\text{e}/(\text{MW}^2\cdot\text{h})$). By the quotient rule,
  $$\frac{\partial}{\partial l_i}\!\left(\frac{E_{\mathrm{sys}}(l)}{L_{\mathrm{total}}(l)}\right) = \frac{MER_i \cdot L_{\mathrm{total}}(l) - E_{\mathrm{sys}}(l)}{L_{\mathrm{total}}(l)^2},$$
  which vanishes identically whenever $E_{\mathrm{sys}}(l) = E_0 L_{\mathrm{total}}(l)$ has constant
  positive intensity $E_0 > 0$, and evaluates on the paper's congested three-bus DC OPF network at
  $l_3 = 45\text{ MW}$ ($E_{\mathrm{sys}}(l_3) = 1.8\,l_3 - 54$) to $54 / 45^2 = 2 / 75 \neq 9 / 5 = 1.8$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_19666.erratum1_quotientEmissionsDeriv_linear_ne` and
    `Papers.arxiv_2511_19666.erratum1_singleBus_counterexample` (`Papers/arxiv_2511_19666/Defs.lean`): on a
    positive-demand grid with constant emission intensity $E_0 > 0$,
    `quotientEmissionsDeriv = 0 ≠ E₀ = marginalEmissionsRate`.
  - `Papers.arxiv_2511_19666.erratum1_threeBus_quotientEmissionsDeriv_ne`
    (`Papers/arxiv_2511_19666/ThreeBusAnalysis.lean`): on `baseThreeBusNet` at `baseThreeBusLoad`
    ($45\text{ MW}$ at Bus 3), `quotientEmissionsDeriv = 2 / 75` whereas
    `marginalEmissionsRate = 9 / 5`.
- **Formalized statement**: `Papers.arxiv_2511_19666.marginalEmissionsRate` (`Defs.lean`) defines $MER_i$ as
  $\left.\frac{d}{d\delta} E_{\mathrm{sys}}(l + \delta e_i)\right|_{\delta = 0}$, matching the
  limit of `Papers.arxiv_2511_19666.marginalEmissionsDiffQuot` as $\Delta \to 0$
  (`Papers.arxiv_2511_19666.tendsto_marginalEmissionsDiffQuot_of_hasDerivAt`) and reproducing
  $(MER_1, MER_2, MER_3) = (0.9, 0, 1.8)\text{ ton/MWh}$ on the three-bus DC OPF problem
  (`Papers.arxiv_2511_19666.threeBus_base_marginalEmissionsRate`).

---

### 2. Per-Line Transmission Footprint Entries in Table 2

- **Source location**: Section 3.4, Table 2 (`\label{table:3bus_cf}`, `main.tex`, line 260) in
  `arXiv:2511.19666v1`:
  - Row `"Carbon footprint of Transmission"` lists `Bus 1-2: -27`, `Bus 2-3: -37`, `Bus 1-3: 9`,
    and `Total: -54`, with caption stating that values are *"calculated using the equations in
    Section 4.1.2"*.
- **Note**: First, the three listed individual line numbers sum to
  $-27 + (-37) + 9 = -55 \neq -54$. Second, for the unique cost-minimizing three-bus DC OPF dispatch
  ($g_1 = 30\text{ MW}$, $g_2 = 15\text{ MW}$, $l_3 = 45\text{ MW}$, congested flow
  $f_{23} = 20\text{ MW}$), Kirchhoff's nodal conservation uniquely determines the directed line
  flows $(f_{12}, f_{23}, f_{13}) = (5, 20, 25)\text{ MW}$. Applying Equation (14)
  (`\label{eqn:carbon_footprint_transmission}`, $(MER_{\mathrm{source}} - MER_{\mathrm{sink}}) \times t$)
  with $(MER_1, MER_2, MER_3) = (0.9, 0, 1.8)\text{ ton/MWh}$ yields per-line footprints
  $$((0.9 - 0)\times 5,\; (0 - 1.8)\times 20,\; (0.9 - 1.8)\times 25) = (4.5,\; -36,\; -22.5)\text{ ton/h},$$
  whose sum is $4.5 - 36 - 22.5 = -54\text{ ton/h}$, agreeing with the `Total` column (`-54`) and
  preserving system balance ($81 + 0 - 54 = 27\text{ ton/h}$).
- **Lean counterexample & repaired calculation**:
  - `Papers.arxiv_2511_19666.erratum2_table2_transmission_discrepancy` and
    `Papers.arxiv_2511_19666.threeBus_base_footprints` (`Papers/arxiv_2511_19666/ThreeBusAnalysis.lean`) verify both
    $-27 + (-37) + 9 = -55 \neq -54$ and that every optimal DC OPF solution on `baseThreeBusNet`
    has per-line footprints `![9 / 2, -36, -(45 / 2)] ≠ ![-27, -37, 9]` summing to `-54`.

---

### 3. Inequality Direction for Negative Storage Footprint in Appendix A

- **Source location**: Appendix A (`\label{sec:MER_storage}`, `main.tex`, line 590, immediately
  following Equation `\label{eqn:carbon_footprint_storage}` on lines 584–588) in
  `arXiv:2511.19666v1`.
- **Note**: Equations (20)–(21) define
  $$C_{\mathrm{total},S} = \sum_i MER_{i,c}\times l_i + \sum_i (E_i - MER_{i,g})\times g_i = \sum_i (MER_{i,c} - MER_{i,g})\times s_i,$$
  where $MER_{i,c}$ is the marginal emissions rate when the storage unit consumes/charges ($l_i$)
  and $MER_{i,g}$ is the marginal emissions rate when the storage unit generates/discharges ($g_i$,
  with $E_i = 0$ and $s_i = l_i = g_i$). Line 590 then writes: *"If $MER_{i,g} < MER_{i,c}$, the
  storage facility enjoys a negative emissions footprint and is rewarded for storing energy."*
  Under $s_i > 0$, $MER_{i,g} < MER_{i,c}$ implies $MER_{i,c} - MER_{i,g} > 0$ and therefore
  $C_{\mathrm{total},S} > 0$ (strictly positive); a negative storage footprint occurs when
  $MER_{i,c} < MER_{i,g}$ (charging during low-MER periods and discharging during high-MER periods).
- **Lean counterexample & amended statement**:
  - `Papers.arxiv_2511_19666.erratum3_storageFootprint_pos_of_discharge_lt_charge` and
    `Papers.arxiv_2511_19666.threeBus_twoPeriod_storage_witness`
    (`Papers/arxiv_2511_19666/Storage.lean`) prove that whenever $s \ge 0$ is nonzero
    and $MER_{i,g} < MER_{i,c}$ on active storage nodes, `0 < storageFootprint merCharge merDischarge s`
    (for instance $+9\text{ ton/h} > 0$ when charging on-peak at $1.8$ and discharging off-peak at
    $0$ on the three-bus DC OPF network).
  - `Papers.arxiv_2511_19666.storageNodeFootprint_neg_iff` and
    `Papers.arxiv_2511_19666.storageFootprint_neg_of_charge_lt_discharge` prove the sharp amended condition:
    for $s_i > 0$, $(MER_{i,c} - MER_{i,g}) s_i < 0 \iff MER_{i,c} < MER_{i,g}$ (yielding
    $-9\text{ ton/h} < 0$ when charging off-peak at $0$ and discharging on-peak at $1.8$).

## Source & Attribution

- **Title**: *Catalyzing System-level Decarbonization: An Analysis of Carbon Matching As An Accounting Framework*
- **Author(s)**: Nikky Avila, Hank He, Reza Rastegar, Jamie Tolan, Tobias Tiecke, and Brian White (Meta Platforms Inc)
- **Source**: [https://arxiv.org/abs/2511.19666](https://arxiv.org/abs/2511.19666) (formalized source version: [`arXiv:2511.19666v1`](https://arxiv.org/abs/2511.19666v1), 2025-11-24)
- **Copyright**: Copyright © 2025 Nikky Avila, Hank He, Reza Rastegar, Jamie Tolan, Tobias Tiecke, and Brian White / Meta Platforms Inc (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_19666.lean` and `Papers/arxiv_2511_19666/**/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, derivations, analytical grid optimization models, and theorems were translated into Lean 4 declarations with machine-checked proofs (and localized source discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This formalization covers all mathematical definitions, system-balance proofs, analytical DC Optimal Power Flow (DC OPF) derivations, and temporal energy-storage accounting models in `arXiv:2511.19666v1` (Sections 2, 3, and 4 and Appendix A) under standard Lean axioms:

1. **GHGP and Carbon Matching Accounting Operators (`Defs.lean`)**:
   - Formalizes Scope 1 physical system emissions, Greenhouse Gas Protocol (GHGP) Average Emissions Rate ($AER$), Residual Mix Emissions Rate ($RER$, both general and subset-of-generators formulations), exact $AER \lessgtr RER$ comparison theorems, location-based and market-based node carbon footprints, differential and finite-difference Marginal Emissions Rates ($MER_i$), and load, generation, and directed-network transmission MER footprints over `ElectricalNetwork.directedIncidenceMatrix`.
2. **System Carbon Balance & Double-Counting Analysis (`SystemBalance.lean`)**:
   - Proves GHGP location-based system balance, GHGP market-based system balance under $RER$, the exact double-counting shortfall when $AER$ replaces $RER$ with clean contracted generation, Carbon Matching system balance for spatially uniform $MER$ (together with load-excess and generator-credit consequences when $MER > AER$), and general network system balance $C_{\mathrm{total},L} + C_{\mathrm{total},G} + C_{\mathrm{total},T} = \sum_i E_i g_i$ for spatially varying bus-level $MER_i$ on arbitrary finite directed networks under Kirchhoff nodal power conservation.
3. **Constrained DC Optimal Power Flow & Ruiz–Rudkevich Three-Bus Network (`DCOPF.lean`, `ThreeBus.lean`, `ThreeBusAnalysis.lean`)**:
   - Formulates `DCOPFNetwork` and `DCOPFDispatch` directly over `ElectricalNetwork.lineSusceptanceMatrix` and `ElectricalNetwork.busSusceptanceMatrix`, proving that every DC OPF feasible state satisfies `IsNodalPowerBalanced`.
   - Solves the paper's transmission-constrained three-bus triangle network (`baseThreeBusNet`), proving unique optimal generation $(30, 15, 0)\text{ MW}$ and flows $(5, 20, 25)\text{ MW}$, differentiating the optimization value function (`dcopfOptimalEmissions`, `dcopfOptimalCost`) to establish nodal MERs $(0.9, 0, 1.8)\text{ ton/MWh}$, locational marginal prices $(30, 20, 40)\text{ \$/MWh}$, congested line-capacity MER $-2.7\text{ ton/(MW}\cdot\text{h)}$ (and $0$ on uncongested lines), the $1\text{ ton CO}_2\text{e}$ energy-budget comparison ($5/3\text{ MWh}$ vs. $5/9\text{ MWh}$), Section 4.3 deliverability sensitivity (`cap23 = 20` vs. `cap23 = 40`), and the Section 3.6 $+5\text{ MW}$ Bus-3 load and Bus-2 clean-capacity expansion (where clean generation at Bus 2 drops from $15\text{ MW}$ to $10\text{ MW}$ while emissions rise from $27$ to $36\text{ ton/h}$).
4. **Responsiveness, Carbon Capture Sensitivity, and Multi-Period Storage (`Responsiveness.lean`, `Storage.lean`)**:
   - Models the Section 4.2 two-generator network on `DCOPFNetwork (Fin 4) (Fin 3)`, proving the $0 \to 1\text{ ton/MWh}$ step-change responsiveness of $MER$ (existing $80\text{ MW}$ load footprint $0 \to 80\text{ ton/h}$, clean generator credit $-90\text{ ton/h}$) alongside GHGP location-based ($AER: 0 \to 0.1$) and $70\text{ MW}$-contracted market-based ($RER: 0 \to 1/3$, footprints $10/3$ and $20/3\text{ ton/h}$) allocations.
   - Proves generator MER footprint monotonicity under carbon-capture intensity reductions (Section 4.4) and Appendix A's multi-period temporal system balance with energy storage, instantiated on a two-period off-peak/peak three-bus DC OPF storage schedule.

*Omitted empirical plot section*: Section 5 (`\label{sec:texas}`, `main.tex:526-551`) presents qualitative visual commentary on external `PyPSA-USA` plots of a 75-bus ERCOT snapshot without closed-form equations or parameter tables in the TeX source; its underlying network conservation property is proved in full generality for arbitrary finite topologies by `Papers.arxiv_2511_19666.mer_varying_system_balance` and `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible.totalMerFootprint_eq`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2511.19666v1`) | Lean Module | Key Declarations (`Papers.arxiv_2511_19666.*`) |
|:--- |:--- |:--- |
| Sec. 2.1.1, Eqs. `\label{eqn:aer}`, `\label{eqn:res_mix}` & $RER$ vs. $AER$ | `Defs.lean` | `totalPower`, `systemEmissions`, `averageEmissionsRate`, `residualEmissionsRate`, `residualEmissionsRateFinset`, `averageEmissionsRate_lt_residualEmissionsRate_iff`, `residualEmissionsRate_le_averageEmissionsRate_iff`, `residualEmissionsRate_lt_averageEmissionsRate_iff`, `averageEmissionsRate_lt_residualEmissionsRateFinset_iff` |
| Sec. 2.1.2, Eqs. `\label{eqn:AER_cf_node}`, `\label{eqn:aer_cf_market_node}` | `Defs.lean` | `locationFootprint`, `ghgpLocationFootprint`, `marketFootprint`, `ghgpMarketFootprint` |
| Sec. 2.2, Eqs. `\label{eqn:mer}`, `\label{eqn:mer_carbon_footprint_load_node}` | `Defs.lean`, `ThreeBusAnalysis.lean` | `marginalEmissionsDiffQuot`, `marginalEmissionsRate`, `marginalEmissionsRate_eq_of_hasDerivAt`, `tendsto_marginalEmissionsDiffQuot_of_hasDerivAt`, `quotientEmissionsDeriv`, `erratum1_quotientEmissionsDeriv_linear_ne`, `erratum1_threeBus_quotientEmissionsDeriv_ne`, `merLoadFootprint` |
| Sec. 3.1–3.3, DC OPF & parametric 3-bus optimality | `DCOPF.lean`, `ThreeBus.lean` | `DCOPFNetwork`, `DCOPFDispatch`, `DCOPFNetwork.IsDCOPFFeasible`, `DCOPFNetwork.IsDCOPFOptimal`, `dcopfOptimalEmissions`, `dcopfOptimalCost`, `threeBusNet`, `baseThreeBusNet`, `threeBus_congested_isDCOPFOptimal`, `threeBus_congested_unique_gen_and_flow`, `threeBus_congested_unique_dispatch_of_slack`, `threeBus_uncongested_isDCOPFOptimal`, `threeBus_uncongested_marginalEmissionsRate` |
| Sec. 3.4, Table `\label{table:variables}` & Table `\label{table:3bus_cf}` | `ThreeBusAnalysis.lean` | `threeBus_base_optimal_solution`, `threeBus_base_marginalEmissionsRate`, `threeBus_base_locationalMarginalPrice`, `threeBus_congested_bus3_dispatch_sensitivity`, `threeBus_line23_mer`, `threeBus_uncongested_lines_mer`, `threeBus_base_footprints`, `erratum2_table2_transmission_discrepancy` |
| Sec. 3.5 (1 ton $\mathrm{CO_2e}$), Sec. 3.6, Sec. 4.3 | `ThreeBusAnalysis.lean` | `threeBus_one_ton_energy_comparison`, `threeBus_proposed_expansion`, `threeBus_deliverability_comparison` |
| Sec. 4.1.1, Eqs. `\label{eqn:footprint_balance}`–`\label{eqn:aer_cf_market}` | `SystemBalance.lean` | `ghgp_location_system_balance`, `ghgp_location_system_balance_of_nonneg`, `ghgp_market_system_balance`, `ghgp_market_system_balance_finset`, `ghgp_market_naive_aer_diff`, `ghgp_market_naive_aer_eq_iff`, `ghgp_market_naive_aer_lt_systemEmissions`, `ghgp_market_naive_aer_lt_systemEmissions_finset`, `ghgp_market_naive_aer_lt_of_zero_contracted` |
| Sec. 4.1.2, Eqs. `\label{eqn:carbon_footprint_load}`–`\label{eqn:mer_proof_node_level}` | `Defs.lean`, `SystemBalance.lean`, `Responsiveness.lean` | `totalLoadFootprint`, `totalGenFootprint`, `totalTransFootprint`, `totalMerFootprint`, `IsNodalPowerBalanced`, `mer_constant_system_balance`, `mer_constant_eq_aer_form`, `mer_gt_aer_load_exceeds_systemEmissions`, `mer_gt_aer_gen_footprint_neg`, `mer_gt_aer_of_marginalEmissionsRate_const`, `sum_netTransmissionIn_mul_mer_eq`, `mer_varying_system_balance`, `DCOPFNetwork.IsDCOPFFeasible.totalMerFootprint_eq` |
| Sec. 4.2 (Responsiveness) | `Responsiveness.lean` | `responsivenessNet`, `responsivenessNet_isDCOPFOptimal`, `responsivenessNet_mer_below_90`, `responsivenessNet_mer_below_90_of_nonneg`, `responsivenessNet_mer_above_90`, `responsivenessNet_mer_above_90_of_nonneg`, `responsiveness_initial_state`, `responsiveness_final_state` |
| Sec. 4.4 (Carbon capture) & Appendix A | `Storage.lean` | `merGenFootprint_lt_of_emissionRate_lt`, `merGenFootprint_neg_iff_of_pos`, `storageFootprintGeneral`, `storageFootprint`, `storageFootprintGeneral_zero_same_eq`, `storageFootprint_eq_zero_of_eq`, `storageNodeFootprint_neg_iff`, `storageFootprint_neg_of_charge_lt_discharge`, `erratum3_storageFootprint_pos_of_discharge_lt_charge`, `mer_temporal_system_balance`, `temporalStorageFootprint`, `mer_temporal_storage_system_balance`, `mer_twoPeriod_storage_system_balance`, `threeBus_twoPeriod_storage_witness` |

## Building

```bash
lake build
```
