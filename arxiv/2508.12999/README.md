# Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling Problem (`arXiv:2508.12999v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all definitions, assumptions, lemmas, propositions, corollaries, theorems, and analytical storage benchmarks from `arXiv:2508.12999v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record subtle hypothesis and quantifier conventions encountered when translating `arXiv:2508.12999v1` (*"Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling Problem"*, Eléa Prat, Richard Martin Lusby, and Pierre Pinson) into Lean 4 under standard Lean axioms. Each item applies to `arXiv:2508.12999v1` and is accompanied by a compiling Lean 4 counterexample on admissible storage carriers alongside the corresponding amended theorem(s).

---

### 1. Proposition 1(2) and Proposition 1(3) — Implicit LP Feasibility When `S̲ > 0` and `ρ < 1`

- **Source location (`arXiv:2508.12999v1`)**: `sections/sections.tex`, lines 249–256, Proposition 1, items 2 and 3; proof in `sections/appendix.tex`, lines 2–51.
- **Source statement**:
  - Item 2: *"If `η = 1`, `X^{LP*} ∩ X^{CC} ≠ ∅`."*
  - Item 3: *"If `T^- = ∅`, `X^{LP*} ∩ X^{CC} ≠ ∅`."*
- **Observation**: Subsection 2.1 (`sections/sections.tex:82-106`) permits a strictly positive lower capacity bound `0 < S̲ < S̄` together with self-discharge `0 < ρ < 1`, while Assumption 1 (`\label{ass3}`, `(1 - ρ) S̄ ≤ Δt η^C P̄^C`) is stated separately at lines 116–118 and is not assumed in Proposition 1. When `(1 - ρ) S^{init} > Δt η^C P̄^C` at `S^{init} = S̲ > 0`, even maximum charging in the first period leaves `s_1 = ρ S^{init} + Δt η^C P̄^C < S̲`, so the linear relaxation feasible set `X^{LP}` is empty (`X^{LP*} = ∅`), and consequently `X^{LP*} ∩ X^{CC} = ∅`. Note that when `S̲ = 0` (as in the numerical illustrations of Subsection 3.3) or when Assumption 1 holds, `X^{LP}` is always nonempty (`exists_isLPFeasible_of_sMin_eq_zero`, `exists_isLPFeasible_of_isLeakageRecoverable`).
- **Lean counterexamples & amended statements (`Papers/arxiv_2508_12999/IdealCases.lean`)**:
  - Counterexamples on `T = 2` (`Δt = 1`, `S̲ = 1`, `S̄ = 2`, `S^{init} = 1`, `η^C = η^D = 1`, `ρ = 1/2`, `P̄^C = P̄^D = 1/5`, `C = (1, 1)`):
    - `Papers.arxiv_2508_12999.EnergyStorage.prop1_part2_literal_counterexample`
    - `Papers.arxiv_2508_12999.EnergyStorage.prop1_part3_literal_counterexample`
  - Amended statements (under nonempty `X^{LP}`, Assumption 1, or `S̲ = 0`):
    - `Papers.arxiv_2508_12999.EnergyStorage.prop1_part2_of_isLPFeasible`, `prop1_part2_of_isLeakageRecoverable`, `prop1_part2_of_sMin_eq_zero`
    - `Papers.arxiv_2508_12999.EnergyStorage.prop1_part3_of_isLPFeasible`, `prop1_part3_of_isLeakageRecoverable`, `prop1_part3_of_sMin_eq_zero`

---

### 2. Lemma 1 — Per-Solution versus Cross-Solution Quantification Under Tied Negative Prices

- **Source location (`arXiv:2508.12999v1`)**: `sections/sections.tex`, lines 412–415, Lemma 1; proof in `sections/appendix.tex`, lines 55–85.
- **Source statement**: *"For problem `\eqref{pb:opt}`, under Assumption `\ref{ass}`, considering `t ∈ T^-`, if the optimal solution is to net charge the maximum quantity, i.e. `s_t^* - ρ s_{t-1}^* = Δt η^C P̄^C` (with `s_0^* = S^{init}`), or to net discharge the maximum quantity, i.e. `s_t^* - ρ s_{t-1}^* = -Δt (1 / η^D) P̄^D`, simultaneous charge and discharge is not optimal. In contrast, if this condition is not satisfied, simultaneous charge and discharge will occur at `t` in any optimal solution."*
- **Observation**: As shown in `appendix.tex:56-85`, for each individual LP-optimal schedule `x*`, simultaneous charge and discharge occurs at `t ∈ T^-` if and only if its net energy step `β_t^* = s_t^* - ρ s_{t-1}^*` lies strictly between `-Δt (1 / η^D) P̄^D` and `Δt η^C P̄^C`. When multiple LP-optimal state trajectories exist (for instance under tied negative prices `C = (-1, -1)` with `Δt = 1`, `ρ = 1`, `S̲ = 0`, `S̄ = 1`, `S^{init} = 0`, `η^C = 1`, `η^D = 1/2`, `P̄^C = 1`, `P̄^D = 1/2`), one LP-optimal schedule `x` can have an interior step `β_1 = 1/2` (and exhibit simultaneous charge and discharge at `t = 1`) while another LP-optimal schedule `y` attains the boundary step `β_1 = 1 = Δt η^C P̄^C` with zero discharge at `t = 1` (concentrating simultaneous charge and discharge in `t = 2`).
- **Lean counterexample & amended statements (`Papers/arxiv_2508_12999/InexactConditions.lean`)**:
  - Counterexample satisfying all standing assumptions as well as Assumptions 1 and 2:
    - `Papers.arxiv_2508_12999.EnergyStorage.lemma1_cross_solution_counterexample`
  - Per-solution equivalence and same-trajectory universal form:
    - `Papers.arxiv_2508_12999.EnergyStorage.lemma1_iff`
    - `Papers.arxiv_2508_12999.EnergyStorage.lemma1`

---

### 3. Theorem 2 — Implicit LP Feasibility When `S̲ > 0` and `ρ < 1` (and Exponent Comparison)

- **Source location (`arXiv:2508.12999v1`)**: `sections/sections.tex`, lines 643–649, Theorem 2; proof in `sections/appendix.tex`, lines 134–262.
- **Source statement**: *"Suppose that Assumption `\ref{ass}` holds. Under the following conditions, relaxation `\eqref{pb:opt}` is exact: (1) `T = T_1^+ ∪ T_1^- ∪ T_2^+`, with `T_1^- = [τ_1, τ_2] ≠ ∅`; (2) `ρ^{τ_2 - τ_1} ( max { ρ^{τ_1 - 1} S^{init} - Δt (1 / η^D) P̄^D (∑_{t=1}^{τ_1 - 1} ρ^{τ_1 - 1 - t}), S̲ } ) + Δt η^C P̄^C (∑_{t=τ_1}^{τ_2} ρ^{τ_2 - t}) ≤ S̄`."*
- **Observation**:
  1. Unlike Theorems 1 and 3 (`sections/sections.tex:515, 745`), Theorem 2 assumes only Assumption 2 (`\ref{ass}`) without Assumption 1 or nonemptiness of `X^{LP}`. When `S̲ > 0` and `ρ < 1`, all hypotheses of Theorem 2 can hold while self-discharge in `T_1^+` prevents any schedule from maintaining `s_t ≥ S̲`, leaving `X^{LP} = ∅` and `X^{LP*} ∩ X^{CC} = ∅`. Conversely, once `X^{LP} ≠ ∅` holds (in particular whenever Assumption 1 holds or `S̲ = 0`), Theorem 2 holds without separately assuming Assumption 1, because reaching `s_t^* = S̄` in Case 2 of `appendix.tex:200` automatically entails `(1 - ρ) S̄ ≤ Δt η^C P̄^C` (`IsLPFeasible.isLeakageRecoverable_of_state_eq_sMax`).
  2. Condition 2 at line 647 writes the leading factor `ρ^{τ_2 - τ_1}`, whereas telescoping across the `τ_2 - τ_1 + 1` periods of `[τ_1, τ_2]` (`appendix.tex:225`, matching Theorem 3 at line 749 with `n_1 = τ_2 - τ_1 + 1`) gives `ρ^{τ_2 - τ_1 + 1}`. Because `0 < ρ ≤ 1` and `max { ... , S̲ } ≥ S̲ ≥ 0`, `ρ^{τ_2 - τ_1 + 1}` is smaller than or equal to `ρ^{τ_2 - τ_1}`, so the printed bound is conservative and both exponents yield exactness once `X^{LP} ≠ ∅`.
- **Lean counterexample & amended statements (`Papers/arxiv_2508_12999/SingleNegExact.lean`)**:
  - Counterexample on `T = 2` (`Δt = 1`, `S̲ = 1`, `S̄ = 2`, `S^{init} = 1`, `η^C = 1/2`, `η^D = 1`, `ρ = 1/2`, `P̄^C = P̄^D = 1/5`, `C = (1, -1)`):
    - `Papers.arxiv_2508_12999.EnergyStorage.theorem2_literal_counterexample`
  - Amended statements (both sharp `ρ^{τ_2 - τ_1 + 1}` and printed `ρ^{τ_2 - τ_1}` forms, plus Assumption 1 and `S̲ = 0` specializations):
    - `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_isLPFeasible`
    - `Papers.arxiv_2508_12999.EnergyStorage.theorem2_literal_exp_of_isLPFeasible`
    - `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_isLeakageRecoverable`
    - `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_sMin_eq_zero`

## Source & Attribution

- **Title**: *Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling Problem*
- **Author(s)**: Eléa Prat, Richard Martin Lusby, Pierre Pinson
- **Copyright**: Copyright © 2025 Eléa Prat, Richard Martin Lusby, Pierre Pinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12999 (`arXiv:2508.12999v1`); `arXiv math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2508.12999v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized arXiv version**: `arXiv:2508.12999v1` (submitted 2025-08-18).
- **Mathematical coverage**:
  - **Section 2 (`Defs.lean`, `Dynamics.lean`, `Formulations.lean`)**: Continuous-dispatch storage system dynamics over a finite discrete horizon `Fin T`, self-discharge retention `ρ ∈ (0, 1]`, charging/discharging efficiencies `η^C, η^D ∈ (0, 1]`, round-trip efficiency `η = η^C η^D`, Assumption 1 (`IsLeakageRecoverable`), Definitions 1–3 (`chargeSpeed`, `chargeDuration`, `dischargeSpeed`, `dischargeDuration`, `HasSimultaneousCD`, `IsExactRelaxation`), non-linear complementarity (`IsCCFeasible`, `IsCCOptimal`), binary MILP (`IsMILPFeasible`, `IsMILPOptimal`), linear relaxation (`IsLPFeasible`, `IsLPOptimal`), equivalence between the complementarity and MILP models, compactness of the feasible sets, and Weierstrass attainment of optimal schedules.
  - **Section 3 & Appendices A–B (`Cancellation.lean`, `IdealCases.lean`)**: Karush–Kuhn–Tucker optimality system (`IsLPKKTPoint`, sufficiency `IsLPKKTPoint.isLPOptimal`, simultaneous-mode multiplier identity `IsLPKKTPoint.simultaneous_cd_eq`), net-energy-preserving simultaneous charge/discharge cancellation (`cancelSimultaneousCD`), Proposition 1(1)–(3), Assumption 2 (`IsLossyAndNegPrice`), Corollary 1 (`corol1`, `corol1_zero_price_alt`, `corol1_dichotomy`), and optimality equivalence of the refined MILP relaxation (`IsRefinedMILPFeasible`, `IsRefinedMILPOptimal`, `exists_isMILPOptimal_of_isRefinedMILPOptimal`, `exists_isRefinedMILPOptimal_and_isMILPOptimal`), which restricts binary exclusivity variables to strictly negative-price periods.
  - **Section 4 & Appendices C–G (`InexactConditions.lean`, `SingleNegExact.lean`, `ExactConditions.lean`)**:
    - *Lemma 1* (`lemma1`, `lemma1_iff`): single-period net-energy characterization of simultaneous charge and discharge at strictly negative-price periods.
    - *Corollary 2* (`corol2`, `corol2_exists_optimal_and_forall_simultaneous`, `corol2_of_rho_eq_one`): single-period fast-charging/fast-discharging sufficient condition for inexact relaxation.
    - *Theorem 1* (`theorem1`, `theorem1_of_disjoint`, `theorem1_of_isNegPriceInterval`): multi-period sufficient condition for inexact relaxation over a longest contiguous strictly negative-price interval `[τ₁, τ₂]` of length `n̄`, valid across arbitrary multi-interval negative-price profiles.
    - *Theorem 2* (`theorem2_of_isLPFeasible`, `theorem2_literal_exp_of_isLPFeasible`, `theorem2_of_isLeakageRecoverable`, `theorem2_of_sMin_eq_zero`, `theorem2_of_rho_eq_one_sInit_eq_sMin`): sufficient condition for exact relaxation when strictly negative prices occur in a single contiguous interval `[τ₁, τ₂]`, including the timeline perturbation structure of `figures/proof_1.tex` and `figures/proof_2.tex`.
    - *Theorem 3* (`theorem3`, `theorem3_of_decomposition`): general sufficient condition for exact relaxation across arbitrary alternating nonnegative-price and strictly negative-price regimes via the upper-envelope recurrence `hatS`, together with the 72-hour fast-versus-slow storage benchmark of Tables 5–6 (`table6_fast_exceeds_sMax`, `table6_slow_envelope_eq`, `table6_slow_isExactRelaxation`).
  - **Empirical plots**: Market time-series plots from the 2023 DK1 day-ahead electricity market (`figures/Example_*.pdf`) are empirical illustrations; the analytical 72-hour benchmark of Tables 5–6 is formalized directly in `ExactConditions.lean`.

## Module Structure & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2508_12999` (primarily `Papers.arxiv_2508_12999.EnergyStorage`) and are re-exported by `Papers/arxiv_2508_12999.lean`.

| Source item (`arXiv:2508.12999v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2.1, `\eqref{eq:update}`–`\eqref{eq:bounds_pd}` | `Defs.lean` | `StorageDevice`, `StorageDevice.IsAdmissible`, `EnergyStorage`, `StorageSchedule`, `HasStorageDynamics`, `HasStorageBounds`, `IsLPFeasible` |
| Section 2.1, `\eqref{eq:s_calc}` | `Dynamics.lean` | `geomSum`, `chargeAffineStep`, `IsLPFeasible.stateAt_eq_of_le`, `IsLPFeasible.state_Icc_eq`, `IsLPFeasible.prevState_eq` |
| Assumption 1 (`\label{ass3}`, `sections.tex:116-118`) | `Defs.lean`, `Dynamics.lean` | `EnergyStorage.IsLeakageRecoverable`, `exists_isLPFeasible_of_isLeakageRecoverable` |
| Definition 1 (`sections.tex:123-134`) | `Defs.lean` | `EnergyStorage.chargeSpeed`, `EnergyStorage.chargeDuration`, `EnergyStorage.dischargeSpeed`, `EnergyStorage.dischargeDuration` |
| Definition 2 (`sections.tex:140-142`) | `Defs.lean` | `EnergyStorage.HasSimultaneousCDAt`, `EnergyStorage.HasSimultaneousCD` |
| Section 2.2, `\eqref{eq:obj}`–`\eqref{pb:opt}`, Definition 3 (`sections.tex:202-205`) | `Formulations.lean` | `profit`, `IsCCFeasible`, `IsMILPFeasible`, `IsLPOptimal`, `IsCCOptimal`, `IsMILPOptimal`, `IsExactRelaxation`, `exists_isMILPOptimal_iff_isCCOptimal` |
| Section 2.4 (`sections.tex:228-238`) | `Defs.lean`, `ExactConditions.lean` | `negPriceSet`, `nonnegPriceSet`, `zeroPriceSet`, `posPriceSet`, `IsPriceRegimeDecomposition`, `regimeBlocks` |
| Appendix A, `\eqref{pb:kkts}`, `\eqref{eq:contract}` | `Cancellation.lean` | `DualMultipliers`, `IsLPKKTPoint`, `IsLPKKTPoint.simultaneous_cd_eq`, `IsLPKKTPoint.isLPOptimal`, `cancelSimultaneousCD` |
| Proposition 1 (`\label{prop1}`, `sections.tex:249-256`) | `IdealCases.lean` | `prop1_part1`, `prop1_part1_isExactRelaxation`, `prop1_part2_of_isLPFeasible`, `prop1_part2_of_isLeakageRecoverable`, `prop1_part3_of_isLPFeasible`, `prop1_part3_of_isLeakageRecoverable` |
| Assumption 2 (`\label{ass}`, `sections.tex:268-270`) | `Defs.lean` | `EnergyStorage.IsLossyAndNegPrice` |
| Corollary 1 & Refined MILP `\eqref{pb:opt_milp_2}` (`sections.tex:275-294`) | `Formulations.lean`, `IdealCases.lean` | `corol1`, `corol1_zero_price_alt`, `corol1_dichotomy`, `IsRefinedMILPFeasible`, `IsRefinedMILPOptimal`, `exists_isMILPOptimal_of_isRefinedMILPOptimal`, `exists_isRefinedMILPOptimal_and_isMILPOptimal` |
| Lemma 1 (`\label{lemma1}`, `sections.tex:412-415`) | `InexactConditions.lean` | `hasSimultaneousCDAt_iff_netStateStep_ne`, `lemma1`, `lemma1_iff` |
| Corollary 2 (`\label{corol2}`, `sections.tex:428-436`) | `InexactConditions.lean` | `corol2`, `corol2_exists_optimal_and_forall_simultaneous`, `corol2_of_rho_eq_one` |
| Theorem 1 (`\label{theorem1}`, `sections.tex:514-520`) | `InexactConditions.lean` | `IsLongestNegPriceInterval`, `maxNegRunLength`, `theorem1BoundarySet`, `theorem1DisjointBoundarySet`, `theorem1_of_isNegPriceInterval`, `theorem1_of_disjoint`, `theorem1` |
| Theorem 2 (`\label{theorem2}`, `sections.tex:643-653`) | `SingleNegExact.lean` | `HasSingleNegPriceInterval`, `theorem2_of_isLPFeasible`, `theorem2_literal_exp_of_isLPFeasible`, `theorem2_of_isLeakageRecoverable`, `theorem2_of_sMin_eq_zero`, `theorem2_of_rho_eq_one_sInit_eq_sMin` |
| Theorem 3 & Tables 5–6 (`\label{theorem3}`, `sections.tex:744-805`) | `ExactConditions.lean` | `regimeEnvelopeStep`, `regimeEnvelopeList`, `hatS`, `hatS_zero`, `hatS_succ`, `theorem3_of_decomposition`, `theorem3`, `table6_fast_exceeds_sMax`, `table6_slow_envelope_eq`, `table6_slow_isExactRelaxation` |

See `## Formalization Notes` for statement notes and compiling counterexamples documented during formalization.
