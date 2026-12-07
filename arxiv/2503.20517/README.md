# A Multi-Objective Capacity-Constrained Optimization of Corn Planting Scheduling (`arXiv:2503.20517v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, multi-objective optimization models, GDU
prediction operators, six-step Pareto-front / hypervolume / TOPSIS selection strategy, and
quantitative comparisons in `arXiv:2503.20517v1`.

## Source & Attribution

- **Title**: A Multi-Objective Capacity-Constrained Optimization of Corn Planting Scheduling
- **Authors**: Mingshi Cui, Kunting Qi, Byran Smucker, and Durai Sundarmoorthi
- **Copyright**: Copyright © 2025 Mingshi Cui, Kunting Qi, Byran Smucker, and Durai Sundarmoorthi (retained under the source license below)
- **Source**: https://arxiv.org/abs/2503.20517v1 (`arXiv:2503.20517v1`, submitted 2025-03-26, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is provided without warranties of any kind as set forth in Section 5 of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2503_20517/`, the umbrella module `Papers/arxiv_2503_20517.lean`, and the accompanying `README.md` files are an AI-generated mathematical formalization adapted from `arXiv:2503.20517v1`. Mathematical definitions, optimization criteria, selection operators, and structural properties have been translated into Lean 4 and proved mechanically. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**:
  1. Discrete planting-window feasibility $L(s_i) \le p_i \le U(s_i)$, cumulative daily Growing Degree Unit (GDU) stopping-time harvest days $d^*$, planting-delay monotonicity under $\hat{g}_d \ge 0$, weekly harvest aggregation $h_j(\mathbf{p})$, and seasonal harvest conservation $\sum_{j=1}^W h_j(\mathbf{p}) = \sum_{i=1}^n h(s_i)$ (Section 2.1–2.2, Table 1).
  2. Base Model $\mathbf{f}_1$, First Penalty Model $\mathbf{f}_2$, Second Penalty Model $\mathbf{f}_3$, and the five-objective Scenario 2 capacity-optimization model $(\mathbf{f}_1(\mathbf{p}, \hat{C}), \hat{C})$, together with capacity–waste–weeks conservation bounds, cross-model $r = 1$ identities, power-mean and Jensen median/maximum power inequalities, even-cardinality strict Jensen separation, and conserved-harvest (`364,235` ears) weekly-profile realizability of all three Table 4 criterion vectors (Sections 2.2.1–2.2.3, 3.3, and 4).
  3. Daily GDU simple-averaging forecasts (with two-year non-leap calendar periodicity and unique historical MSE optimality), lag-$l$ sequence window extraction (`1,095` three-year sequences and two-stage `2020` imputed lag-9 rollout), the exact variance identity $\mathrm{MSE} - \mathrm{MAE}^2 = \mathrm{Var}(|\hat{u} - u|)$, sharp `Fin K` $(\mathrm{MAE}, \mathrm{MSE})$ realizability, and `LSTM(2, 80)` strong Pareto dominance at Sites 0 and 1 in Table 2 (Section 3.1).
  4. Reusable Zitzler–Thiele Lebesgue hypervolume indicator (`PaperLib.Optimization.Multiobjective.Hypervolume`), finite-set min–max criterion scaling onto $[0, 1]^I$, Hwang–Yoon TOPSIS multi-criteria selection (`PaperLib.Optimization.Multiobjective.Topsis`) with positive per-criterion scale invariance, positive uniform-weight invariance, and strict Pareto-dominance monotonicity, specialized to the paper's six-step multi-model strategy (`[2, 2, 2, 2]` reference point with sharp $[1, 16]$ hypervolume bounds, Remark 3 global-pooling bound, Table 3 parameter grids $3^4 = 81$ and $3^5 = 243$, and Table 5 cross-team comparisons) plus an end-to-end four-population, `4,620`-schedule corn planting benchmark witnessing `v₂ > v₁ > v₃` and unique TOPSIS schedule selection (Sections 3.2, 4, and 5).
- **External empirical boundary**: As stated in `article.tex` Section 2.1 (line 161), the raw 2021 Syngenta Crop Challenge dataset (`2,569` seed populations and 2009–2019 proprietary site weather records) is subject to a non-disclosure restriction and is not publicly available, and the Supplementary Material referenced in Sections 3.1.2, 3.3, and 4 is not included in the arXiv source bundle. Empirical neural-network training for `LSTM(2, 80)` / `LSTM(3, 80)` and stochastic NSGA-II cluster runs on Miami University's Redhawk Cluster (Section 3.2.2) are therefore external computational artifacts rather than deductive theorems.

## Section-to-Module Mapping

| Source section (`article.tex`, `arXiv:2503.20517v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| §2.1–§2.2 (Section 2, Table 1, Section 2.2) | `Papers.arxiv_2503_20517.Formulation` | `IsPlantingFeasible`, `feasibleSchedules`, `cumGDU`, `harvestDay`, `harvestDay_mono_of_nonneg`, `weeklyHarvest`, `sum_weeklyHarvest_eq_sum_of_feasible`, Table 1 invariants |
| §2.2.1–§2.2.3 (Models 1–3), §3.3 (Scenario 2), §4 Table 4 (Scenario 1, Site 0) | `Papers.arxiv_2503_20517.Models` | `finsetMedian`, `finsetSampleStdDev`, `model1Profile`, `model2Profile`, `model3Profile`, `scenario2Profile`, `sum_le_cap_mul_weeks_add_waste`, `rpow_model2Profile_one_le`, `rpow_model1Profile_zero_le_model3Profile_zero`, Table 4 conserved-harvest profiles & strong dominance |
| §3.1 & Table 2 (Predictive Models, 2019 Holdout Results) | `Papers.arxiv_2503_20517.Prediction` | `simpleAvgPredict`, `isMinOn_meanSqError_const_iff`, `laggedInputSeq`, `imputedYearSeries`, `meanSqError_sub_meanAbsError_sq`, `exists_profile_meanAbsError_and_meanSqError_iff`, Table 2 `Fin 365` realizability & `LSTM(2, 80)` dominance |
| §3.2.1 & §3.2.3 general theory (hypervolume, min–max scaling, TOPSIS) | `PaperLib.Optimization.Multiobjective.Hypervolume`, `PaperLib.Optimization.Multiobjective.Topsis` | `paretoFinset`, `dominatedRegion`, `hypervolume`, `minMaxScale`, `exists_paretoFronts_hypervolume_rank_reversal`, `topsisScore`, `topsisScore_const_weight_pos`, `topsisScore_lt_of_lt`, `isEfficient_of_isMaxOn_topsisScore` |
| §3.2 (Solution Strategy, Remarks 1–3, Table 3, TOPSIS) & §5 Table 5 (Cross-Team Comparison) | `Papers.arxiv_2503_20517.Strategy` | `model1Obj`, `model2Obj`, `model3Obj`, `scenario2Obj`, `strategyFront`, `strategyScaledObj`, `strategyHypervolume`, `strategyHypervolume_mem_Icc`, `strategyHypervolume_le_globalPooledFront`, `exists_isMaxOn_and_isEfficient_model1_topsis`, Table 3 & Table 5 theorems |
| End-to-end intended-domain schedule synthesis (§2.2, §3.2.1, §3.2.3) | `Papers.arxiv_2503_20517.ScheduleBenchmark` | `4`-population, `21`-day, `4,620`-schedule corn planting instance (`cornBench_endToEnd_strategy`, bidirectional cross-model dominance separation, `v₂ = 15/2 > v₁ = 7 > v₃ = 11/2`, unique TOPSIS optimum `cornBenchSchedStar`) |
