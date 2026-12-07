# Lean 4 Formalization of Santosuosso–Klinz–Wogrin (`arXiv:2510.09357v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical models, guarantees, algorithms, and asymptotic/stakeholder bounds in *What Are We Clustering For? Establishing Performance Guarantees for Time Series Aggregation in Generation Expansion Planning* (`arXiv:2510.09357v1`, compiled source `elsarticle-template-num.tex`), exported via [`Papers/arxiv_2510_09357.lean`](Papers/arxiv_2510_09357/) inside `namespace Papers.arxiv_2510_09357`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled source `elsarticle-template-num.tex` (`arXiv:2510.09357v1`, Luca Santosuosso, Bettina Klinz, and Sonja Wogrin, *What Are We Clustering For? Establishing Performance Guarantees for Time Series Aggregation in Generation Expansion Planning*). All counterexamples and amended theorems are proved inside `namespace Papers.arxiv_2510_09357` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Literal initial-state aggregated MIQP lower bound (`\label{prop:aggregated_bound_result_MIQP}`, lines 537–539)

#### Discrepancy in compiled source

In Section 2.3 (`\label{subsec:aggregated_models}`, `elsarticle-template-num.tex:418-420`), the aggregated storage state variable is defined as the cluster-initial state $\hat{\boldsymbol{s}}_k \coloneqq \boldsymbol{s}_{\min(\boldsymbol{T}_k)}$. The aggregated MIQP formulation `\label{MIQP_aggregated_investment_model}` (`elsarticle-template-num.tex:472-477`) defines the regularization vector $\hat{\boldsymbol{z}}^{\mathrm{op}}_k$ using $\hat{\boldsymbol{s}}_k$ (`elsarticle-template-num.tex:479`) and penalizes

$$\sum_{k \in \boldsymbol{K}} T_k \left\|\mathbf{A} \hat{\boldsymbol{z}}^{\mathrm{op}}_k - \frac{1}{T_k} \sum_{t \in \boldsymbol{T}_k} \boldsymbol{Z}^{\mathrm{ref}}_t \right\|_2^2.$$

However, the proof of Proposition 1 (`\label{prop:aggregated_bound}`, `elsarticle-template-num.tex:566-569`) rewrites $\mathbf{A}\hat{\boldsymbol{z}}^{\mathrm{op}}_k$ as $\frac{1}{T_k}\sum_{t \in \boldsymbol{T}_k} \mathbf{A}\boldsymbol{z}^{\mathrm{op}}_t$, which does not hold on the storage-state block because $\hat{\boldsymbol{s}}_k = \boldsymbol{s}_{\min(\boldsymbol{T}_k)}$ is the initial state of cluster $k$ rather than the cluster average $\frac{1}{T_k}\sum_{t \in \boldsymbol{T}_k} \boldsymbol{s}_t$. Whenever $\mathbf{A}$ has nonzero columns on the storage-state block—including the paper's motivating example `\label{storage_quadratic_penalty}` (`elsarticle-template-num.tex:375-385`)—both Proposition 1's MIQP inequality `\label{prop:aggregated_bound_result_MIQP}` (`elsarticle-template-num.tex:537-539`) and monotonicity under chronological refinement in Section 2.6 (`elsarticle-template-num.tex:689`) can fail.

#### Verified Lean 4 counterexamples

1. **Lower-bound reversal (`LowerBounds.lean`)**: On `miqpErratumProgram` ($G = 1$, $N = 1$, $T = 3$, all parameters strictly positive via `miqpErratumProgram_pos`), chronological clustering `miqpErratumClusters` ($K = 2$, `T₀ = {0, 1}`, `T₁ = {2}`), reference trajectory `miqpErratumZRef = ![![0], ![1/2], ![1/2]]`, and the paper's storage-state penalty matrix `storagePenaltyMatrix 1 1`:
   - `isMinOn_miqpErratumFullMin` proves that `miqpErratumFullMin` is a global minimizer of `fullMIQPObj` with optimal value `21 / 20` (`fullMIQPObj_miqpErratumFullMin`).
   - `isMinOn_miqpErratumAggMin` proves that `miqpErratumAggMin` is a global minimizer of `aggMIQPObj` with optimal value `47 / 40` (`aggMIQPObj_miqpErratumAggMin`), with identical binary investment vector (`miqpErratumAggMin_b_eq_fullMin`).
   - `Papers.arxiv_2510_09357.miqpErratum_fullMIQPObj_lt_aggMIQPObj` proves `21 / 20 < 47 / 40` and `¬ (aggMIQPObj ... ≤ fullMIQPObj ...)`.

2. **Refinement non-monotonicity (`RefinementGuarantees.lean`)**: On the same `miqpErratumProgram`, `miqpErratumFineClusters` ($K_2 = 3$ singletons) satisfies `isClusterRefinement_miqpErratum_fine`, yet `Papers.arxiv_2510_09357.miqpErratum_refinement_strict_decrease` proves that the optimal literal initial-state aggregated MIQP value strictly decreases from `47 / 40` to `21 / 20`.

#### Formalized adjusted formulations

Both structural repairs are formalized completely across lower bounds, fixed-binary sandwiches, Algorithm 1 (`tsaRun` and `tsaTerminationIter`), refinement monotonicity, Benders comparison, infinite-horizon limits, and stakeholder no-regret bounds:

1. **Storage-state-independent matrix `IsStateIndependentMatrix A`**: Restricting to matrices whose storage-state columns vanish restores the literal initial-state aggregated MIQP lower bound (`aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix`), two-sided sandwich (`miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix`), Algorithm 1 soundness (`tsaRun_miqp_sound`, `tsaTerminationIter_miqp_sound`), refinement monotonicity (`sInf_aggMIQPObj_chain_mono_of_isStateIndependentMatrix`), infinite-horizon bounds (`long_term_operational_bounds_miqp_tsaRun`), and stakeholder no-regret bounds (`noRegret_genCap_miqp_tsaRun`, `noRegret_stoCap_miqp_tsaRun`).
2. **Cluster-average storage state in the quadratic penalty (`AggAvgStateDecision`, `aggAvgStateMIQPObj`)**: Retaining $\hat{\boldsymbol{s}}_k = \boldsymbol{s}_{\min(\boldsymbol{T}_k)}$ in the inter-cluster storage dynamics while introducing the cluster-average storage state $\hat{\boldsymbol{s}}^{\mathrm{avg}}_k \in [\mathbf{0}, \hat{\boldsymbol{x}}^{\mathrm{s}}\Delta]$ inside the quadratic penalty vector restores every MIQP guarantee for arbitrary matrices $\mathbf{A}$ (including `storagePenaltyMatrix`): `aggAvgStateMIQPObj_min_le_fullMIQPObj`, `miqp_avgState_sandwich_of_agg_and_fixedBinary`, `tsaRun_miqp_avgState_sound`, `tsaTerminationIter_miqp_avgState_sound`, `sInf_aggAvgStateMIQPObj_chain_mono`, `long_term_operational_bounds_miqp_avgState_tsaRun`, `noRegret_genCap_miqp_avgState_tsaRun`, and `noRegret_stoCap_miqp_avgState_tsaRun`.

---

### 2. Variable fixing in stakeholder metric maximization (`\label{subsec:what_are_we_clustering_for}`, lines 833–835)

#### Discrepancy in compiled source

In Section 2.7 (`elsarticle-template-num.tex:831-835`), after noting that an LP relaxation of `\label{metric_min_MILP}` / `\label{metric_min_MIQP}` yields a lower bound on minimization, lines 833–835 state that `\label{metric_max_MILP}` and `\label{metric_max_MIQP}` can be simplified by fixing variables (e.g., to the feasible solution derived via Algorithm 1) "to establish a valid upper bound on the metric."

Fixing binary or continuous decision variables restricts the feasible set rather than enlarging it, yielding an inner **lower bound** on maximization rather than an outer upper bound. Even when fixed to a globally optimal solution $\boldsymbol{z}^{\mathrm{feas}}$ from Algorithm 1 at zero optimality gap, alternative global optima can attain strictly larger values of $M(\boldsymbol{z})$.

#### Verified Lean 4 proofs, counterexamples, and repair

- **Inner lower bound (`StakeholderMetrics.lean`)**: `sSup_fixedBinary_le_sSup_milp` and `sSup_fixedBinary_le_sSup_miqp` prove that fixing binaries to any vector $\boldsymbol{b}_0$ yields `sSup` over the fixed-binary set $\le$ `sSup` over the full metric feasible set.
- **Strict underestimation counterexamples (`StakeholderGuarantees.lean`)**: On `counterexampleProgram` ($G = 2$, $N = 1$, $T = 1$, strictly positive parameters), two symmetric global optima `counterexampleSol₁` and `counterexampleSol₂` both achieve the optimal objective value `11` (`counterexample_isMinOn_MILP`). `Papers.arxiv_2510_09357.exists_fixedBinary_metric_max_lt_opt_MILP` and `Papers.arxiv_2510_09357.exists_fixedBinary_metric_max_lt_opt_MIQP` prove that fixing binaries to `counterexampleSol₁.b` gives `sSup (genCapMetric 1 '' fixedBinarySet) = 0 < 1 = genCapMetric 1 counterexampleSol₂ ≤ sSup (genCapMetric 1 '' metricFeasibleSet)`.
- **Valid outer upper bounds (`StakeholderMetrics.lean`)**: Replacing integer constraints with the unit-interval LP/QP relaxation (`milpMetricLPRelaxSet`, `miqpMetricLPRelaxSet`) provides valid outer upper bounds on maximization (`metric_opt_le_sSup_lpRelax_milp`, `metric_opt_le_sSup_lpRelax_miqp`) as well as valid outer lower bounds on minimization (`sInf_lpRelax_le_metric_opt_milp`, `sInf_lpRelax_le_metric_opt_miqp`).

---

### 3. Infinite-horizon MIQP summation and SLLN regularity (`\label{prop:long_term_operational_bounds}`, lines 740–766)

#### Discrepancy and omitted hypotheses in compiled source

In Section 2.7 (`elsarticle-template-num.tex:762`), the proof display for Proposition 2 writes

$$\lim_{|\boldsymbol{T}| \to \infty} \frac{1}{|\boldsymbol{T}|} \left(J(\boldsymbol{z}) + \left\| \mathbf{A} \boldsymbol{z}^{\boldsymbol{\mathrm{op}}}_t - \boldsymbol{Z}^{\boldsymbol{\mathrm{ref}}}_t \right\|_2^2\right),$$

omitting the summation $\sum_{t \in \boldsymbol{T}}$ present in `\label{MIQP_full_scale_investment_model_obj}` (line 364). Additionally, the SLLN invocation in lines 753–765 tacitly assumes: (i) boundedness of investment costs across growing horizons (automatically ensured under fixed capacity upper bounds $\overline{\boldsymbol{X}}$ by `IsFullLPRelaxFeasible.abs_fullInvCost_le`), (ii) measurability, integrability, pairwise independence, and identical distribution of the per-period operational cost process (note that storage dynamics generally couple periods unless storage is trivial/decoupled, whereas pathwise Cesàro convergence holds even under coupling), and (iii) convergence of the normalized TSA bounds $(1 / T) J^{\mathrm{LB}}(T)$, $(1 / T) J^{\mathrm{UB}}(T)$.

#### Formalization

In [`InfiniteHorizon.lean`](Papers/arxiv_2510_09357/InfiniteHorizon.lean), `perPeriodMIQPObj` uses the full summed MIQP objective from line 364. Both deterministic pathwise Cesàro limit theorems (`tendsto_perPeriodMILPObj_of_cesaro`, `tendsto_perPeriodMIQPObj_of_cesaro`, requiring no independence) and SLLN operational-bound theorems (`tendsto_perPeriodMILPObj_ae`, `tendsto_perPeriodMIQPObj_ae`, `long_term_operational_bounds_milp_tsaRun`, `long_term_operational_bounds_miqp_tsaRun`, `long_term_operational_bounds_miqp_avgState_tsaRun`) are proved with explicit hypotheses, and jointly inhabited on an infinite i.i.d. product probability space (`Measure.infinitePi`) in [`StochasticWitness.lean`](Papers/arxiv_2510_09357/StochasticWitness.lean) (`long_term_operational_bounds_stochOpt_tsaRun_witness`).

## Source & Attribution

- **Title**: *What Are We Clustering For? Establishing Performance Guarantees for Time Series Aggregation in Generation Expansion Planning*
- **Author(s)**: Luca Santosuosso, Bettina Klinz, Sonja Wogrin
- **Copyright**: Copyright © 2025 Luca Santosuosso, Bettina Klinz, Sonja Wogrin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09357 (`arXiv:2510.09357v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2510_09357` relies strictly on `propext`, `Classical.choice`, and `Quot.sound`, reusing canonical carriers from `Mathlib` (`EuclideanSpace ℝ ι`, `Convex`, `ConvexOn`, `ProbabilityTheory.strong_law_ae`, `Measure.infinitePi`) and `PaperLib` (`PaperLib.Optimization.IntegerProgramming.BlockFixing`, `PaperLib.Optimization.Benders.Basic`).
- **Complete theoretical coverage & verified repairs (`## Formalization Notes`)**: All definitions, Assumption I, Lemma 1, Proposition 1 (MILP + both adjusted formulations of the MIQP inequality), Algorithm 1 (`tsaRun` and `tsaTerminationIter`), Section 2.6 (Benders decomposition comparison & hierarchical partition refinement), Proposition 2 (infinite-horizon SLLN & Cesàro bounds wired to `tsaRun`, plus a concrete `Measure.infinitePi` witness), and the stakeholder metric optimization programs and no-regret bounds (Section 2.7 and Section 3.3) are formalized in full, alongside verified counterexamples to the two literal source discrepancies (`prop:aggregated_bound_result_MIQP` and variable fixing in metric maximization) and explicit SLLN hypotheses for Proposition 2.
- **Empirical benchmark plots and solver runtimes**: Section 3 (`\label{sec:numerical_results}`, lines 837–975) reports empirical Gurobi 12.0.1 solver experiments, runtime tables (`Table 1`), and illustrative plots (`Figures 1–6`); those empirical benchmarks are outside theorem-proving scope, while the stakeholder metric guarantees discussed in Section 3.3 and non-degenerate multi-technology/stochastic benchmark instances are formally verified (`benchmarkProgram`, `stochOptProgram`, `bendersVsTSAProgram`).

## Module Architecture

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`FullScale.lean`](Papers/arxiv_2510_09357/FullScale.lean) | §2.1–2.2 (`MILP_full_scale_investment_model`, `MIQP_full_scale_investment_model`, `storage_quadratic_penalty`) | `GEPProgram`, `FullDecision`, `IsFullContinuousFeasible`, `IsFullFeasible`, `IsFullLPRelaxFeasible`, `IsFullFixedBinaryFeasible`, `fullMILPObj`, `fullMIQPObj`, `storagePenaltyMatrix`, `IsStateIndependentMatrix`, `card_mul_norm_toLp_two_sq_avg_le` |
| [`Aggregation.lean`](Papers/arxiv_2510_09357/Aggregation.lean) | §2.3 (Assumption I, `MILP_aggregated_investment_model`, `MIQP_aggregated_investment_model`) | `IsChronologicalClustering`, `clusters_eq_Icc`, `sum_sub_succ_cluster`, `aggregateState`, `clusterAvg`, `AggDecision`, `aggregateDecision`, `aggMILPObj`, `aggMIQPObj`, `AggAvgStateDecision`, `aggAvgStateMIQPObj` |
| [`Feasibility.lean`](Papers/arxiv_2510_09357/Feasibility.lean) | §2.4 (`lemma:feasible_aggregated_sol`) | `weighted_power_balance`, `weighted_milp_obj_term`, `isAggFeasible_aggregateDecision`, `isAggAvgStateFeasible_aggregateAvgStateDecision`, `exists_nonChronological_not_isAggContinuousFeasible`, `benchmarkProgram`, `isFullFeasible_benchmarkFullDecision` |
| [`LowerBounds.lean`](Papers/arxiv_2510_09357/LowerBounds.lean) | §2.4 (`prop:aggregated_bound`, `prop:aggregated_bound_result_MILP`, `prop:aggregated_bound_result_MIQP`) | `aggMILPObj_min_le_fullMILPObj`, `aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix`, `aggAvgStateMIQPObj_min_le_fullMIQPObj`, `miqpErratum_fullMIQPObj_lt_aggMIQPObj` |
| [`Subproblems.lean`](Papers/arxiv_2510_09357/Subproblems.lean) | §2.5 (`LP_MILP_full_scale_investment_model`, `LP_MIQP_full_scale_investment_model`) | `instModuleRealFullDecision`, `convex_fullFixedBinaryFeasibleSet`, `convexOn_fullMILPObj_fixedBinary`, `convexOn_fullMIQPObj_fixedBinary`, `milp_sandwich_of_agg_and_fixedBinary`, `miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix`, `miqp_avgState_sandwich_of_agg_and_fixedBinary` |
| [`Algorithm.lean`](Papers/arxiv_2510_09357/Algorithm.lean) | §2.5 (`alg:TSA_algorithm`, `optimality_gap`) | `TSAIterate`, `tsaStep`, `tsaRun`, `tsaRun_mono_bounds`, `tsaRun_brackets_optVal`, `tsaRun_antitone_gap`, `tsaTerminationIter`, `tsaRun_milp_sound`, `tsaRun_miqp_sound`, `tsaRun_miqp_avgState_sound`, `tsaTerminationIter_miqpErratum_milp_witness` |
| [`BendersComparison.lean`](Papers/arxiv_2510_09357/BendersComparison.lean) | §2.6 (`subsec:comparison_benders_decomposition`) | `FirstStageVec`, `OpScheduleVec`, `toFullDecision`, `bendersOpMILPRecourse`, `convexOn_bendersOpMILPRecourseFixedBinary`, `bendersMasterLowerBound_mono_cuts_gep`, `sInf_fullFixedBinary_le_sInf_fullFixedFirstStage`, `bendersVsTSA_exact_cuts_and_strict_gap` |
| [`Refinement.lean`](Papers/arxiv_2510_09357/Refinement.lean) | §2.6 (`subsec:comparison_benders_decomposition`) | `IsClusterRefinement`, `fineClustersOf`, `isChronologicalClustering_fineClustersOf`, `weightedFineAvg`, `refineAggregateDecision`, `refineAggregateAvgStateDecision`, `sInf_aggMILPObj_chain_mono`, `sInf_aggMIQPObj_chain_mono_of_isStateIndependentMatrix`, `sInf_aggAvgStateMIQPObj_chain_mono` |
| [`RefinementGuarantees.lean`](Papers/arxiv_2510_09357/RefinementGuarantees.lean) | §2.6 counterexamples | `nonRefiningProgram`, `not_isClusterRefinement_nonRefining`, `nonRefining_strict_decrease`, `miqpErratumFineClusters`, `isClusterRefinement_miqpErratum_fine`, `miqpErratum_refinement_strict_decrease` |
| [`InfiniteHorizon.lean`](Papers/arxiv_2510_09357/InfiniteHorizon.lean) | §2.7 (`prop:long_term_operational_bounds`, `MILP_inf_bounds`, `MIQP_inf_bounds`) | `perPeriodMILPObj`, `perPeriodMIQPObj`, `tendsto_invCost_div_horizon_zero_of_isFullFeasible`, `tendsto_perPeriodMILPObj_of_cesaro`, `tendsto_perPeriodMILPObj_ae`, `tendsto_perPeriodMIQPObj_ae`, `long_term_operational_bounds_milp_tsaRun`, `long_term_operational_bounds_miqp_tsaRun`, `long_term_operational_bounds_miqp_avgState_tsaRun` |
| [`StochasticWitness.lean`](Papers/arxiv_2510_09357/StochasticWitness.lean) | §2.7 stochastic product-space witness | `stochCoinMeasure`, `stochGEPMeasure`, `stochGEPProgram`, `tendsto_perPeriodMILPObj_stochGEP_ae`, `tendsto_perPeriodMIQPObj_stochGEP_ae`, `stochOptProgram`, `isMinOn_stochOptDecision`, `long_term_operational_bounds_stochOpt_tsaRun_witness` |
| [`StakeholderMetrics.lean`](Papers/arxiv_2510_09357/StakeholderMetrics.lean) | §2.7, §3.3 (`metric_max_MILP`, `metric_min_MILP`, `metric_max_MIQP`, `metric_min_MIQP`) | `milpMetricFeasibleSet`, `miqpMetricFeasibleSet`, `milpMetricLPRelaxSet`, `milpMetricFixedBinarySet`, `genCapMetric`, `stoCapMetric`, `invCostMetric`, `opCostMetric`, `noRegret_genCap_milp`, `noRegret_stoCap_milp`, `sInf_lpRelax_le_metric_opt_milp`, `metric_opt_le_sSup_lpRelax_milp`, `sSup_fixedBinary_le_sSup_milp` |
| [`StakeholderGuarantees.lean`](Papers/arxiv_2510_09357/StakeholderGuarantees.lean) | §2.7, §3.3 TSA wiring & counterexamples | `monotone_sInf_milpMetric_tsaRun`, `antitone_sSup_milpMetric_tsaRun`, `noRegret_genCap_milp_tsaRun`, `noRegret_stoCap_milp_tsaRun`, `noRegret_stoCap_miqp_tsaRun`, `noRegret_stoCap_miqp_avgState_tsaRun`, `exists_fixedBinary_metric_max_lt_opt_MILP`, `exists_fixedBinary_metric_max_lt_opt_MIQP`, `benchmarkFullDecision_mem_milpMetricFeasibleSet` |
| [`../arxiv-2510.09357.lean`](Papers/arxiv_2510_09357/) | Umbrella export | `public import` re-exporting all 13 modules |

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_09357'
lake exe axioms --module 'Papers.arxiv_2510_09357'
```
