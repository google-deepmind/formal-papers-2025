# Formalization of arXiv:2504.19699

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Optimal Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error*  
**Authors**: Luca Santosuosso, Sonja Wogrin  
**Source**: `arXiv:2504.19699v1` (publication date `2025-04-28`, CC BY 4.0; LaTeX source at `IEEE-conference-template-062824.tex`)  
**Lean umbrella**: `Papers.arxiv_2504_19699` (`Papers/arxiv_2504_19699.lean`)

## Formalization Notes

**Source**: Luca Santosuosso and Sonja Wogrin, *Optimal Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error*, `arXiv:2504.19699` (`2025-04-28`, `IEEE-conference-template-062824.tex`).

### Note

None.

Every formalizable compiled statement in Sections 2.1–2.4 holds faithfully under standard Lean axioms.

### Formalization Notes

1. **Physical parameter assumptions**: Standard physical nonnegativity conditions on generator capacity factors (`0 ≤ F_{g,t}`), minimum capacity bounds (`0 ≤ \underline{X}_g`), and demand (`0 ≤ D_t`) are implicit in the VPP setting (as in Section 3, where `F_{g,t} ∈ [0, 1]`, `\underline{X}_g = 0.1`, and `D_t ≥ 0`). While unconditional zero-dispatch feasibility of `(2)` and `(5)`, compactness, attainment, Proposition 1, and partition-refinement inequalities hold without sign hypotheses, guaranteeing operational feasibility for arbitrary first-stage feasible investments `(x, b)` in Algorithm 1 requires `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g` (`zeroPeriodDispatch_isPeriodOpFeasible_of_inv`, `exists_tsaStep`), together with `0 ≤ D_t` when `0 ≤ d^{\mathrm{ns}}_t` is imposed (`exists_tsaNonnegNsStep`). `negCapFactorInst_zeroPeriodDispatch_infeasible` illustrates why `0 ≤ F_{g,t}` cannot be omitted when `x_g > 0`.
2. **Literal unconstrained `d^{\mathrm{ns}}` vs. `0 ≤ d^{\mathrm{ns}}`**: Equations `(2)` and `(5)` omit explicit nonnegativity bounds on `d^{\mathrm{ns}}_t` and `\hat{d}^{\mathrm{ns}}_k`, while the surrounding text describes `d^{\mathrm{ns}}_t` as non-supplied energy demand. Both formulations are formalized side-by-side (`IsFullScaleFeasible`/`IsAggFeasible`/`IsTsaRun` and `*NonnegNs*`). Under the literal equations with `0 ≤ F_{g,t}`, unconstrained aggregation collapses to exact equality (`aggOptVal_eq_fullScaleOptVal_of_nonneg`), whereas imposing `0 ≤ d^{\mathrm{ns}}` rules out negative-`d^{\mathrm{ns}}` phantom sales and yields genuine strict lower bounds (`caseBInst_optVal_strict_chain`).
3. **Division by zero in `(7)`**: In `tsaRelGap ub lb = (ub - lb) / ub`, Lean totalizes `x / 0 = 0`; standard relative-gap bounds and `ε`-optimality certificates (`tsaRelGap_nonneg`, `tsaRun_eps_optimal`) hold under `0 < J^{\mathrm{UB}}`.

## Source & Attribution

- **Title**: *Optimal Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error*
- **Author(s)**: Luca Santosuosso, Sonja Wogrin
- **Copyright**: Copyright © 2025 Luca Santosuosso, Sonja Wogrin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19699 (`arXiv:2504.19699`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

All proofs are checked in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars, built over `Mathlib` and `PaperLib.Optimization`.

### Covered Scope
- **Section 2.1–2.2 (`Defs.lean`, `FullScale.lean`)**: Full-scale VPP MILP `(1)`–`(2)` (`VppInstance`, `VppSchedule`, `fullScaleObj`, `IsFullScaleFeasible`, `fullScaleOptVal`), product topologies (`vppScheduleHomeomorph`), unconditional feasibility via `zeroDispatch`, feasible-set compactness, and global minimizer attainment.
- **Section 2.3 (`Defs.lean`, `FullScale.lean`, `AggregationBounds.lean`)**: Cluster aggregation `(3a)`–`(3d)` and aggregated MILP `(4)`–`(5)` modeled over `Finpartition (Finset.univ : Finset T)`, cluster-assignment helper `finpartitionOfClusterMap`, Proposition 1 (`proposition_one`), lower bound `aggOptVal_le_fullScaleOptVal`, partition-refinement monotonicity along `P ≤ Q` (`aggOptVal_le_of_le`), extremal partition identities (`aggOptVal_top_le`, `aggOptVal_bot_eq_fullScaleOptVal`), and exactness of unconstrained `d^{\mathrm{ns}}` aggregation under `0 ≤ F_{g,t}` (`aggOptVal_eq_fullScaleOptVal_of_nonneg`).
- **Section 2.4 (`OperationalOptimization.lean`, `Algorithm.lean`)**: Two-stage decomposition (`FirstStageInv`, `PeriodDispatch`), parallel per-period separability (`opFeasibleSet_eq_pi`, `opOptVal_eq_invCost_add_sum_periodOpOptVal`), operational feasibility and attainment under `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g` (plus `0 ≤ D_t` for `0 ≤ d^{\mathrm{ns}}`), upper bounds (`fullScaleOptVal_le_opOptVal`, `fullScaleNonnegNsOptVal_le_opNonnegNsOptVal`), relative optimality gap `(7)` (`tsaRelGap`), and full trace guarantees for Algorithm 1 (`IsTsaRun`, `IsTsaNonnegNsRun`): clustering-independent bound validity, full-scale feasibility at every step, monotone bound and gap improvement, finite termination, exact recovery at the singleton partition `⊥`, and `ε`-optimality certificates.
- **Nonnegative unserved demand (`*NonnegNs*` counterparts)**: Parallel formalization across all modules of both the literal equations `(2)`/`(5)` (with unconstrained real `d^{\mathrm{ns}}_t`) and the physical formulation explicitly imposing `0 ≤ d^{\mathrm{ns}}_t` and `0 ≤ \hat{d}^{\mathrm{ns}}_k`.
- **Section 3 parameter calibration & sharpness (`Witnesses.lean`)**: Concrete two-generator, two-period instances (`caseAInst`, `caseBInst`) calibrated to Section 3 costs (`C^{\mathrm{inv}} = (40000, 30000)`, `C^{\mathrm{op}} = (50, 3)`, `C^{\mathrm{ns}} = 5000`, `\underline{X} = 0.1`, `\overline{X} = 1`, `Δ = 10`, `α = 100`, `ε^{\mathrm{thr}} = 0.01`), 1-step exact convergence (`81054`), 2-step strict tightening (`-28952 < 30048 < 32800 < 40042` with gap `9994/40042 → 0`), non-surjectivity of Proposition 1 under `0 ≤ d^{\mathrm{ns}}`, and failure of zero-dispatch feasibility under negative capacity factors.

### Out of Scope
- Empirical solver experiments from Section 3 (Gurobi 12.0.1 wall-clock timings in Table I, synthetic lognormal `F_t = e^{Y_t}` and uniform `D_t ~ U(0, |G|/3)` data generation, and `k-means`, `k-medoids`, and GMM clustering runs in Figure 1).

## Remark on Unconstrained vs. Nonnegative Unserved Demand

Equations `(2)` and `(5)` leave `d^{\mathrm{ns}}_t` and `\hat{d}^{\mathrm{ns}}_k` without explicit `≥ 0` inequalities, while the model narrative refers to `d^{\mathrm{ns}}_t` as non-supplied energy demand. Formalizing both interpretations side-by-side clarifies their exact mathematical behavior:

1. **Literal unconstrained `d^{\mathrm{ns}}`**: Proposition 1 and all Algorithm 1 bound/feasibility theorems hold literally; moreover, whenever `0 ≤ F_{g,t}` for all `g, t`, `aggOptVal_eq_fullScaleOptVal_of_nonneg` proves that the aggregated optimal value equals the full-scale optimal value for *every* partition `P` via capacity-factor-weighted disaggregation absorbing positive or negative slack into `d^{\mathrm{ns}}_t`. When `C^{\mathrm{ns}} > 0`, allowing `d^{\mathrm{ns}}_t < 0` yields phantom surplus sales (such as `-28952` in `caseBInst`).
2. **Physical `0 ≤ d^{\mathrm{ns}}` (`*NonnegNs*`)**: Enforcing `0 ≤ d^{\mathrm{ns}}_t` and `0 ≤ \hat{d}^{\mathrm{ns}}_k` prevents negative-`d^{\mathrm{ns}}` artifacts, preserves Proposition 1, the partition-refinement hierarchy, and every Algorithm 1 guarantee (assuming `0 ≤ D_t` for zero-dispatch feasibility), and produces genuine strict gaps between the coarse aggregated lower bound, the full-scale optimum, and the operational upper bound (`30048 < 32800 < 40042` on `caseBInst`).

## Source-to-Module Mapping

| Compiled Source Section / Label | Modules | Primary Declarations |
|:--- |:--- |:--- |
| Sec. 2.1 | `Defs.lean` | `VppInstance`, `VppSchedule`, `FirstStageInv`, `PeriodDispatch` |
| Sec. 2.2 `(1)`–`(2)` | `Defs.lean`, `FullScale.lean` | `fullScaleObj`, `IsFullScaleFeasible`, `fullScaleOptVal`, `isCompact_fullScaleFeasibleSet`, `exists_isMinOn_fullScale`, `*NonnegNs*` counterparts |
| Sec. 2.3 `(3)`–`(5)` | `Defs.lean`, `FullScale.lean` | `aggregateSchedule`, `aggObj`, `IsAggFeasible`, `aggOptVal`, `isCompact_aggFeasibleSet`, `exists_isMinOn_agg`, `*NonnegNs*` counterparts |
| Sec. 2.3–2.4 Prop. 1 | `AggregationBounds.lean` | `proposition_one_feasible`, `aggObj_aggregateSchedule`, `proposition_one`, `aggOptVal_le_fullScaleOptVal`, `aggOptVal_le_of_le`, `aggOptVal_bot_eq_fullScaleOptVal`, `proposition_one_nonnegNs`, `aggNonnegNsOptVal_le_fullScaleNonnegNsOptVal`, `aggOptVal_eq_fullScaleOptVal_of_nonneg` |
| Sec. 2.4 Operational Optimization | `OperationalOptimization.lean` | `isFullScaleFeasible_ofStages_iff`, `fullScaleObj_eq_opObj`, `opFeasibleSet_eq_pi`, `opOptVal_eq_invCost_add_sum_periodOpOptVal`, `fullScaleOptVal_le_opOptVal`, `exists_op_min_of_isAggFeasible`, `*NonnegNs*` counterparts |
| Sec. 2.4 Eq. `(7)` & Alg. 1 | `Defs.lean`, `Algorithm.lean` | `TsaParams`, `TsaState`, `tsaLoopCond`, `tsaRelGap`, `clusterCountUpdate`, `IsTsaStep`, `IsTsaRun`, `tsaStep_bounds`, `tsaStep_bot_exact`, `exists_tsaStep`, `tsaRun_bounds`, `tsaRun_lb_mono`, `tsaRun_ub_antitone`, `tsaRun_relGap_antitone`, `tsaRun_terminal_cases`, `tsaRun_eps_optimal`, `exists_terminal_tsaRun`, `*NonnegNs*` counterparts |
| Sec. 3 Calibration & Sharpness | `Witnesses.lean` | `caseAInst`, `caseAInst_optVals`, `caseATerminalRun`, `caseATerminalNonnegNsRun`, `caseBInst`, `caseBInst_optVal_strict_chain`, `caseB_twoStep_tsaNonnegNsRun`, `exists_aggNonnegNsFeasible_not_preimage`, `negCapFactorInst_zeroPeriodDispatch_infeasible` |
