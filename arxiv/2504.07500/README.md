# Formalization of *Energy-Efficient UAV Replacement in Software-Defined UAV Networks* (`arXiv:2504.07500v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, integer
linear program formulation, heuristic scheduling algorithm, complexity analysis, figure examples,
and physical and statistical simulation models from:

- **Mohammad Javad-Kalbasi and Shahrokh Valaee**, *"Energy-Efficient UAV Replacement in
  Software-Defined UAV Networks"*, `arXiv:2504.07500v1` (2025).

## Formalization Notes

- **Title**: *Energy-Efficient UAV Replacement in Software-Defined UAV Networks*
- **Authors**: Mohammad Javad-Kalbasi, Shahrokh Valaee
- **Source**: `arXiv:2504.07500v1` (https://arxiv.org/abs/2504.07500)

1. **Proposition 1 (Implicit UAV non-degeneracy hypothesis):** In Section IV, Proposition 1 states the time complexity of Algorithm 1 as $\mathcal{O}\bigl(n\log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|\bigr)$. While Section II explicitly defines $F$ as the set of flows passing through at least one outgoing UAV (`∀ i, (flowUAVs passesThrough i).Nonempty`), absorbing the $\mathcal{O}(m)$ loop-initialization cost of Step 1 (computing $H_j$ for $1 \le j \le m$) into $\sum_{j=1}^m |\Lambda_j|$ also implicitly requires that every outgoing UAV in $U$ is traversed by at least one flow (`∀ j, (uavFlows passesThrough j).Nonempty`). In `Heuristic.lean`, `alg1ExecSteps_le_general` proves the unconditional bound $4n\log(n) + 6n + m + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|$ without non-emptiness hypotheses, while `alg1ExecSteps_le_seven_mul_bound` and `proposition_1_alg1_isBigO` establish the paper's $\mathcal{O}\bigl(n\log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|\bigr)$ bound uniformly under both non-emptiness assumptions.

## Source & Attribution

- **Title**: *Energy-Efficient UAV Replacement in Software-Defined UAV Networks*
- **Author(s)**: Mohammad Javad-Kalbasi, Shahrokh Valaee
- **Copyright**: Copyright © 2025 Mohammad Javad-Kalbasi, Shahrokh Valaee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07500 (`arXiv:2504.07500v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every mathematical definition, optimization formulation, algorithm specification, proposition,
and worked example in the compiled source (`ICCWorkshop.tex`,
`arXiv:2504.07500v1`) is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`) inside `namespace Papers.arxiv_2504_07500`.
No external megatheorems or conditional open-conjecture hypotheses are used; see
`## Formalization Notes` for the implicit non-degeneracy hypothesis documented for Proposition 1.
Empirical Python/Gurobi
simulation plots in Section V (Figs. 6–7) are outside theorem-proving scope; the closed-form
physical channel, hovering power, and MCMC confidence-interval definitions stated in Section V
are formalized in `Examples.lean`.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section I & II**: Handover rule update latency $T_i = R_i^{\mathrm{del}}\tau^{\mathrm{del}} + R_i^{\mathrm{ins}}\tau^{\mathrm{ins}} + R_i^{\mathrm{mod}}\tau^{\mathrm{mod}}$ and Fig. 1 single-flow replacement example ($T = 20\,\mathrm{ms}$) | `Papers/arxiv-2504.07500/Basic.lean` | `flowHandoverTime`, `flowHandoverTime_nonneg`, `stdTauDel`, `stdTauIns`, `stdTauMod`, `stdTauDelSec`, `stdTauInsSec`, `stdTauModSec`, `fig1HandoverTime_eq` |
| **Section II**: Flow handover schedules, UAV active horizon and out-of-service time, total hovering energy consumption, and incidence sets $\Delta_i, \Lambda_j$ | `Papers/arxiv-2504.07500/Basic.lean` | `uavActiveAtFlow`, `uavOutOfServiceTime`, `scheduleHoveringEnergy`, `scheduleHoveringEnergy_eq_sum_flows`, `scheduleHoveringEnergy_const_power`, `flowUAVs`, `uavFlows`, `sum_card_flowUAVs_eq_sum_card_uavFlows` |
| **Section III, Definitions 1 & 2**: Binary relations, canonical `Digraph` representation, strict total ordering relations, transitive tournament equivalence, permutation bijection, and unique longest directed path (`TauCeti.ArrowWalk`) inducing the linear hierarchy | `Papers/arxiv-2504.07500/StrictOrder.lean` | `BinaryRel`, `relDigraph`, `relDigraphEquiv`, `IsStrictTotalOrderRel`, `isStrictTotalOrderRel_iff_isStrictTotalOrder`, `isStrictTotalOrderRel_iff_isTournament_and_isTrans`, `strictOrderOfPerm`, `existsUnique_perm_of_isStrictTotalOrderRel`, `existsUnique_longest_arrowWalk_of_strictOrderOfPerm` |
| **Section III, Definition 3 & Fig. 4**: Combined vertex set $\mathcal{K} = F \cup U$ and bipartite flow-UAV dependency relation $\mathbb{D}$ and digraph | `Papers/arxiv-2504.07500/ILP.lean` | `flowNode`, `uavNode`, `flowOrUavEquiv`, `dependencyRel`, `dependencyDigraph`, `dependencyRel_bipartite`, `dependencyRel_irrefl`, `dependencyRel_asymm`, `dependencyRel_trans` |
| **Section III, Equation (1)**: Exact 4-constraint integer linear program formulation, equivalence with strict total orderings extending $\mathbb{D}$, and exact optimality equivalence with minimum schedule hovering energy | `Papers/arxiv-2504.07500/ILP.lean` | `IsFeasibleILP`, `ilpObjective`, `relOfILP`, `ilpOfRel`, `isStrictTotalOrderRel_relOfILP`, `isFeasibleILP_ilpOfRel`, `canonicalILPOfSchedule`, `inducedScheduleOfILP`, `IsOptimalILP`, `IsOptimalSchedule`, `isOptimalILP_canonicalILPOfSchedule_iff`, `isOptimalSchedule_inducedScheduleOfILP_of_isOptimalILP`, `sInf_ilpObjective_eq_sInf_scheduleHoveringEnergy` |
| **Section IV, Definition 4, Algorithm 1 & Proposition 1**: UAV replacement times $H_j$, flow scores $S_i$, descending-score schedules, executable step-counted merge sort and Algorithm 1, functional correctness, and $\mathcal{O}\bigl(n\log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|\bigr)$ time complexity (`Asymptotics.IsBigO`) | `Papers/arxiv-2504.07500/Heuristic.lean` | `uavReplacementTime`, `uavReplacementTime_le_uavOutOfServiceTime`, `flowScore`, `sum_mul_flowScore_eq`, `IsAlgorithm1Schedule`, `algorithm1Schedule`, `mergeWithCost`, `mergeSortWithCost`, `alg1Step1Exec`, `alg1Step2Exec`, `alg1Step3Exec`, `alg1ExecSchedule`, `isAlgorithm1Schedule_alg1ExecSchedule`, `alg1ExecSteps`, `alg1ComplexityBound`, `alg1ExecSteps_le_seven_mul_bound`, `proposition_1_alg1_isBigO` |
| **Section II–IV Worked Benchmark Network (Figs. 2–5)**: $4$-flow, $5$-UAV sample network verification for Schedule 1 ($50\,\mathrm{J}$), Schedule 2 ($57\,\mathrm{J}$), optimal Fig. 5 hierarchy & unique longest path ($46\,\mathrm{J}$), Algorithm 1 scores, tie-breaking invariance & executable energy ($47\,\mathrm{J}$), and standing-assumption non-vacuity | `Papers/arxiv-2504.07500/Examples.lean` | `samplePassesThrough`, `sampleT`, `sampleP`, `sample_flowUAVs_nonempty`, `sample_uavFlows_nonempty`, `sampleSchedule1_uavOutOfServiceTime_0`..`4`, `sampleSchedule1_energy_eq`, `sampleSchedule2_energy_eq`, `fig5OptimalILP_longest_path`, `fig5OptimalILP_isOptimal`, `sample_flowScore_order`, `sample_isAlgorithm1Schedule_energy_eq`, `sample_alg1ExecSchedule_energy_eq`, `sample_energy_comparison` |
| **Section V**: Free-space LOS path loss $\Gamma_{u,v}$, SNR $\gamma_{u,v}$, aerodynamic hovering power $P_j$, and MCMC sample mean, standard error, and $95\%$ confidence interval | `Papers/arxiv-2504.07500/Examples.lean` | `losPathLoss`, `losPathLoss_strictMono_dist`, `uavSNR`, `uavSNR_strictAnti_dist`, `hasSuccessfulLink`, `uavHoveringPower`, `simParam_uavHoveringPower_pos`, `mcmcSampleMean`, `mcmcStandardError`, `mcmcStandardError_sq`, `mcmcStandardError_pos`, `mcmcConfidenceInterval95`, `mcmcConfidenceInterval95_fst_lt_snd` |
| **Paper Umbrella**: Re-export of all paper modules | `Papers/arxiv-2504.07500.lean` | Imports `Basic`, `StrictOrder`, `ILP`, `Heuristic`, and `Examples` |
