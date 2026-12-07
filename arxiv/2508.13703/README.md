# Minimizing the Weighted Number of Tardy Jobs: Data-Driven Heuristic for Single-Machine Scheduling

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the combinatorial optimization model, scheduling algorithms, and theoretical results from *Minimizing the Weighted Number of Tardy Jobs: Data-Driven Heuristic for Single-Machine Scheduling* (`arXiv:2508.13703v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimizing the Weighted Number of Tardy Jobs: Data-Driven Heuristic for Single-Machine Scheduling*
- **Author(s)**: Nikolai Antonov, Přemysl Šůcha, Mikoláš Janota, Jan Hůla
- **Copyright**: Copyright © 2025 Nikolai Antonov, Přemysl Šůcha, Mikoláš Janota, Jan Hůla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13703 (`arXiv:2508.13703v2`); DOI: https://doi.org/10.1016/j.cor.2025.107281; arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the single-machine non-preemptive scheduling problem $1|\tilde{d}_i|\sum w_i U_i$ without idle time and proves every mathematical theorem, proposition, remark, and algorithm correctness property in the paper under standard Lean axioms:

- **Included**:
  - Single-machine scheduling model $1|\tilde{d}_i|\sum w_i U_i$ (`Instance`), job completion times $C_i^s$ (`completionTime`, `completionTimes_getElem_eq_completionTime`), early/tardy job partitions $E_s, T_s$ (`earlyJobs`, `tardyJobs`), schedule feasibility (`IsFeasibleSchedule` and equivalence with $E_s \cup T_s = N$), weighted early/tardy objective duality (`earlyWeight`, `tardyWeight`, `earlyWeight_add_tardyWeight_eq`), and optimality (`IsOptimalSchedule`, `isOptimalSchedule_iff_min_tardyWeight`) from Section 3.
  - Earliest Deadline First (EDF) feasibility (`exists_isFeasibleSchedule_iff_eddSort`) and fixed-partition/optimal EDD characterization (`eddSort_optimal_for_partition`, `isOptimalSchedule_eddSort_of_isOptimalSchedule`) from Sections 4 and 4.3.
  - Threshold classification (`classify`, Algorithm 1, Section 4.1).
  - Problem reduction Equations (1)–(3), the repaired Reduction Theorem (`reduction_theorem_early`, `reduction_theorem_tardy`, optimal-weight preservation `reduction_theorem_early_optimal_weight`, `reduction_theorem_tardy_optimal_weight`, Theorem 1, Section 4.2; see `## Formalization Notes` for statement clarifications and counterexamples), iterated multi-job problem reduction (`iterated_reduction_theorem`, `iterated_reduction_theorem_iff`), and ILP prediction refinement (`refine`, Algorithm 2 *Refine*, parameterized over an external time-bounded ILP subproblem solver `ilpSolve`, with realizability `refine_realizable_of_reduced_feasible` and feasibility `schedAlgo_refine_feasible`).
  - Feasibility-preserving scheduling algorithm (`schedAlgo`, Algorithm 3, Sections 4.2–4.3), Proposition 1 (`schedAlgo_feasible`, `schedAlgo_isSome_iff`, `schedAlgo_preserves_feasible_early`), Remark 1 (`schedAlgo_steps_le_two_mul`, `schedAlgoSteps_le_two_mul`, proving the $2n$-step termination bound), and the incremental pre-sorted EDF check (`fastEdfCheckFrom`, `fastEdfCheckFrom_filter_iff_edfCheck`, Section 4.3).
  - Sixteen-dimensional robust job feature engineering Equations (4)–(7) (`jobBaseFeature`, `zScoreFeature`, `logRelFeature`, `robustJobFeatures`, `logRelFeature_eq_div_log_exp`, `logRelFeature_eq_inv_mul_log_div_exp`, Section 5.1).
  - Pairwise Dominance Rule (`dominance_rule`, Theorem 2, Section 5.2.1), marginal early probability decomposition Equation (8) (`marginalEarlyProb`), and finite-measure dominance specialization (`measureReal_eq_marginalEarlyProb`, `measureReal_eq_marginalEarlyProb_of_subset`).
  - Percentage optimality gap Equation (9) (`optimalityGap`, Section 6) and joint intended-domain non-vacuity witnesses on `Fin 3`.
- **Out of scope**: Empirical neural-network training/inference experiments, AutoML hyperparameter selection, and benchmark dataset evaluations (empirical portions of Sections 5.1, 5.2.2–5.2.4, and 6).

## Formalization Notes

1. **Theorem 1 (Reduction theorem, Section 4.2, `main.tex:302-305`, `arXiv:2508.13703v2`) — Early-pivot membership condition and early-set containment**:
   - **Clarification**: The prose immediately preceding Theorem 1 (`main.tex:280`) assumes job $j \in N$ is fixed as early ($D_j = d_j$) or tardy ($D_j = \tilde{d}_j$), while the theorem statement itself reads: *"There exists a feasible schedule $s$ with an early set of jobs $E_s$ if and only if there exists a feasible schedule $s'$ with an early set of jobs $E'_s = E_s \setminus \{j\}$ for the reduced problem."* Without requiring $j \in E_s$ in the $D_j = d_j$ case, the forward implication fails whenever $s$ is feasible with $j \notin E_s$; furthermore, in both cases ($D_j = d_j$ and $D_j = \tilde{d}_j$), removing $j$ from $s$ preserves target early subsets $E' \subseteq E_s \setminus \{j\}$ rather than exact set equality $E'_{s'} = E_s \setminus \{j\}$ (since scheduling $j$ before a job $i$ with $d_i < D_j$ can prevent $i$ from being early in $s$ while $i$ becomes early in $s' = s \setminus \{j\}$).
   - **Counterexamples**: On $N = \{0, 1\}$ with $p_0 = p_1 = 3$, $d_0 = d_1 = 3$, $\tilde{d}_0 = \tilde{d}_1 = 6$, and $w_0 = w_1 = 1$, fixing pivot $j = 0$ as early ($D_0 = d_0 = 3$), the schedule $s = [1, 0]$ is feasible with $E_s = \{1\}$ ($0 \notin E_s$), whereas in the reduced problem on $N' = \{1\}$ we have $d'_1 = 0$ and the unique reduced schedule $s' = [1]$ has $E'_{s'} = \emptyset \neq \{1\}$ (`Papers.arxiv_2508_13703.reduction_theorem_unconditional_early_counterexample` in `Papers/arxiv-2508.13703/ReductionAndDominance.lean`). Even when $j \in E_s$ (early pivot) or $j \in T_s$ (tardy pivot), exact set equality $E'_{s'} = E_s \setminus \{j\}$ fails on 2- and 3-job instances (`Papers.arxiv_2508_13703.reduction_theorem_exact_equality_early_counterexample` and `Papers.arxiv_2508_13703.reduction_theorem_exact_equality_tardy_counterexample` in `Papers/arxiv-2508.13703/Refinement.lean`).
   - **Repaired formulation**: Formulated in terms of feasible early subsets $E' \subseteq N \setminus \{j\}$ and optimal early weight:
     - When $D_j = d_j$ (`Papers.arxiv_2508_13703.reduction_theorem_early`), there exists a feasible schedule $s$ of $N$ with $E' \cup \{j\} \subseteq E_s$ if and only if there exists a feasible schedule $s'$ of $N \setminus \{j\}$ in the reduced problem with $E' \subseteq E'_{s'}$.
     - When $D_j = \tilde{d}_j$ (`Papers.arxiv_2508_13703.reduction_theorem_tardy`), there exists a feasible schedule $s$ of $N$ with $E' \subseteq E_s$ if and only if there exists a feasible schedule $s'$ of $N \setminus \{j\}$ in the reduced problem with $E' \subseteq E'_{s'}$.
     - Optimal early-weight preservation $f(s^*) = w_j + f'(s'^*)$ (`Papers.arxiv_2508_13703.reduction_theorem_early_optimal_weight`) and $f(s^*) = f'(s'^*)$ (`Papers.arxiv_2508_13703.reduction_theorem_tardy_optimal_weight`), together with iterated multi-job reduction (`Papers.arxiv_2508_13703.iterated_reduction_theorem` and `Papers.arxiv_2508_13703.iterated_reduction_theorem_iff`), are formalized in `Papers/arxiv-2508.13703/Refinement.lean`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3 (Problem Statement) | `Papers/arxiv-2508.13703/Problem.lean` | `Instance`, `completionTime`, `earlyJobs`, `tardyJobs`, `IsFeasibleSchedule`, `isFeasibleSchedule_iff_union_eq`, `earlyWeight`, `IsOptimalSchedule` |
| Sections 4 & 4.3 (EDF feasibility & fixed-partition optimality) | `Papers/arxiv-2508.13703/Problem.lean` | `isDeadlineFeasibleFrom_eddSort_of_perm`, `exists_isFeasibleSchedule_iff_eddSort`, `eddSort_optimal_for_partition` |
| Section 4.2, Theorem 1 (Reduction theorem) | `Papers/arxiv-2508.13703/ReductionAndDominance.lean` | `pivotDeadline`, `reduceThreshold`, `reducedDueDate`, `reducedDeadline`, `IsReducedFeasibleSchedule`, `reducedEarlyJobs`, `reduction_theorem_early`, `reduction_theorem_tardy`, `reduction_theorem_unconditional_early_counterexample` |
| Section 5.2.1, Theorem 2 (Dominance rule) | `Papers/arxiv-2508.13703/ReductionAndDominance.lean` | `dominance_rule` |
| Section 4.1, Algorithm 1 (*Classify* function) | `Papers/arxiv-2508.13703/Algorithm.lean` | `classify`, `classify_eq_true_iff` |
| Sections 4.2–4.3, Algorithm 3 (Scheduling algorithm), Proposition 1 & Remark 1 | `Papers/arxiv-2508.13703/Algorithm.lean` | `effectiveDeadline`, `edfCheck`, `SchedState`, `schedStep`, `schedLoop`, `schedAlgo`, `SchedInvariant`, `schedAlgo_isSome_iff`, `schedAlgo_feasible`, `schedAlgo_steps_le_two_mul`, `fin3_intended_domain_witness` |
| Section 4.3 (incremental EDF & early preservation), Section 5.1 Eqs. (4)–(7), Section 5.2.1 Eq. (8), Section 6 Eq. (9) | `Papers/arxiv-2508.13703/FeaturesAndPipeline.lean` | `fastEdfCheckFrom`, `fastEdfCheckFrom_filter_iff_edfCheck`, `schedAlgoSteps_le_two_mul`, `schedAlgo_preserves_feasible_early`, `jobBaseFeature`, `zScoreFeature`, `logRelFeature`, `robustJobFeatures`, `marginalEarlyProb`, `measureReal_eq_marginalEarlyProb`, `optimalityGap`, `fin3_optimal_schedule_witness` |
| Sections 3–4 (duality & Pinedo EDD), Section 4.2 (iterated reduction & Algorithm 2 *Refine*) | `Papers/arxiv-2508.13703/Refinement.lean` | `completionTimes_getElem_eq_completionTime`, `tardyWeight`, `isOptimalSchedule_iff_min_tardyWeight`, `isOptimalSchedule_eddSort_of_isOptimalSchedule`, `reduction_theorem_early_optimal_weight`, `reduction_theorem_tardy_optimal_weight`, `iterated_reduction_theorem`, `iterated_reduction_theorem_iff`, `refine`, `refine_realizable_of_reduced_feasible`, `schedAlgo_refine_feasible` |
| Root re-export | `Papers/arxiv-2508.13703.lean` | Re-exports `Problem`, `ReductionAndDominance`, `Algorithm`, `FeaturesAndPipeline`, and `Refinement` |
