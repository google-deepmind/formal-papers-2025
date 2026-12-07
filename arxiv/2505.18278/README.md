# Formalization of `arXiv:2505.18278`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical problem formulations, complexity bounds, and
evaluation metrics from Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan,
Maryam Alothman, and Jumana Almuhaidib, *A Comparative Review of Parallel Exact, Heuristic,
Metaheuristic, and Hybrid Optimization Techniques for the Traveling Salesman Problem*
(`arXiv:2505.18278`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `CslibFrontier` carriers.

The source manuscript is a comparative literature review without formal theorem environments. This
package formalizes every compiled mathematical formulation, complexity bound, and evaluation metric
in `main.tex` (Section 1 and compiled Equations (1)–(14) in
Section 4), recalling upstream `CslibFrontier` NP-completeness and Word-RAM Held–Karp theorems,
proving Miller–Tucker–Zemlin (MTZ) ILP soundness and completeness, and proving the exact
characterizations, invariances, bounds, and cross-metric couplings of every evaluation metric.

## Source & Attribution

- **Title**: *A Comparative Review of Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the Traveling Salesman Problem*
- **Author(s)**: Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib
- **Copyright**: Copyright © 2025 Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18278 (`arXiv:2505.18278v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Coverage Map

All declarations live in `namespace Papers.arxiv_2505_18278`. Compiled equation numbers follow
document order in `main.tex` (reordering the non-sequential internal identifiers in Section 4.3–4.4
so that Equations (10)–(14) appear in strict compiled order).

| Compiled Source Item | Module | Lean Declaration(s) | Upstream Carriers / Notes |
| :--- | :--- | :--- | :--- |
| §1 TSP permutation objective (`main.tex:91-99`) | `TSPComplexity` | `tourCost`, `optimalTourCost`, `isLeast_optimalTourCost`, `tourCost_comp_add`, `tourCost_reverse_of_symm`, `card_tsp_tours`, `card_rooted_tsp_tours` | `Equiv.Perm (Fin n)`, cyclic wraparound `i + 1 : Fin n` |
| §1 TSP NP-hardness (`main.tex:72,91`) | `TSPComplexity` | `TSP`, `SymTSP`, `tsp_mem_NP`, `tsp_npHard`, `tsp_npComplete`, `symTsp_npHard`, `symTsp_npComplete` | Direct 1:1 recall of `CslibFrontier.Computability.Complexity.Problems.TSP` and `.Symmetric` |
| §4.1.1 Eq. (1) Held–Karp time (`main.tex:369-372`) | `TSPComplexity` | `heldKarp`, `isLeast_heldKarp_tourCostNat`, `optimalTourCost_nat_eq_heldKarp`, `heldKarp_wordRAM_time_isBigO`, `heldKarpWordRAMSteps`, `heldKarpWordRAMSteps_executes`, `heldKarpWordRAMSteps_le`, `heldKarp_time_bound_isBigO` | Bridges `tourCostNat` to `Cslib.Algorithms.Lean.TSP.heldKarp` and bounds actual Word-RAM halting step count from `Cslib.Algorithms.WordRAM.HeldKarp` |
| §4.1.1 Eq. (2) Speedup (`main.tex:395-400`) | `ParallelMetrics` | `speedup`, `speedup_one`, `speedup_pos`, `speedup_eq_linear_iff`, `speedup_le_linear_iff`, `speedup_anti_right` | Characterizes ideal linear speedup $S = p$ |
| §4.1.2 Eq. (3) Strong scaling efficiency (`main.tex:415-419`) | `ParallelMetrics` | `strongScalingEfficiency`, `parallelEfficiency_eq_strongScaling` | Proves $E_s = PE = S / P$ |
| §4.1.2 Eq. (4) Weak scaling efficiency (`main.tex:422-426`) | `ParallelMetrics` | `weakScalingEfficiency`, `weakScalingEfficiency_mul_eq_one_iff`, `strong_mul_weakScalingEfficiency_of_linear_work` | Matches the source ratio $T(n, P) / T(n/P, 1)$ and proves $E_s \cdot E_w = 1$ under linear work |
| §4.1.3 Eq. (5) Optimality gap (`main.tex:449-455`) | `ParallelMetrics` | `optimalityGap`, `optimalityGap_nonneg`, `optimalityGap_eq_zero_iff`, `optimalityGap_tourCost_nonneg`, `optimalityGap_heldKarp_eq_zero` | Links zero optimality gap directly to exact `optimalTourCost` and `heldKarp` |
| §4.1.4 Eq. (6) Held–Karp memory (`main.tex:469-472`) | `TSPComplexity` | `heldKarpSpace`, `heldKarpSpace_eq_wordRAM_spaceBound`, `heldKarpSpace_isBigO_sharp`, `heldKarpSpace_isBigO` | Proves both sharper $\mathcal{O}(n \cdot 2^n)$ and Eq. (6) $\mathcal{O}(n^2 \cdot 2^n)$ bounds for `Cslib.Algorithms.WordRAM.HeldKarp.Instance.spaceBound` |
| §4.1.4 Eq. (7) ILP memory (`main.tex:476-479`) | `TSPComplexity` | `MTZSolution`, `mtzCost`, `mtzOfPerm`, `exists_perm_of_mtz`, `isLeast_mtzCost_optimalTourCost`, `mtzVarCount_isBigO`, `mtzConstraintCount_isBigO`, `mtzSparseMatrixNNZ_isBigO`, `card_mtzVars_eq`, `card_mtzConstraints_eq`, `ilpMemory_isBigO`, `mtzMemory_isBigO` | Generic $\mathcal{O}(n^2)$ ILP memory bound plus full MTZ ILP subtour-elimination equivalence and $\mathcal{O}(m^2)$ variable, constraint (with diagonal $x_{ii}=0$), and sparse-matrix entry counts |
| §4.1.5 Eq. (8) Parallel efficiency (`main.tex:505-511`) | `ParallelMetrics` | `parallelEfficiency`, `parallelEfficiency_eq_one_iff_time`, `time_double_processors_of_perfect_scaling`, `amdahl_speedup_le`, `amdahl_parallelEfficiency_lt_one` | Perfect-scaling halving under processor doubling and strict $PE < 1$ under Amdahl/synchronization overhead |
| §4.3.1 Eq. (9) Heuristic Robustness Index (`main.tex:546-551`) | `HeuristicHybridMetrics` | `meanQuality`, `heuristicRobustnessIndex`, `heuristicRobustnessIndex_nonneg`, `heuristicRobustnessIndex_scale`, `heuristicRobustnessIndex_eq_secondMoment_sub_one`, `heuristicRobustnessIndex_eq_zero_iff` | Scale invariance, variance/second-moment identity, and zero-iff-constant characterization |
| §4.3.2 Eq. (10) Convergence rate (`main.tex:558-563`) | `HeuristicHybridMetrics` | `HasConvergenceRate`, `hasConvergenceRate_refl`, `hasConvergenceRate_trans`, `hasConvergenceRate_add`, `hasConvergenceRate_const_mul` | `Asymptotics.IsBigO` formulation along `Filter.atTop` |
| §4.3.3 Eq. (11) Shannon–Wiener entropy (`main.tex:574-579`) | `HeuristicHybridMetrics` | `IsProbDist`, `shannonWienerEntropy`, `shannonWienerEntropy_pmf_eq`, `shannonWienerEntropy_nonneg`, `shannonWienerEntropy_le_log_card`, `shannonWienerEntropy_eq_log_iff_uniform`, `shannonWienerEntropy_eq_zero_iff_pointMass` | Bridged to `Cslib.Probability.PMF.entropy`; proves Gibbs bound $0 \le E(p) \le \log R$, strict uniqueness of uniform maximizer, and point-mass stagnation characterization |
| §4.3.3 Eq. (12) Spread factor (`main.tex:585-590`) | `HeuristicHybridMetrics` | `coordCentroid`, `spreadFactor`, `spreadFactor_eq_meanAbsDev`, `spreadFactor_eq_zero_iff`, `spreadFactor_translate`, `spreadFactor_scale`, `spreadFactor_le_stdDev` | Mean-absolute-deviation identity, translation/scaling laws, and Cauchy–Schwarz bound by empirical std-dev |
| §4.4.1 Eq. (13) Hybrid Integration Ratio (`main.tex:606-611`) | `HeuristicHybridMetrics` | `hybridIntegrationRatio`, `bestStandaloneQuality`, `hybridIntegrationRatioOfComponents`, `hybridIntegrationRatioOfComponents_pos_iff` | Positive HIR iff hybrid beats every standalone component |
| §4.4.2 Eq. (14) Algorithmic Synergy Index (`main.tex:620-630`) | `HeuristicHybridMetrics` | `algorithmicSynergyIndex`, `algorithmicSynergyIndex_gt_one_iff`, `algorithmicSynergyIndex_lt_one_iff`, `asi_le_one_add_hir_div_hundred`, `hir_pos_of_asi_gt_one`, `asi_lt_one_at_best_standalone` | Synergy/redundancy thresholds and coupling $\mathrm{ASI} \le 1 + \mathrm{HIR}/100$ (`ASI > 1 → HIR > 0`) |
| Non-degenerate witnesses | `Witnesses` | `witness_sampleDist4_heldKarp`, `witness_tsp_mtz_optimalityGap`, `witness_heldKarp_wordRAM_time`, `witness_mtz_ilp_counts`, `witness_parallel_scaling`, `witness_hri`, `witness_shannonWienerEntropy`, `witness_spreadFactor`, `witness_hybrid_hir_asi` | Concrete multi-city / Word-RAM / MTZ / multi-processor / multi-component witnesses |

## Formalization Notes

- **Held–Karp city indexing in Eq. (1) and Eq. (6) (`main.tex:369-372`, `469-472`)**: Upstream `Cslib.Algorithms.WordRAM.HeldKarp.Instance` indexes `n : ℕ` non-origin cities (`n + 1` total cities in `Fin (n + 1)`). Since $2^{n+1}(n+1)^2 = \Theta(2^n n^2)$, the Word-RAM step-count bound `heldKarp_time_bound_isBigO` and space bound `heldKarpSpace_isBigO` hold uniformly in both `n` and `n + 1`.
- **ILP memory bound in Eq. (7) (`main.tex:474-482`)**: The survey states $M(n) = \mathcal{O}(n^2)$ for ILP solvers whose memory grows with variable and constraint counts while noting that storing large coefficient matrices, branching trees, and intermediate LP relaxations can become a bottleneck. `TSPComplexity.lean` proves both the general asymptotic statement `ilpMemory_isBigO` (for any ILP formulation with $\mathcal{O}(n^2)$ variables, $\mathcal{O}(n^2)$ constraints, and memory $\mathcal{O}(\text{vars} + \text{cons})$) and its concrete Miller–Tucker–Zemlin instantiation (`MTZSolution` on $m = n + 2 \ge 2$ cities, since $m = 1$ admits no loopless tour satisfying $x_{00} = 0$ and $\sum_j x_{0j} = 1$), including exact counts for `mtzVarCount` ($m^2 + m$), `mtzConstraintCount` ($m$ diagonal constraints $x_{ii} = 0$, $2m$ degree constraints, and $(m - 1)^2$ MTZ inequalities), and `mtzSparseMatrixNNZ` ($m + 2m^2 + 3(m - 1)^2$ sparse matrix entries).
- **Weak scaling divisibility in Eq. (4) (`main.tex:422-426`)**: `weakScalingEfficiency` uses integer division `n / P` on `ℕ`, which agrees with exact scaling $n = P \cdot n'$ whenever $P > 0$ and $P \mid n$ (`weakScalingEfficiency_mul_eq_one_iff`, `strong_mul_weakScalingEfficiency_of_linear_work`).
- **Convergence-rate parameterization in Eq. (10) (`main.tex:558-563`)**: `HasConvergenceRate` formalizes $C(n, \theta) = \mathcal{O}(f(n, \theta))$ along `Filter.atTop` in problem size `n` for fixed algorithm hyperparameters `θ : Θ`.
- **Logarithm base in Eq. (11) (`main.tex:574-579`)**: `shannonWienerEntropy` uses the natural logarithm `Real.log` (with Lean's `Real.log 0 = 0` matching the $0 \log 0 = 0$ convention) and is bridged to base-2 `Cslib.Probability.PMF.entropy` via `shannonWienerEntropy_pmf_eq` ($E = H_2 \cdot \ln 2$).

## Module Structure

- `Papers/arxiv_2505_18278/TSPComplexity.lean` — TSP permutation formulation, upstream `CslibFrontier` NP-completeness & Held–Karp bounds, and MTZ ILP equivalence.
- `Papers/arxiv_2505_18278/ParallelMetrics.lean` — Speedup, strong/weak scaling, optimality gap, and parallel efficiency.
- `Papers/arxiv_2505_18278/HeuristicHybridMetrics.lean` — HRI, convergence rate, Shannon–Wiener entropy, spread factor, HIR, and ASI.
- `Papers/arxiv_2505_18278/Witnesses.lean` — Concrete unconditional ground witnesses.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2505_18278.TSPComplexity Papers.arxiv_2505_18278.ParallelMetrics Papers.arxiv_2505_18278.HeuristicHybridMetrics Papers.arxiv_2505_18278.Witnesses
lake exe axioms --module Papers.arxiv_2505_18278.Witnesses
lake exe runLinter --no-build
```
