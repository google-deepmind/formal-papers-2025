# Minimum Riesz s-Energy Subset Selection in Ordered Point Sets via Dynamic Programming

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Emmerich's paper *"Minimum Riesz s-Energy Subset Selection in Ordered Point Sets via Dynamic Programming"* (`arXiv:2502.01163`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimum Riesz s-Energy Subset Selection in Ordered Point Sets via Dynamic Programming*
- **Author(s)**: Michael Emmerich
- **Copyright**: Copyright © 2025 Michael Emmerich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01163 (`arXiv:2502.01163v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algorithms, theoretical properties, complexity bounds, worked 1D and 2D examples, greedy-failure non-nestedness arguments, and the flagship 2D Pareto-front non-optimality counterexample in `main.tex` (`arXiv:2502.01163`). All theorems live inside `namespace Papers.arxiv_2502_01163` and are proved unconditionally under standard Lean axioms. Large-scale 1,000-point numerical scatter plots in Sections 3.7–3.8 are empirical visualizations whose underlying analytical Pareto curves (`f₂ = 1 - f₁^{0.3}` and ZDT3) are formalized in `Theory.lean`.

## Module Structure

- `Papers/arxiv_2502_01163.lean` — root re-export module.
- `Papers/arxiv_2502_01163/Defs.lean` — Riesz `s`-energy (`rieszEnergy`), incremental cost (`rieszDelta`), global optimality predicates (`IsOptimalSubset`, `IsUniqueOptimalSubset`), 2D Pareto front definitions on `EuclideanSpace ℝ (Fin 2)` (`mkPoint2D`, `ParetoDominates`, `IsNonDominated`, `IsSortedParetoFront`, `IsStrictlySortedParetoFront`), and exact formalizations of Algorithm 1 (`dp1D`) and Algorithm 2 (`dp2D`) via `dpTable` and `dpSelect`.
- `Papers/arxiv_2502_01163/Theory.lean` — exact DP invariants (`dpTable_spec`, `dpTable_le_transition`, `dpSelect_spec`, `optimal_le_dpSelect`), 2D Pareto-front structure and Euclidean distance bounds (`isStrictlySortedParetoFront_of_nonDominated`, `pareto_dist_ge_f1_sub`, `pareto_dist_strictMono_right`, `pareto_rieszDelta_anti`), exact global optimality for `k ∈ {1, 2, 3, n}` (`dpSelect_optimal_one`, `dpSelect_optimal_two`, `dpSelect_optimal_full`, `dp1D_optimal_three`, `dp2D_optimal_three`), endpoint inclusion for optimal subsets (`optimalSubset_mem_endpoints_1d`, `optimalSubset_mem_endpoints_2d`), and analytical benchmark curves (`powerParetoPoint`, `powerPareto_isStrictlySortedParetoFront`, `zdt3Point`).
- `Papers/arxiv_2502_01163/Complexity.lean` — memoized dynamic programming algorithm (`dpMemoRunM`) instrumented in `Cslib.Algorithms.Lean.TimeM ℕ`, exact functional equivalence with `dpSelect` (`dpMemoRunM_ret_eq_dpSelect`), concrete `≤ 4 n² k` running-time bound (`dpMemoRunM_time_le`), and asymptotic `O(n² k)` time and `O(n k)` table-size bounds via `Cslib.CostIsBigO` (`dpMemoRunM_costIsBigO`, `dpTableStateCount_costIsBigO`).
- `Papers/arxiv_2502_01163/Examples1D.lean` — exact brute-force and DP table verifications for 1D Example 1 (`x = [0, 1, 3, 6]`, `ex1D1_bruteForce_uniqueOptimal`, `ex1D1_dp1D`) and 1D Example 2 (`x = [0, 2, 4, 7]`, `ex1D2_bruteForce_uniqueOptimal`, `ex1D2_dp1D`), plus a minimal 5-point 1D `k = 4` counterexample (`dp1D_not_always_optimal_k_four`) demonstrating sharpness of `k = 3` optimality.
- `Papers/arxiv_2502_01163/Examples2D.lean` — exact certified verification of 2D Example 1 (`k = 3, 4`: `ex2D1_k3_dp_and_optimal`, `ex2D1_k4_dp_and_optimal`), 2D Example 2 (`k = 3, 4`: `ex2D2_k3_dp_and_optimal`, `ex2D2_k4_dp_and_optimal`), non-nestedness and greedy failure (`ex2D2_greedy_fails`), the subproblem failure mechanism (`ex2D2_k4_subproblem_mechanism`), and the flagship `k = 5` counterexample (`ex2D2_k5_counterexample`, `dp2D_not_always_optimal`).

## Paper-to-Lean Correspondence

| Source section (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_01163` |
| :--- | :--- |
| §1, §2.1, §3.2 Riesz `s`-energy `E(S)` | `rieszEnergy`, `rieszEnergy_eq_half_sum_offDiag`, `rieszEnergy_1d_eq` |
| §2.2, §3.3 Incremental cost `Δ(p, i)` | `rieszDelta`, `rieszEnergy_insert_of_lt` |
| §2.2 Algorithm 1 (`alg:dp1d`, L105–127) | `dpTable`, `dpSelect`, `dp1D`, `dpTable_spec`, `dpSelect_spec` |
| §2.4 Table size `O(nk)` and time `O(n²k)` | `dpMemoRunM`, `dpMemoRunM_ret_eq_dpSelect`, `dpMemoRunM_time_le`, `dpMemoRunM_costIsBigO`, `dpTableStateCount_costIsBigO` |
| §2.5 Example 1 (`[0, 1, 3, 6]`, L139–182) | `ex1D1Points`, `ex1D1_bruteForce_uniqueOptimal`, `ex1D1_dpTable_two`, `ex1D1_dpTable_three`, `ex1D1_dp1D` |
| §2.5 Example 2 (`[0, 2, 4, 7]`, L183–224) | `ex1D2Points`, `ex1D2_bruteForce_uniqueOptimal`, `ex1D2_dpTable_two`, `ex1D2_dpTable_three`, `ex1D2_dp1D` |
| §3.2 Sorted 2D Pareto front (L231–253) | `ParetoDominates`, `IsNonDominated`, `IsSortedParetoFront`, `isStrictlySortedParetoFront_of_nonDominated` |
| §3.3 Algorithm 2 (`alg:dp2d`, L284–310) | `dp2D`, `dpTable_spec`, `dpSelect_spec`, `optimal_le_dpSelect` |
| §3.4 Distance lower bound & monotonicity (L326–331) | `pareto_dist_ge_f1_sub`, `pareto_dist_mono_right`, `pareto_dist_mono_left`, `pareto_rieszDelta_anti` |
| §3.5 2D Example 1 (`k = 3, 4`, L340–440) | `ex2D1Points`, `ex2D1_k3_dp_and_optimal`, `ex2D1_k4_dp_and_optimal` |
| §3.5 2D Example 2 (`k = 3, 4`) & greedy failure (L391–471) | `ex2D2Points`, `ex2D2_k3_dp_and_optimal`, `ex2D2_k4_dp_and_optimal`, `ex2D2_greedy_fails` |
| §3.6 Counterexample (`k = 5`, `fig:counterex`, L473–555) | `ex2D2_k4_subproblem_mechanism`, `ex2D2_k5_counterexample`, `dp2D_not_always_optimal` |
| §3.7–3.8 Analytical Pareto curves (L562, L581–586) | `powerParetoPoint`, `powerPareto_isStrictlySortedParetoFront`, `powerPareto_isNonDominated`, `zdt3Point` |

## Formalization Notes

1. **Cross-reference to `fig:subset3` vs. `fig:counterex` (`main.tex:314, 417, 624`, `arXiv:2502.01163`)**: Sections 2.3 (`main.tex:131`) and 3.5 (`main.tex:470`) accurately note that on the 7-point 2D Example 2, DP matches the brute-force optimum for `k = 3` and `k = 4`, and deviates from brute force at `k = 5` (Section 3.6, `fig:counterex`). However, lines 314, 417 (caption of `fig:subset3`), and 624 cross-reference `fig:subset3` (`k = 3`) as a non-optimal instance. We verify directly in `ex2D2_k3_dp_and_optimal` that DP and brute force both select `{P₁, P₄, P₇}` for `k = 3` on Example 2, and prove generally in `dp2D_optimal_three` (and `dp1D_optimal_three`) that Algorithms 1 and 2 are always globally optimal for `k ∈ {1, 2, 3, n}` on every strictly sorted 1D point set and strictly sorted 2D Pareto front (`s > 0`). Conversely, `ex2D2_k5_counterexample` and `dp2D_not_always_optimal` confirm the paper's `k = 5` counterexample (`fig:counterex`), and `dp1D_not_always_optimal_k_four` shows that exact optimality can already fail at `k = 4` even in 1D.
2. **Example 1 intermediate notation (`main.tex:174`, `arXiv:2502.01163`)**: In the display for `DP(3, 3) = DP(2, 2) + [1/(3 - 0) + 1/(3 - 1)]`, the intermediate expression writes `1 + (1/3 + 1)` instead of `1 + (1/3 + 1/2)`, while the final reported value `1.8333` equals the exact sum `11/6 = 1 + 1/3 + 1/2`, verified in `ex1D1_dpTable_three`.
3. **Memoization recurrence for `O(n² k)` complexity (`main.tex:135`, `arXiv:2502.01163`)**: Section 2.4 notes that `O(n² k)` total time is achieved with appropriate precomputation/memoization of `Δ(p, i)` values. In `Complexity.lean`, we make this explicit via the recurrence `Δ_r(p, j) = Δ_{r-1}(prev(p, r), j) + d(P_p, P_j)^{-s}`, proving both exact equivalence with `dpSelect` (`dpMemoRunM_ret_eq_dpSelect`) and the `O(n² k)` time bound (`dpMemoRunM_time_le`, `dpMemoRunM_costIsBigO`) using `Cslib.Algorithms.Lean.TimeM` and `Cslib.CostIsBigO`.
4. **Empirical large-dataset plots (`main.tex` Sections 3.7–3.8)**: The 1,000-point numerical experiments and scatter plots (`pareto100.png`, `zdt3_15choose1000.png`, `zdt3_30choose1000.png`) are empirical demonstrations rather than formal theorems; the analytical curves `f₂ = 1 - f₁^{0.3}` and ZDT3 are formalized in `Theory.lean` (`powerParetoPoint`, `powerPareto_isNonDominated`, `zdt3Point`).
