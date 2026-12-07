# Online Multiple Resource Allocation Problems with Departures via the Primal-Dual Approach (`arXiv:2510.04737v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yusuf Amidu, Khaled Elbassioni, and Adriana F. Gabor, *Online Multiple Resource Allocation Problems with Departures via the Primal-Dual Approach* (`arXiv:2510.04737v1`).

## Source & Attribution

- **Title**: *Online Multiple Resource Allocation Problems with Departures via the Primal-Dual Approach*
- **Author(s)**: Yusuf Amidu, Khaled Elbassioni, Adriana F. Gabor
- **Copyright**: Copyright © 2025 Yusuf Amidu, Khaled Elbassioni, Adriana F. Gabor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04737 (`arXiv:2510.04737v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, LP/IP formulations, online primal-dual algorithms, intermediate lemmas, and main competitive-ratio theorems in `main_manuscript.tex` (`arXiv:2510.04737v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external `megatheorem` axioms or conditional conjecture hypotheses. All declarations are isolated inside `namespace Papers.arxiv_2510_04737`.

## Section-to-Module Mapping

- `Papers.arxiv_2510_04737.Basic` ([`Basic.lean`](Papers/arxiv_2510_04737/Basic.lean)) — Section 3 and Figure 1: discrete time-slot occupation intervals (`slotInterval`), the interval-halving overlap theorem for overloaded slots (`exists_half_overlap_of_sum_gt`), exponential potential update invariants and logarithmic competitive-ratio bounds (`exp_update_invariant`, `competitive_ratio_log_bound`, `competitive_ratio_pure_log_bound`), and unconditional binary primal and nonnegative dual optimal solutions with zero duality gap for per-batch degree-constrained matching LPs via total unimodularity and strong LP duality (`exists_bipartiteMatching_primal_dual_optimal`).
- `Papers.arxiv_2510_04737.BasicVariant` ([`BasicVariant.lean`](Papers/arxiv_2510_04737/BasicVariant.lean)) — Section 4: basic online multiple knapsack with departures (`OMKD`), offline IP/LP/dual `(IP)`, `(P)`, `(D)`, weak LP duality (`omkd_weak_duality`), Algorithm 1 (`alg1Primal`, `alg1DualU`, `alg1DualP`), Lemma 1 (`alg1_dual_feasible_and_price`), Lemma 2 (`alg1_step_objective_change`), Lemma 3 (`alg1_primal_feasible`), Theorem 1 (`thm1`, `thm1_pure_log`), and multi-request multi-resource witness (`omkd_nonvacuous_witness`).
- `Papers.arxiv_2510_04737.LoadBalancing` ([`LoadBalancing.lean`](Papers/arxiv_2510_04737/LoadBalancing.lean)) — Section 5: load-balancing online multiple knapsack with departures (`lbOMKD`), offline LP/dual `(P^lb)`, `(D^lb)`, weak LP duality (`lbOmkd_weak_duality`), Algorithm 2 (`algLbPrimal`, `algLbDualU`, `algLbDualP`, `algLbDualH`), Lemma 4 (`algLb_dual_feasible_and_price`), Lemma 5 (`algLb_batch_objective_change`), Lemma 6 (`algLb_primal_feasible`), Theorem 2 (`thm2`, `thm2_pure_log`), and multi-batch multi-resource witness (`lbOmkd_nonvacuous_witness`).
- `Papers.arxiv_2510_04737.MultiDimVariant` ([`MultiDimVariant.lean`](Papers/arxiv_2510_04737/MultiDimVariant.lean)) — Section 6: multi-dimensional online multiple knapsack with departures (`MdOMKD`), offline LP/dual `(P^mmd)`, `(D^mmd)`, weak LP duality (`mdOmkd_weak_duality`), Algorithm 4 (`alg4Primal`, `alg4DualU`, `alg4DualP`), Lemma 13 (`alg4_dual_feasible_and_price`), Lemma 14 (`alg4_step_objective_change`), Lemma 15 (`alg4_primal_feasible`), Theorem 3 (`\label{thm_4}`: `thm_4`, `thm_4_pure_log`), and multi-dimensional non-vacuity witness (`mdOmkd_nonvacuous_witness`).
