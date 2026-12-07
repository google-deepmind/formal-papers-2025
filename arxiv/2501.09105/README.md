# Reliability of Three-State $k$-out-of-$n:G$ Systems with Non-Homogeneous Markov Components

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source (`Reliability_of_three-state_k-out-of-n_G_system.tex`) of Abdelmoumene Boulahia and Soheir Belaloui, *"Reliability of three-state k-out-of-n:G system with non-homogeneous Markov dependent components"*, `arXiv:2501.09105v1`, together with machine-checked counterexamples and exact amended statements in [`Examples.lean`](Papers/arxiv_2501_09105/Examples.lean).

### 1. Section 3, Example 1 (pp. 7–8): Initial-State Mismatch in $\Psi_{3,j}(t)$, $R^j(3)$, and $r^j(3)$

- **Compiled location**: `arXiv:2501.09105v1`, Section 3, Example 1 (`\begin{exemple}`, lines 249–286 of `Reliability_of_three-state_k-out-of-n_G_system.tex`).
- **Note**: Throughout Sections 1–2 (Eq. (1), Theorem 1, Proposition 1, Theorem 2, Proposition 2), the paper specifies the standing initial condition $\Pr\{X_0 = 0\} = 1$, i.e., $\bm{\bar{1}} = (1, 0, 0)$. Under $\Pr\{X_0 = 0\} = 1$ and the stated transition matrices $P_1, P_2, P_3$ (`ex1StepMatrix1`, `ex1StepMatrix2`, `ex1StepMatrix3`), the exact generating polynomials and state probabilities for $n = 3, k_1 = 2, k_2 = 3$ are:
  $$\Psi_{3,1}(t) = \frac{3}{200} + \frac{481}{4000} t + \frac{791}{2000} t^2 + \frac{1877}{4000} t^3 = 0.01500 + 0.12025 t + 0.39550 t^2 + 0.46925 t^3,$$
  $$\Psi_{3,2}(t) = \frac{297}{800} + \frac{1269}{4000} t + \frac{883}{4000} t^2 + \frac{363}{4000} t^3 = 0.37125 + 0.31725 t + 0.22075 t^2 + 0.09075 t^3,$$
  $$R^1(3) = \frac{3459}{4000} = 0.86475, \quad R^2(3) = r^2(3) = \frac{363}{4000} = 0.09075, \quad r^1(3) = \frac{387}{500} = 0.77400, \quad r^0(3) = \frac{541}{4000} = 0.13525.$$
  The paper instead prints $\Psi_{3,1}(t) = 0.0050 + 0.06300 t + 0.29975 t^2 + 0.63225 t^3$, $\Psi_{3,2}(t) = 0.21750 + 0.32450 t + 0.27650 t^2 + 0.18150 t^3$, $R^1(3) = 0.93200$, $R^2(3) = r^2(3) = 0.18150$, $r^1(3) = 0.75050$, and $r^0(3) = 0.06800$, which are the exact values obtained when starting in state $X_0 = 2$ ($\mu_0 = \delta_2$, $\bm{\bar{1}} = (0, 0, 1)$, where $p_1^{20} p_2^{00} p_3^{00} = 0.1 \times 0.2 \times 0.25 = 0.0050$).
- **Lean formalization**:
  - Counterexample under $\Pr\{X_0 = 0\} = 1$: `Papers.arxiv_2501_09105.ex1_printed_psi1_false`.
  - Exact repaired values under $\Pr\{X_0 = 0\} = 1$: `ex1_stdCountPgf_one`, `ex1_stdCountPgf_two`, `ex1_stdSystemAboveProb_one`, `ex1_stdSystemAboveProb_two`, `ex1_stdSystemStateProb_two`, `ex1_stdSystemStateProb_one`, and `ex1_stdSystemStateProb_zero`.
  - Verification of the printed $\Psi_{3,1}(t)$ under $\mu_0 = \delta_2$: `ex1_init2_countPgf_one`.

### 2. Section 3, Example 2 (p. 8): Initial-State Mismatch in $\Gamma(t_1, t_2)$ and $k_2 = 2$ Index in $r^j(3)$

- **Compiled location**: `arXiv:2501.09105v1`, Section 3, Example 2 (`\begin{exemple}`, lines 288–316 of `Reliability_of_three-state_k-out-of-n_G_system.tex`).
- **Note**:
  1. Under the standing initial condition $\Pr\{X_0 = 0\} = 1$ and the stated parameters $n = 3, k_1 = 3, k_2 = 1$, the exact joint bivariate PGF has constant term $\Gamma(0, 0) = \frac{3}{200} = 0.015$ (`ex2_stdJointCountPgf_eq`), and the state distribution probabilities are
     $$r^2(3) = \frac{503}{800} = 0.62875, \qquad r^1(3) = \frac{11}{100} = 0.11000, \qquad r^0(3) = \frac{209}{800} = 0.26125.$$
  2. The paper's printed $\Gamma(t_1, t_2)$ (lines 299–300, constant term $0.0050$) again evaluates $\mu_0 = \delta_2$ ($\Pr\{X_0 = 2\} = 1$; verified in `ex2_init2_jointCountPgf_eq`). Moreover, lines 304–315 evaluate $r^2(3)$ and $r^1(3)$ using threshold $k_2 = 2$ (summing terms with $y \ge 2$ and $|S_2| < 2$ in line 310, giving $0.18150 + 0.19275 + 0.08375 = 0.45800$, printed as $0.45795$ after truncating $0.19275$ to $0.1927$, and $r^1(3) = 0.25800$) rather than the stated threshold $k_2 = 1$ (which under $\mu_0 = \delta_2$ yields $r^2(3) = \frac{313}{400} = 0.78250$, $r^1(3) = \frac{33}{400} = 0.08250$, $r^0(3) = \frac{27}{200} = 0.13500$).
- **Lean formalization**:
  - Counterexample under $\Pr\{X_0 = 0\} = 1$: `Papers.arxiv_2501_09105.ex2_printed_gamma_const_false`.
  - Exact repaired values under $\Pr\{X_0 = 0\} = 1$: `ex2_stdJointCountPgf_eq`, `ex2_stdSystemStateProb_two`, `ex2_stdSystemStateProb_one`, and `ex2_stdSystemStateProb_zero`.
  - Verification of the printed $\Gamma(t_1, t_2)$ under $\mu_0 = \delta_2$: `ex2_init2_jointCountPgf_eq`.

## Source & Attribution

- **Title**: *Reliability of three-state k-out-of-n:G system with non-homogeneous Markov dependent components*
- **Author(s)**: Abdelmoumene Boulahia, Soheir Belaloui
- **Copyright**: Copyright © 2025 Abdelmoumene Boulahia, Soheir Belaloui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09105 (`arXiv:2501.09105v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical model, generating-function theorems, subset-expansion reliability formulas, homogeneous specializations, $k$-out-of-$n:F$ duality, and Section 3 numerical examples of `arXiv:2501.09105v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared probability and algebra structures (`Matrix.rowStochastic`, `Matrix.rowStochastic.toKernel`, `ProbabilityTheory.inhomMarkovChainLaw`, `Polynomial`, and `MvPolynomial`).

## Module Map

- [`Papers/arxiv_2501_09105.lean`](Papers/arxiv_2501_09105/): root import module re-exporting all formalization submodules.
- [`Papers/arxiv_2501_09105/Model.lean`](Papers/arxiv_2501_09105/Model.lean):
  - Component level counts `aboveStateCount` ($N_{n,j}$) and generalized three-state $k$-out-of-$n:G$ system state `systemState` ($\phi(X_1, \dots, X_n) \in \{0, 1, 2\}$).
  - Non-homogeneous Markov chain trajectory law `chainLaw` and standard initial-state specialization `stdChainLaw` ($\Pr\{X_0 = 0\} = 1$), with finite-cylinder factorization `chainLaw_prefix_prob` (Eq. (1)).
  - System reliability `systemAboveProb` ($R^j(n)$) and state distribution `systemStateProb` ($r^j(n)$, $j = 0, 1, 2$), partition identity `systemStateProb_zero_add_one_add_two`, increasing-regime simplification `systemAboveProb_one_eq_of_le` (Eq. (2)), and three-state $k$-out-of-$n:F$ duality `dualFSystemState_eq_systemState` (Section 4).
- [`Papers/arxiv_2501_09105/Increasing.lean`](Papers/arxiv_2501_09105/Increasing.lean):
  - Level indicator `levelIndicator` ($\mathcal{I}_a(b)$), univariate generating matrix `incStepMatrix` ($\bm{H}_c^j(t)$), and univariate PGF `countPgf` / `stdCountPgf` ($\Psi_{n,j}(t)$, Eq. (3)).
  - Backward suffix PGF recursion `backwardCountPgfVec_self`, `backwardCountPgfVec_step` (Eqs. (4)–(6)), and **Theorem 1** (`stdCountPgf_eq_matrix_prod`, `eval_stdCountPgf_eq_matrix_prod`).
  - Subset generating matrix `incSubsetMatrix` ($\bm{G}_{u,S}^j$, Eq. (7)), **Proposition 1** (`stdSystemAboveProb_eq_sum_subset`, `stdSystemStateProb_two_eq_sum_subset`, `stdSystemStateProb_one_eq_sum_subset`, `stdSystemStateProb_zero_eq_sum_subset`, Eqs. (8)–(10)), and **Remark 1** (`stdCountPgf_const_eq_pow`).
- [`Papers/arxiv_2501_09105/Decreasing.lean`](Papers/arxiv_2501_09105/Decreasing.lean):
  - Bivariate generating matrix `decStepMatrix` ($\bm{H}_c(t_1, t_2)$) and joint PGF `jointCountPgf` / `stdJointCountPgf` ($\Gamma(t_1, t_2)$, Eq. (13)).
  - Backward bivariate suffix PGF recursion `backwardJointPgfVec_self`, `backwardJointPgfVec_step` (Eqs. (11)–(13)), and **Theorem 2** (`stdJointCountPgf_eq_matrix_prod`, `eval_stdJointCountPgf_eq_matrix_prod`).
  - Subset-pair generating matrix `decSubsetMatrix` ($\bm{G}_{u,S_1,S_2}$, Eq. (14)), **Proposition 2** (`stdSystemStateProb_two_eq_sum_subset_pair`, `stdSystemStateProb_one_eq_sum_subset_pair`, `stdSystemStateProb_zero_eq_sum_subset_pair`, Eq. (15)), and **Remark 2** (`stdJointCountPgf_const_eq_pow`).
- [`Papers/arxiv_2501_09105/Examples.lean`](Papers/arxiv_2501_09105/Examples.lean):
  - Exact rational evaluations for Section 3 Example 1 ($n = 3, k_1 = 2, k_2 = 3$) and Example 2 ($n = 3, k_1 = 3, k_2 = 1$), formal counterexamples and repairs for the Section 3 numerical discrepancies (see `## Formalization Notes`), and joint non-vacuity verification `nonvacuity_increasing_and_decreasing`.

## Scope

All definitions, lemmas, propositions, theorems, remarks, and Section 3 analytical examples in `arXiv:2501.09105v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Table 1 in Section 3 (20-component numerical output tables for $n \in \{10, 15, 20\}$) is an illustrative numerical table rather than a mathematical theorem statement.
