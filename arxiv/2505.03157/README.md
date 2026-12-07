# Formalization of Glynn & Zheng (`arXiv:2505.03157`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter W. Glynn and Zeyu Zheng, *"A Regeneration-based a Posteriori Error Bound for a Markov Chain Stationary Distribution Truncation Algorithm"*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and indexing discrepancies encountered when formalizing Peter W. Glynn and Zeyu Zheng, *"A Regeneration-based a Posteriori Error Bound for a Markov Chain Stationary Distribution Truncation Algorithm"* (`arXiv:2505.03157`, `main.tex`), together with Lean counterexamples on genuine Markov chains and the corresponding amended statements.

### 1. Direct exterior exit from the regeneration state `z` (`Theorem 2.1`, `(22)`, `Theorem 2.2`)

- **Source location**: `main.tex` (`arXiv:2505.03157`), Section 2, Theorem 2.1 (`lines 434–450`, specifically `lines 444` and `448`), equation `(22)` (`lines 452–461`, specifically `lines 459–460`), and Theorem 2.2 (`lines 496–500`).
- **Note**: In `(18)` (`lines 391–400`), the single-excursion upper bound $((I - \tilde B)^{-1}(\tilde r + \tilde h_1))(x)$ is established for $x \in A' = A \setminus \{z\}$ and then carried over to cycles starting from $z$ via $\tilde\nu (I - \tilde B)^{-1}(\tilde r + \tilde h_1)$. When $P(z, A^c) > 0$, however, the chain can exit $A$ directly on the first step from $z$ (so $T_1 = 1 < \Gamma_1$ without visiting $A'$), contributing $\sum_{y \in A^c} P(z, y) g_i(y) \le h_i(z)$ to the expected first-excursion cost ($i=1$) and duration ($i=2$). Thus $\Delta_1$ and $\Delta_2$ require an additional $+h_1(z)$ and $+h_2(z)$ term unless $P(z, A^c) = 0$ or $h_1(z) = h_2(z) = 0$ (which holds in both Section 3 models).
- **Counterexample (`ThreeCycleCounterexample.lean`)**: Take the deterministic 3-cycle `0 → 2 → 1 → 0` on `Fin 3` (`threeCycleKernel`), with $z = 0$, $A = K = \{0, 1\}$, $r = g_1 = g_2 = \mathbf{1}_{\{2\}}$, and $h_1 = h_2 = \mathbf{1}_{\{0\}}$. Then every hypothesis of Assumption 1 (`threeCycle_isLyapunovAdmissible`) and $\delta = 1 > 0$ (`threeCycle_truncDelta_eq_one`) holds, yet:
  - `threeCycle_unadjusted_thm1_cost_counterexample`: the unadjusted Theorem 2.1 upper bound evaluates to $0 < 1 = E_0 \sum_{j=0}^{\tau(0)-1} r(X_j)$.
  - `threeCycle_unadjusted_thm1_time_counterexample`: the unadjusted Theorem 2.1 time upper bound evaluates to $2 < 3 = E_0 \tau(0)$.
  - `threeCycle_unadjusted_eq220_thm2_counterexample`: the unadjusted ratio in `(22)` and Theorem 2.2 evaluates to $0$, whereas $|\pi(r) - \tilde\pi(r)| = 1/3 \le \|\pi - \tilde\pi\|_r$.
- **Amended formalization**: `kappaDelta₁` and `kappaDelta₂` (`Defs.lean`) include $+ h_1(z)$ and $+ h_2(z)$, yielding the universally valid theorems `thm1_cycle_cost_upper_bound`, `thm1_cycle_time_upper_bound` (`LyapunovExcursion.lean`), `eq220_pointwise_error_bound`, and `thm2_weightedTVDist_bound` (`ErrorBounds.lean`, verified on the 3-cycle in `threeCycle_repaired_bounds_hold`). The `*_of_ext_zero` corollaries recover the source expressions verbatim whenever $h_1(z) = 0$ and $h_2(z) = 0$.

### 2. Subscript index in the G/M/1 transition matrix (`Section 3, Model 1`)

- **Source location**: `main.tex` (`arXiv:2505.03157`), Section 3, Model 1 ("G/M/1 Model"), `lines 529–533`.
- **Note**: For $1 \le y \le x + 1$, the transition probability $P(x, y)$ is typeset as $\beta_{x+y-1}$, whereas the standard G/M/1 queueing transition from $x$ customers to $y$ customers corresponds to $(x + 1 - y)$ arrivals during a service interval, i.e., $\beta_{x+1-y}$ (which matches the stated boundary term $P(a, a+1) = \beta_0$ in `line 540`). With $\beta_{x+y-1}$ (`gm1RawMatrix`), row $1$ sums to $1 - \beta_0 + \beta_2 < 1$ because $(\beta_i)_{i \ge 0}$ is strictly decreasing (`strictAnti_gm1Beta`).
- **Counterexample (`GM1Model.lean`)**: `tsum_gm1RawMatrix_one_lt_one` and `not_isStochasticMatrix_gm1RawMatrix`.
- **Amended formalization**: `gm1Matrix` uses $\beta_{x+1-y}$ for $1 \le y \le x + 1$ and is proved row-stochastic (`isStochasticMatrix_gm1Matrix`) and `Measure.count`-irreducible (`isIrreducible_gm1Kernel`).

### 3. Truncation boundary index set in Section 3 numerical models (`Section 3, Models 1 & 2`)

- **Source location**: `main.tex` (`arXiv:2505.03157`), Section 3, `line 536` (`lines 538–540`) and `line 546` (`lines 560–563`).
- **Note**: In both Model 1 and Model 2, the truncation set is written as $A = \{0, 1, \dots, a-1\}$, while the exterior boundary formulas $h_i(x)$ are given as $0$ for $x \le a - 1$ and strictly positive at $x = a$ ($300 \beta_0 (a + 1)^{3-i}$ in Model 1 and $(a+1)^2 / 3$ in Model 2), matching $A = \{0, 1, \dots, a\}$ (`Set.Iic a`). On $A = \{0, \dots, a-1\}$ (`Set.Iio a`), state $a - 1 \in A$ has a positive one-step transition to $a \in A^c$ where $h_i(a - 1) = 0$.
- **Counterexamples (`GM1Drift.lean`, `RandomWalkModel.lean`)**:
  - `gm1_setIio_ext₁_counterexample` and `gm1_setIio_not_isLyapunovAdmissible` ($a \ge 1$).
  - `rw_setIio_ext_counterexample` and `rw_setIio_not_isLyapunovAdmissible` ($a \ge 2$ / all $a$).
- **Amended formalization**: Both models are formalized on $A = \{0, \dots, a\} = \text{Set.Iic } a$, where all Assumption 1 drift and exterior-exit inequalities hold (`gm1_isLyapunovAdmissible` for $a \ge 200$, `rw_isLyapunovAdmissible` for $a \ge 300$).

## Source & Attribution

- **Title**: *A Regeneration-based a Posteriori Error Bound for a Markov Chain Stationary Distribution Truncation Algorithm*
- **Author(s)**: Peter W. Glynn, Zeyu Zheng
- **Copyright**: Copyright © 2025 Peter W. Glynn, Zeyu Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03157v1 (`arXiv:2505.03157v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical results (Sections 1–2)**: All definitions, propositions, remarks, assumptions, displayed bounds `(1)`–`(22)`, Theorem 2.1, and Theorem 2.2 in `main.tex` are formalized unconditionally under standard Lean axioms, built on canonical Markov-chain (`Kernel`, `markovChainLaw`, `IsPositiveRecurrent`, `IsNullRecurrent`, `excursionMeasure`, `IsStochasticMatrix`, Foster–Lyapunov drift, `ProbabilityTheory.weightedTVDist`) and finite-matrix resolvent (`Matrix.inv`) abstractions.
- **Computational models (Section 3)**: Both Section 3 Markov chain examples—Model 1 (G/M/1 queue with $\lambda = 2.01$) and Model 2 (reflected random walk with upward step probability $1/3$)—are formalized completely as Markov kernels, proved positive recurrent, verified Lyapunov-admissible for all $a \ge 200$ and $a \ge 300$ respectively (including $a = 1000$), shown to satisfy $0 < \delta$, and instantiated in Theorem 2.1, `(10)`, `(22)`, and Theorem 2.2 (together with the exact stationary expectation $3/4$ for Model 2).
- **Out of scope**: Table 1 of Section 3 reports empirical CPU timings and decimal outputs from Python `np.linalg.solve` and Julia numerical experiments at $a \in \{10^3, 5 \times 10^3, 10^4\}$ alongside the comparison method of Infanger and Glynn (2022); these empirical software benchmarks and external literature comparison figures are outside the formalization scope.
- **Discrepancies documented**: Three minor statement discrepancies in `arXiv:2505.03157` (direct exterior-exit terms $h_1(z), h_2(z)$ when $P(z, A^c) > 0$, the G/M/1 subscript $\beta_{x+y-1}$ vs $\beta_{x+1-y}$, and the truncation boundary index set $\{0,\dots,a-1\}$ vs $\{0,\dots,a\}$) are verified with Lean counterexamples and repaired in full; see `## Formalization Notes`.

## Source-to-Module Mapping

All formal declarations live inside `namespace Papers.arxiv_2505_03157` (stating weighted total-variation bounds on canonical `ProbabilityTheory.weightedTVDist`):

| Source Section / Item | Module | Key Declarations |
|:--- |:--- |:--- |
| Root export (`arXiv:2505.03157`) | [Papers/arxiv-2505.03157.lean](Papers/arxiv_2505_03157/) | Re-exports all 13 paper submodules |
| Sections 1–2, `(3)`–`(6)`, `(13)`–`(14)`, `(20)`–`(21)`: truncation operators & Assumption 1 | [Defs.lean](Papers/arxiv_2505_03157/Defs.lean) | `transProb`, `truncMatrix`, `truncInv`, `truncProb`, `truncMeasure`, `truncBeta`, `truncDelta`, `kappaLower`, `kappaUpper`, `kappaDelta₁`, `kappaDelta₂`, `errorRatioBound`, `IsLyapunovAdmissible` |
| Section 2, `(2)`–`(4)` (and `ℝ≥0∞` taboo form for `(9)`): Neumann & taboo series | [NeumannTruncation.lean](Papers/arxiv_2505_03157/NeumannTruncation.lean) | `returnTime`, `exitTime`, `isUnit_one_sub_truncMatrix`, `truncInv_eq_tsum`, `regenerative_representation_apply`, `eq21_stationary_ne`, `eq22_stationary_self`, `stationary_expectation_eq_tabooCycleSum` |
| Section 2, `(7)` & path-space identities for `(5)`–`(6)`, `1 - \beta` | [TruncationPathSpace.lean](Papers/arxiv_2505_03157/TruncationPathSpace.lean) | `truncMatrix_pow_eq_prob`, `truncMulInvVec_eq_expected_visits`, `kappaLower_eq_lintegral`, `truncDenom_eq_lintegral`, `truncInvMulVec_ret_eq_prob`, `truncBeta_eq_prob`, `truncProb_eq_ratio`, `isProbabilityMeasure_truncMeasure` |
| Section 2, Proposition 2.1, Remarks 2.1–2.2, `(8)` | [TruncationConvergence.lean](Papers/arxiv_2505_03157/TruncationConvergence.lean) | `tendsto_truncProb_of_exhaustion`, `fixedStateAugmentedKernel`, `isInvariant_truncMeasure_fixedStateAugmentedKernel`, `eq_truncMeasure_of_invariant_fixedStateAugmentedKernel`, `eq26_null_recurrent_ratio`, `tendsto_truncProb_div_of_isNullRecurrent` |
| Section 2, `(15)`–`(16)`: Lyapunov hitting bounds & positive recurrence | [LyapunovHitting.lean](Papers/arxiv_2505_03157/LyapunovHitting.lean) | `hitTime`, `isPositiveRecurrent_of_isLyapunovAdmissible`, `lintegral_hitTime_sum_le`, `eq213_lyapunov_cost_bound`, `eq214_lyapunov_time_bound` |
| Section 2, `(17)`: excursion stopping times & Strong Markov integrals | [ExcursionTimes.lean](Papers/arxiv_2505_03157/ExcursionTimes.lean) | `hittingStrictAfter`, `excursionReturn`, `excursionExit`, `excursionCount`, `eq215_cycle_decomposition`, `isStoppingTime_excursionReturn`, `setLIntegral_stoppedValue_shift_iterate` |
| Section 2, `(18)`–`(21)`, Theorem 2.1 | [LyapunovExcursion.lean](Papers/arxiv_2505_03157/LyapunovExcursion.lean) | `eq216_single_excursion_bound`, `single_excursion_bound_self`, `eq217_excursion_i_bound`, `truncDelta_le_one`, `eq218_tail_contraction`, `eq219_tail_geom_bound`, `thm1_cycle_cost_upper_bound`, `thm1_cycle_time_upper_bound` |
| Section 2, `(9)`–`(12)`, `(22)`, Theorem 2.2, Remark 2.3 | [ErrorBounds.lean](Papers/arxiv_2505_03157/ErrorBounds.lean) | `kappaLower_le_cycleCost`, `kappaLowerTime_le_meanReturnTime`, `eq27_stationary_expectation_real`, `eq28_stationary_expectation_bounds`, `eq29_truncExpectation_bounds`, `eq210_abs_sub_le`, `eq220_pointwise_error_bound`, `thm2_weightedTVDist_bound`, `thm2_weightedTVDist_bound_same_lyapunov` |
| 3-cycle counterexample for unadjusted `h_i(z) = 0` bounds | [ThreeCycleCounterexample.lean](Papers/arxiv_2505_03157/ThreeCycleCounterexample.lean) | `threeCycleKernel`, `threeCycle_unadjusted_thm1_cost_counterexample`, `threeCycle_unadjusted_thm1_time_counterexample`, `threeCycle_unadjusted_eq220_thm2_counterexample`, `threeCycle_repaired_bounds_hold` |
| Section 3, Model 1 (G/M/1 queue kernel & raw index check) | [GM1Model.lean](Papers/arxiv_2505_03157/GM1Model.lean) | `gm1Lam`, `gm1Beta`, `gm1Matrix`, `gm1Kernel`, `isStochasticMatrix_gm1Matrix`, `isIrreducible_gm1Kernel`, `not_isStochasticMatrix_gm1RawMatrix` |
| Section 3, Model 1 (drift, positive recurrence, admissibility) | [GM1Drift.lean](Papers/arxiv_2505_03157/GM1Drift.lean) | `gm1_foster_drift_linear`, `gm1_drift_quad`, `gm1_isPositiveRecurrent`, `gm1_isLyapunovAdmissible`, `gm1_setIio_not_isLyapunovAdmissible` |
| Section 3, Model 2 (reflected random walk & exact expectation `3/4`) | [RandomWalkModel.lean](Papers/arxiv_2505_03157/RandomWalkModel.lean) | `rwParam`, `rwKernel`, `rwStatMeasure`, `invariant_rwStatMeasure`, `tsum_rwStatMeasure_mul_rwCost`, `rw_drift_quad`, `rw_isLyapunovAdmissible`, `rw_setIio_not_isLyapunovAdmissible` |
| Section 3, Models 1 & 2 full Theorem 2.1–2.2 verification | [ModelBounds.lean](Papers/arxiv_2505_03157/ModelBounds.lean) | `gm1StatMeasure`, `gm1_truncDelta_pos`, `gm1_thm1_thm2`, `gm1_thm2_1000`, `rw_truncDelta_pos`, `rw_thm1_thm2`, `rw_thm2_1000` |
