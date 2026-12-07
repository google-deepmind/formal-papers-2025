# Robust Estimation of a Markov Chain Transition Matrix from Multiple Sample Paths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Lasse Leskelä and Maximilien Dreveton**, *"Robust estimation of a Markov chain transition matrix from multiple sample paths"*, `arXiv:2506.20325v2` (*Statistica Neerlandica* 80(1):e70023, 2026).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing `arXiv:2506.20325v2` (Lasse Leskelä and Maximilien Dreveton, *"Robust estimation of a Markov chain transition matrix from multiple sample paths"*, *Statistica Neerlandica* 80(1):e70023, 2026) in Lean 4.

All main theorems and corollaries in Section 3 (Theorems 3.1, 3.2, and 3.5, Remark 3.6, and Corollaries 3.7 and 3.8) as well as Theorem 6.2 and Propositions 6.3 and 6.4 hold without modification. Only the two general auxiliary order-$\alpha > 1$ Rényi change-of-measure lemmas in Section 6.4.1 require an explicit absolute-continuity hypothesis to avoid the extended-real indeterminate product $\infty \cdot 0 = 0$ on $Q$-null events.

---

### 1. Null-Event Absolute Continuity in Lemma 6.7

- **Source location**: `Paper-2025-12-04-Revision1-Submitted.tex`, lines 1688–1713 (`\label{the:RenyiBound}` in Section 6.4.1 of `arXiv:2506.20325v2`).
- **Source statement**: For any probability measures $P, Q$, any $\alpha > 1$, and any measurable set $A$,
  $$P(A) \le e^{(1 - 1/\alpha) D_\alpha(P \| Q)} \, Q(A)^{1 - 1/\alpha},$$
  where lines 1681–1686 set $D_\alpha(P \| Q) = \infty$ whenever $P$ is not absolutely continuous with respect to $Q$ (noting in passing that line 1682 omits `\log` typographically in prose whereas lines 1685 and 1709 use the standard logarithmic Rényi divergence satisfying $\int (\frac{dP}{dQ})^\alpha dQ = e^{(\alpha - 1) D_\alpha(P \| Q)}$).
- **Note**: Line 1697–1698 of the proof writes *"We assume that $P$ is absolutely continuous with respect to $Q$, because otherwise $D_\alpha(P \| Q) = \infty$ and the claim is trivial"*, and then applies Hölder's inequality with $\frac{1}{\beta} = 1 - \frac{1}{\alpha}$ to $\frac{dP}{dQ} 1_A$. While the $P \not\ll Q$ case is indeed trivial whenever $Q(A) > 0$, on a $Q$-null measurable event $A$ with $Q(A) = 0 < P(A)$ we have $Q(A)^{1 - 1/\alpha} = 0$ for every $\alpha > 1$; under the standard measure-theoretic `[0, \infty]` convention $\infty \cdot 0 = 0$, the right-hand side evaluates to $\infty \cdot 0 = 0 < P(A)$.
- **Lean counterexample**: `Papers.arxiv_2506_20325.not_renyi_measure_bound_without_ac` in `Papers/arxiv_2506_20325/Technical.lean` constructs two probability measures $P = \delta_0$ and $Q = \delta_1$ on `Fin 2` and the measurable event $A = \{0\}$, showing that for every $\alpha > 1$, $\neg (P(A) \le e^{(1 - 1/\alpha) D_\alpha(P \| Q)} Q(A)^{1 - 1/\alpha})$ in `ℝ≥0∞`.
- **Amended Lean statements**: `Papers.arxiv_2506_20325.renyi_measure_bound_ennreal` (in `ℝ≥0∞` under `hPQ : P ≪ Q`, for arbitrary $\alpha > 1$) and `Papers.arxiv_2506_20325.renyi_measure_bound` (in `ℝ` on general measurable spaces under `hPQ : P ≪ Q` and `InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≠ ∞`) in `Papers/arxiv_2506_20325/Technical.lean`.

---

### 2. Null-Event Absolute Continuity in Lemma 6.8

- **Source location**: `Paper-2025-12-04-Revision1-Submitted.tex`, lines 1715–1754 (`\label{the:NonstationaryMC}` in Section 6.4.1 of `arXiv:2506.20325v2`).
- **Source statement**: Let $\mathbb{P}_\mu$ (resp. $\mathbb{P}_\nu$) be the law of a random matrix $(X_{m,t})$ with independent rows, in which each row $m$ is a Markov chain with transition matrix $P_m$ and initial distribution $\mu_m$ (resp. $\nu_m$). Then for any $\mathcal{A} \subset \Omega^{M \times (T+1)}$ and any $\alpha > 1$,
  $$\mathbb{P}_\mu(\mathcal{A}) \le e^{(1 - \frac{1}{\alpha}) \sum_m D_\alpha(\mu_m \| \nu_m)} \, \mathbb{P}_\nu(\mathcal{A})^{1 - \frac{1}{\alpha}}.$$
- **Note**: Lemma 6.8 allows arbitrary initial distributions $\mu_m, \nu_m$ on $\Omega$ and deduces the inequality from tensorization together with Lemma 6.7. Even when every transition matrix $P_m$ is irreducible and aperiodic on $\Omega$, if $\mu_m \not\ll \nu_m$ for some row $m$ — for instance, $\mu_0 = \delta_0$ and $\nu_0 = \delta_1$ on `Fin 2` — then the initial-state event $\mathcal{A} = \{x \mid x_{0,0} = 0\}$ satisfies $\mathbb{P}_\nu(\mathcal{A}) = \nu_0(0) = 0$ while $\mathbb{P}_\mu(\mathcal{A}) = \mu_0(0) = 1$, so for every $\alpha > 1$ the right-hand side in `[0, \infty]` again evaluates to $\infty \cdot 0 = 0 < 1$.
- **Lean counterexample**: `Papers.arxiv_2506_20325.not_nonstationary_markov_ensemble_bound_without_ac` in `Papers/arxiv_2506_20325/PaulinEnsemble.lean` exhibits an irreducible and aperiodic row-stochastic transition matrix $P_0$ on `Fin 2` (with all entries equal to $1/2$) together with initial probability distributions $\mu_0 = \delta_0$ and $\nu_0 = \delta_1$, showing that for every $\alpha > 1$ the right-hand side vanishes on $\mathcal{A} = \{x \mid x_{0,0} = 0\}$ while $\mathbb{P}_\mu(\mathcal{A}) = 1$.
- **Amended Lean statements and impact on main results**: On the finite state space $\Omega$, rowwise absolute continuity $\mu_m \ll \nu_m$ automatically entails $D_\alpha(\mu_m \| \nu_m) < \infty$ for every $\alpha > 1$, so both the `ℝ≥0∞` bounds (`ensemblePathLaw_measure_bound_ennreal`, `nonstationary_markov_ensemble_bound_ennreal`) and the `ℝ` bounds (`ensemblePathLaw_measure_bound`, `nonstationary_markov_ensemble_bound`) in `Papers/arxiv_2506_20325/PaulinEnsemble.lean` require only `∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m)`. Throughout the paper (Theorem 6.2 and all results in Section 3), Lemma 6.8 is invoked solely at $\alpha = 2$ with $\nu_m = \pi_m$, the unique stationary distribution of the irreducible chain $P_m$. Because $\pi_m(x) > 0$ for every $x \in \Omega$ (`stationaryDist_pos`), $\mu_m \ll \pi_m$ and $D_2(\mu_m \| \pi_m) < \infty$ hold automatically for every initial probability distribution $\mu_m$, as formalized unconditionally in `Papers.arxiv_2506_20325.ensemblePathLaw_stationary_bound` and `Papers.arxiv_2506_20325.nonstationary_markov_ensemble_stationary_bound`.

## Source & Attribution

- **Title**: *Robust estimation of a Markov chain transition matrix from multiple sample paths*
- **Author(s)**: Lasse Leskelä, Maximilien Dreveton
- **Copyright**: © 2026 The Author(s). *Statistica Neerlandica* published by John Wiley & Sons Ltd on behalf of Netherlands Society for Statistics and Operations Research (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20325 (`arXiv:2506.20325v2`); DOI: https://doi.org/10.1111/stan.70023; *Statistica Neerlandica* 80(1):e70023, 2026.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2506_20325.lean` and `Papers/arxiv_2506_20325/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors, *Statistica Neerlandica*, John Wiley & Sons Ltd, or the Netherlands Society for Statistics and Operations Research is implied.

---

## Mathematical Scope

- **Formalized version**: `arXiv:2506.20325v2`.
- **Coverage**: Every formalizable definition, theorem, proposition, lemma, corollary, remark, and analytical example in Sections 2, 3, and 6 of `arXiv:2506.20325v2` is formalized, including the explicit admissible constants of Remark 3.6 and concrete intended-domain instantiations.
- **Empirical and narrative sections**: Section 4 reports Monte Carlo simulation experiments on finite random walks (its analytical upper bound $\|\hat{P} - P\|_\infty \le 2$ for stochastic matrices is formalized as `linfty_opNorm_sub_le_two_of_isStochasticMatrix` in `Defs.lean`), and Section 5 is narrative discussion of related work and future directions.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2506.20325v2`) | Content Summary | Lean 4 Module |
|:--- |:--- |:--- |
| Section 2 & Section 6.1 | State/transition counts $N_i, N_{i,j}$, empirical estimators $\hat{P}, \hat{\pi}$, visit-weighted ensemble mean $\tilde{P}$, stationary distributions $\pi_m$, Paulin pseudo-spectral gap $\gamma_m$, matrix $\ell_\infty$ operator norm, ensemble deviations $\Delta_1, \Delta_\infty$, Rényi-2 nonstationarity $\eta$, effective time $T'$, and Markov path/ensemble laws | `Papers/arxiv_2506_20325/Defs.lean` |
| Section 3.1 | Theorem 3.1 (`transition_matrix_error_explicit`, `transition_matrix_error`), Theorem 3.2 (`stationary_distribution_error_explicit`, `stationary_distribution_error`), Eq. (3.7) (`\label{eq:StationaryDistributionErrorTriangle}`, `stationary_distribution_target_error`), Example 3.3 (`clean_data_*`), and Example 3.4 (`mixtureEnsemble`, `mixture_*`) | `Papers/arxiv_2506_20325/MainResults.lean` |
| Section 3.2 | Perturbation bound Eq. (6.24) (`\label{eq:TransitionMatrixErrorCorrupted1}`, `norm_empiricalTransitionMatrix_corrupted_sub_le`), Theorem 3.5 (`transition_matrix_error_corrupted_explicit`, `transition_matrix_error_corrupted`), and Remark 3.6 constants $(7, 2, 144)$, $\sqrt{56}$, and $(7, 2, 4, 144)$ | `Papers/arxiv_2506_20325/MainResults.lean` |
| Section 3.3 | Corollary 3.7 (`transition_matrix_consistency`), Corollary 3.8 (`stationary_distribution_consistency`), Example 3.9 (`completeGraphLoopMatrix`, `completeGraphNoLoopMatrix`, `completeGraph_asymptotic_separation`), and joint intended-domain instantiations (`finThree_joint_nonasymptotic_error_bounds`, `completeGraph_joint_consistency`) | `Papers/arxiv_2506_20325/MainResults.lean`, `Papers/arxiv_2506_20325/CompleteGraph.lean` |
| Section 6.2.1–6.2.2 & Lemma 6.8 | Nonstationary ensemble Rényi change-of-measure bound of order $\alpha > 1$ (`nonstationary_markov_ensemble_bound`) and stationary $\alpha = 2$ specialization (`nonstationary_markov_ensemble_stationary_bound`), Theorem 6.2 (`ensemble_paulin_bernstein`), and Proposition 6.3 (`state_frequency_concentration`, `empiricalDist_concentration`) | `Papers/arxiv_2506_20325/PaulinEnsemble.lean` |
| Section 6.2.3 | Column-stacked filtration and increments, Lemma 6.5 (`martingale_colCumProcess`), Lemma 6.6 (`colQuadVarCol_ae_eq`, `colQuadVarRow_ae_eq`, `max_quadVar_ae_le_sqrt_two_mul_stateCount`), and Proposition 6.4 (`transition_frequency_concentration`) | `Papers/arxiv_2506_20325/MartingaleTransitions.lean` |
| Section 6.4 | Lemma 6.7 order-$\alpha > 1$ Rényi change-of-measure bound (`renyi_measure_bound_ennreal`, `renyi_measure_bound`), Lemma 6.9 (`spectralNorm_diag_sub_outer_sq_le`, `spectralNorm_diag_sub_outer_le_sqrt_two`), and SVD modulo-$k$ stationary MGF bound (`nonreversible_paulin_modulo_mgf_bound`) | `Papers/arxiv_2506_20325/Technical.lean` |
| Umbrella export | Re-exports all six modules under `namespace Papers.arxiv_2506_20325` | `Papers/arxiv_2506_20325.lean` |

---

## Highlighted Results

1. **Nonasymptotic Transition-Matrix Estimation (`transition_matrix_error_explicit`, `transition_matrix_error`)**: For $M$ independent irreducible, aperiodic Markov chains of length $T$ with minimum average stationary probability $\bar{\pi}_{\min}$, effective sample horizon $T' = \gamma_{\min} T / (1 + (\gamma_{\min} T)^{-1})$, mean and worst-case transition perturbations $\Delta_1, \Delta_\infty$, and Rényi-2 nonstationarity $\eta$, whenever $M T' \ge 144 (\log(4|\Omega|/\varepsilon) + M \eta) / \bar{\pi}_{\min}$, with probability at least $1 - \varepsilon$:
   $$\|\hat{P} - P\|_\infty \le 7 \sqrt{\frac{|\Omega| \log(4|\Omega|/\varepsilon)}{\bar{\pi}_{\min} M T}} + 2 \min\!\left\{\frac{\Delta_1}{\bar{\pi}_{\min}}, \, \Delta_\infty\right\}.$$
2. **Stationary-Distribution Estimation (`stationary_distribution_error_explicit`, `stationary_distribution_target_error_explicit`)**: Without any lower-bound requirement on $\bar{\pi}_{\min}$ or $M T'$, with probability at least $1 - \varepsilon$:
   $$\|\hat{\pi} - \bar{\pi}\|_\infty \le \sqrt{56} \sqrt{\frac{\log(2|\Omega|/\varepsilon) + M\eta}{M T'}}.$$
3. **Robustness Against Arbitrarily Corrupted Trajectories (`transition_matrix_error_corrupted_explicit`)**: When $M_0$ trajectories indexed by $\iota \colon \mathrm{Fin}\, M_0 \hookrightarrow \mathrm{Fin}\, M$ form an independent Markov ensemble and the remaining $M - M_0$ trajectories are completely arbitrary (possibly adversarial), whenever $M_0 T' \ge 144 (\log(8|\Omega|/\varepsilon) + M_0 \eta^{(0)}) / (\bar{\pi}_{\min}^{(0)})^2$, with probability at least $1 - \varepsilon$:
   $$\|\hat{P} - P\|_\infty \le 7 \sqrt{\frac{|\Omega| \log(8|\Omega|/\varepsilon)}{\bar{\pi}_{\min}^{(0)} M_0 T}} + 2 \min\!\left\{\frac{\Delta_1^{(0)}}{\bar{\pi}_{\min}^{(0)}}, \, \Delta_\infty^{(0)}\right\} + 4 \frac{(M - M_0)/M}{\bar{\pi}_{\min}^{(0)}}.$$
4. **Complete-Graph Sparse-Regime Separation and Joint Instantiations (`CompleteGraph.lean`)**: Formalizes the complete-graph random walks with and without self-loops on `Fin n` ($n \ge 3$), proving $\Delta_1 = \Delta_\infty = 2/n$, $\bar{\pi}_{\min} = 1/n$, $\Delta_1 / \bar{\pi}_{\min} = 2$, and $\min\{\Delta_1/\bar{\pi}_{\min}, \Delta_\infty\} \to 0$ as $n \to \infty$, and instantiates all nonasymptotic, corrupted-row, and consistency theorems simultaneously on concrete heterogeneous nonstationary ensembles (`finThree_joint_nonasymptotic_error_bounds` and `completeGraph_joint_consistency`).

---
