# Balancing Client Participation in Federated Learning Using AoI (`arXiv:2505.05099v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Balancing Client Participation in Federated Learning Using AoI* by Alireza Javani and Zhiying Wang (`arXiv:2505.05099v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source `main.tex` of *Balancing Client Participation in Federated Learning Using AoI* (`arXiv:2505.05099v1`, Alireza Javani and Zhiying Wang), together with formal counterexamples and adjusted formulations verified in Lean 4 under standard Lean axioms.

### 1. Standing Assumptions 2 & 4 and Theorem 2

- **Location**: `main.tex`, Standing Assumptions 2 and 4 (`main.tex:478–483, 492–497`) and Theorem 2 (`main.tex:668–676`, proof `main.tex:1465–1588`).
- **Issue**:
  1. Standing Assumption 2 requires each local objective $F_i : E \to \mathbb{R}$ to be globally $\mu$-strongly convex ($\mu > 0$), while Standing Assumption 4 assumes a globally uniform stochastic gradient second-moment bound $\mathbb{E}[\|g_i(\theta, \xi)\|^2] \le G^2$ for all $\theta \in E$. On any nontrivial real inner product space $E$, these two conditions are mutually inconsistent: for any unbiased stochastic gradient $g_i$ of a globally $\mu$-strongly convex, $L$-smooth function $F_i$, $\|\nabla F_i(\theta)\| \to \infty$ as $\|\theta\| \to \infty$, so $\mathbb{E}[\|g_i(\theta, \xi)\|^2] \ge \|\nabla F_i(\theta)\|^2$ cannot be uniformly bounded on $E$.
  2. The statement of Theorem 2 (`main.tex:669`) cites only Assumptions 1 and 4, whereas its proof uses Assumptions 2 and 3 (strong convexity, unbiasedness, and bounded stochastic gradient variance $\sigma^2$), together with $K > 1$, $0 < \mu \le L$, $0 < \underline{\rho} \le \overline{\rho}$, and normalized client aggregation weights; the left-hand side of `main.tex:671` also writes $\theta(t)$ for the round-$T$ iterate $\theta(T)$.
- **Formal Counterexample**: `Papers.arxiv_2505_05099.no_global_bounded_grad_of_strongConvex` in `Papers/arxiv_2505_05099/ConvergencePrelims.lean` proves that no globally $\mu$-strongly convex ($\mu > 0$), $L$-smooth function on any nontrivial real inner product space admits an unbiased stochastic gradient satisfying $\mathbb{E}[\|g(\theta, \omega)\|^2] \le G^2$ for all $\theta \in E$.
- **Formalization**: Scoping the stochastic gradient second-moment bound in Assumption 4 to the $T$-round federated averaging iterates $\theta_i^{t,k}$ (for $t < T$, $k < K$) restores full consistency while supporting the exact convergence bound of Theorem 2 (`th1_convergence_bound_of_skew_ineq` and `th1_convergence_bound` in `Papers/arxiv_2505_05099/Convergence.lean`). Joint consistency of all amended hypotheses is witnessed on `EuclideanSpace ℝ (Fin 2)` in `exists_th1_nontrivial_witness` (`Papers/arxiv_2505_05099/ConvergenceWitness.lean`).

### 2. Appendix Lemma 2

- **Location**: `main.tex`, Appendix Lemma 2 (`main.tex:1240–1269`).
- **Issue**: The displayed inequality in Lemma 2 (`main.tex:1243–1246`) states
  $$\frac{1}{m}\mathbb{E}\Bigl\|\sum_{i \in S} \omega_i x_i\Bigr\|^2 \le \sum_{i \in S} \gamma_i \|x_i\|^2,$$
  where the expectation is over both the random client subset $S$ and the random weights $\omega_i$, yet the random set $S$ appears unbound outside the expectation on the right-hand side. When $S$ is random, evaluating the right-hand side at a realization of $S$ can be strictly smaller than the left-hand side.
- **Formal Counterexample**: `Papers.arxiv_2505_05099.lem2_random_subset_counterexample` in `Papers/arxiv_2505_05099/AppendixLemmas.lean` constructs a two-client instance on `EuclideanSpace ℝ (Fin 2)` with $m = 1$, $S$ uniformly chosen from $\{\{0\}, \{1\}\}$, $\omega_i = \mathbf{1}_{i \in S}$, $x_0 = e_0$, and $x_1 = 0$, where evaluating the right-hand side at the realization $S = \{1\}$ gives $0 < \frac{1}{2} = \frac{1}{m}\mathbb{E}\|\sum_{i \in S} \omega_i x_i\|^2$.
- **Formalization**: The stated inequality holds verbatim when $S$ is deterministic (`lem2_fixed_subset`), and for random $S$ of size $|S| = m$ (with $\omega_i = 0$ for $i \notin S$) it holds with the right-hand side summed over all $n$ clients, $\sum_{i=1}^n \gamma_i \|x_i\|^2$ (`lem2_repaired` in `Papers/arxiv_2505_05099/AppendixLemmas.lean`), which matches how Lemma 2 is applied in the proof of Lemma 3 (`main.tex:1338–1350`).

### 3. Theorem 5

- **Location**: `main.tex`, Theorem 5 (`main.tex:808–838`, proof `main.tex:1702–1813`).
- **Issue**: Under independent steady-state selection with probability $p_{\mathrm{avg}} = \sum_{a=0}^{m'} \pi_a p_a$ and uniform active weights $\omega_i = 1/|S|$ for $i \in S$, Theorem 5 models $|S| \sim \mathrm{Binomial}(n, p_{\mathrm{avg}})$ while simultaneously assuming $|S| > 0$ (`main.tex:809`) or uniform fallback selection of a single client when $S = \emptyset$ (`main.tex:1708`), yet states
  $$\Sigma = \sum_{i=1}^n \mathrm{Var}[\omega_i] = \sum_{s=1}^n \frac{1}{s}\binom{n}{s} p_{\mathrm{avg}}^s (1 - p_{\mathrm{avg}})^{n - s} - \frac{1}{n}.$$
  Whenever $0 < p_{\mathrm{avg}} < 1$, the empty-selection event has strictly positive probability $\mathbb{P}(S = \emptyset) = (1 - p_{\mathrm{avg}})^n > 0$. Combining the unconditioned binomial inverse-cardinality sum with the subtracted term $1/n$ mismatches all three natural conventions for $S = \emptyset$, and can even produce negative values.
- **Formal Counterexamples**: In `Papers/arxiv_2505_05099/MarkovVariance.lean`:
  - `th5_paper_formula_neg_counterexample` shows that at $n = 2$ and $p_{\mathrm{avg}} = 1/10$, the stated expression equals $-63/200 < 0$, contradicting $\Sigma \ge 0$.
  - `th5_forced_selection_mismatch` and `th5_all_conventions_mismatch` exhibit a concrete two-state AoI Markov chain ($m' = 1$, $p = (1/2, 1/2)$, $p_{\mathrm{avg}} = 1/2$, $n = 2$) where the stated expression evaluates to $1/8$, whereas the exact total weight variance is $11/32$ under zero-on-empty, $3/8$ under forced uniform single-client fallback on $S = \emptyset$, and $1/3$ under conditioning $\mathrm{Binomial}(n, p_{\mathrm{avg}})$ on $|S| > 0$.
- **Adjusted formulations**: In `Papers/arxiv_2505_05099/MarkovVariance.lean`, exact total weight variances are proved under all three conventions:
  1. **Zero-on-empty** ($\omega_i = 0$ on $S = \emptyset$): $\Sigma = \sum_{s=1}^n \frac{1}{s}\binom{n}{s} p_{\mathrm{avg}}^s (1 - p_{\mathrm{avg}})^{n - s} - \frac{(1 - (1 - p_{\mathrm{avg}})^n)^2}{n}$ (`th5_zero_on_empty_variance`, `th5_aoi_zero_on_empty_variance`).
  2. **Forced uniform fallback on $S = \emptyset$**: $\Sigma = \sum_{s=1}^n \frac{1}{s}\binom{n}{s} p_{\mathrm{avg}}^s (1 - p_{\mathrm{avg}})^{n - s} + (1 - p_{\mathrm{avg}})^n - \frac{1}{n}$ (`th5_forced_selection_variance`, `th5_aoi_forced_selection_variance`).
  3. **Conditioned on $|S| > 0$** (for $p_{\mathrm{avg}} > 0$): $\Sigma = \frac{1}{1 - (1 - p_{\mathrm{avg}})^n}\sum_{s=1}^n \frac{1}{s}\binom{n}{s} p_{\mathrm{avg}}^s (1 - p_{\mathrm{avg}})^{n - s} - \frac{1}{n}$ (`th5_conditioned_pos_variance`, `th5_aoi_conditioned_pos_variance`).

  At the deterministic boundary $p_{\mathrm{avg}} = 1$, all three formulas agree with the stated formula and equal $0$ (`th5_eq_paper_at_one`).

## Source & Attribution

- **Title**: *Balancing Client Participation in Federated Learning Using AoI*
- **Author(s)**: Alireza Javani, Zhiying Wang
- **Copyright**: Copyright © 2025 Alireza Javani, Zhiying Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05099 (`arXiv:2505.05099v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions, lemmas, theorems, and remarks in `main.tex` (`arXiv:2505.05099v1`), under standard Lean axioms with zero `sorry`s and zero custom axioms:

- **System Model and Age-of-Information (AoI) Markov Chain** (Section III): AoI recurrence, Policies 1–3, the `(m' + 1)`-state Markov chain (Figure 1), shifted geometric load distribution, unichain stationarity, return-time distribution and moments, and Theorem 1 (both cases `m' + 1 ≤ ⌊n/m⌋` and `m' ≥ ⌊n/m⌋`, global optimality over all unichain policies, and concrete parameter witnesses).
- **Federated Averaging Convergence Analysis** (Section IV & Appendix): Standing Assumptions 1–4, Definition 1 (local-global objective gap `Γ` and selection skew `ρ`), Appendix Lemmas 1–4, Theorem 2, Remarks 1–3, and a non-degenerate two-client joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
- **Total Aggregation Weight Variance for Client Selection Policies** (Section IV & Appendix): Theorem 3 and Remark 4 for uniform random subset selection without replacement, Theorem 4 and Remark 5 for dataset-size-proportional selection with replacement, and Theorem 5 for steady-state age-based Markov selection under all three empty-subset boundary conventions.

Empirical simulation experiments, training accuracy curves, and numerical tables in Section V (MNIST, CIFAR-10, and CIFAR-100 benchmarks, Figures 2–7, Tables 1–2) are outside the scope of formal mathematical proof.

Three mathematical discrepancies in `arXiv:2505.05099v1` (global bounded stochastic gradients vs. global strong convexity in Assumptions 2/4 and Theorem 2, the unbound random subset on the right-hand side of Appendix Lemma 2, and the empty-subset boundary omission in Theorem 5) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2505_05099` and are exported by `Papers/arxiv_2505_05099.lean`:

| Module | Contents | Source Correspondence (`main.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2505_05099/Defs.lean` | Core definitions (`aoiNext`, `aoiSeq`, `aoiTransitionMatrix`, `aoiStationaryDist`, `aoiAvgSelectionProb`, `optMarkovProbsCase1/2`, `globalLoss`, `localSgdStep`, `localGlobalGap`, `selectionSkew`, `totalWeightVariance`, `decayStepsize`, `convergeBound`, Policies 1–3 weights) | `main.tex:165–360, 410–544, 668–838` |
| `Papers/arxiv_2505_05099/AoIMarkovChain.lean` | Shifted geometric load distribution, `(m' + 1)`-state Markov chain unichain structure, unique stationary distribution, `p_avg = π_0`, and inter-selection return-time law/moments | `main.tex:227–360` |
| `Papers/arxiv_2505_05099/OptimalMarkov.lean` | Theorem 1 (Case 1, Case 2, combined unichain optimality) and concrete witnesses `(5, 1, 2)` and `(100, 15, 10)` | `main.tex:335–360, 993` |
| `Papers/arxiv_2505_05099/AppendixLemmas.lean` | Appendix Lemmas 1–4 (`lem1_grad_sq_le`, `lem2_fixed_subset`, `lem2_repaired`, `lem2_random_subset_counterexample`, `lem3_local_discrepancy`, `lem4_global_sq_dist_le`) | `main.tex:1174–1464` |
| `Papers/arxiv_2505_05099/SamplingVariance.lean` | Policy 1 (`th3_random_policy_variance`, `remark4_random_policy_homogeneous`) and Policy 2 (`th4_probabilistic_policy_variance`, `th4_probPolicyMeasure_variance`, `remark5_probabilistic_policy_homogeneous`) | `main.tex:698–807, 1589–1701` |
| `Papers/arxiv_2505_05099/MarkovVariance.lean` | Policy 3 exact total weight variance under zero-on-empty, forced-fallback, and conditioned-nonempty conventions, AoI Markov bridges, `p_avg = 1` agreement, and counterexamples to the Theorem 5 variance formula | `main.tex:808–838, 1702–1813` |
| `Papers/arxiv_2505_05099/ConvergencePrelims.lean` | Global smoothness and strong-convexity inheritance, `selectionSkew_nonneg`, `selectionSkew_le_L_div_mu`, `trajectorySelectionSkew`, `no_global_bounded_grad_of_strongConvex`, scalar recurrence, Remarks 1–3, and `fedAvgLocal`/`fedAvgGlobal` | `main.tex:445–544, 677–681` |
| `Papers/arxiv_2505_05099/Convergence.lean` | Multi-round federated averaging convergence upper bound for general state-dependent/AoI Markov selection (Theorem 2: `th1_convergence_bound_of_skew_ineq`, `trajectorySelectionSkew_ge_of_indep`, `th1_convergence_bound`) | `main.tex:668–676, 1465–1588` |
| `Papers/arxiv_2505_05099/ConvergenceWitness.lean` | Non-degenerate two-client, two-round temporally-dependent AoI Markov joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`exists_th1_nontrivial_witness`) | `main.tex:471–544, 668–676` |
| `Papers/arxiv_2505_05099.lean` | Umbrella module re-exporting all nine submodules | — |
