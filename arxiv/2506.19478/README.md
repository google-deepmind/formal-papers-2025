# ADDQ: Adaptive Distributional Double Q-Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the theoretical results in Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, and Martin Slowik, *"ADDQ: Adaptive Distributional Double Q-Learning"* (`arXiv:2506.19478v1`, ICML 2025).

## Source & Attribution

- **Title**: *ADDQ: Adaptive Distributional Double Q-Learning*
- **Author(s)**: Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, Martin Slowik
- **Copyright**: Copyright © 2025 Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, Martin Slowik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19478 (`arXiv:2506.19478v1`); ICML 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

All formalized statements and proofs in `Papers/arxiv_2506_19478/` live inside `namespace Papers.arxiv_2506_19478` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized theoretical scope (`main.tex`, `arXiv:2506.19478v1`)**:
  - **Section 2 & Figures 1 and 4**: Finite tabular MDPs, Bellman policy and optimality operators, Banach contraction fixed points $Q^\pi$ and $Q^*$, greedy policies and action gaps, the two-sided Gaussian bandit MDP, overestimation lower bounds (Proposition 2.1), distributional Bellman operator $T^\pi$, categorical/quantile parametrizations ($\mathcal{F}_{C,m+1}$, $\mathcal{F}_{Q,m}$), Algorithm 1, and cyclic distributional sample-variance chi-squared laws (Proposition 2.2).
  - **Section 3 (Algorithm 2 & Eq. (1))**: SARSA bias decomposition for Q-learning, Double Q-learning, Clipped Q-learning, and Weighted DQL; Algorithm 2 (ADDQ); and the adaptive variance-ratio weighting rule in Eq. (1) with its admissibility and measurability (`addq_adaptive_rule_admissible`).
  - **Section 3 (Theorem 3.1)**: Convergence of tabular categorical ADDQ (`thm_3_1_addq_categorical_control`), paired with a joint non-degenerate `Measure.infinitePi` rollout witness (`thm_3_1_addq_categorical_control_witness`).
  - **Appendix A**: Sudakov–Fernique Gaussian comparison (`lemma_a1_diff_bound`, `lemma_a1_comparison`), episodic Q-learning overestimation lower bounds (`thm_a2_repaired_episodicQ`, `thm_a2_cyclic_postBurnIn`), and cyclic target-measure sample-variance laws (`prop_a3_left`, `prop_a3_left_cyclicStep`, `prop_a3_right`, `prop_a3_right_cyclicStep`, `prop_a3_left_gamma_one`).
  - **Appendix D (definitions)**: Quantile family $\mathcal{F}_{Q,m}$ and quantile Huber loss in Eq. (4) (`quantileFamily`, `quantileHuberLoss`).
  - **Appendix F**: Cramér contraction and unique fixed point of $\Pi_C T^\pi$ (Remark F.1), split-tail Cramér characterization (Remark F.6), asynchronous stochastic approximation convergence (Lemma F.3), fair-Bernoulli Robbins–Monro thinning (Lemma F.5), adaptive double categorical policy evaluation (Lemma F.4), and categorical ADDQ control convergence (Theorem F.2).
- **Statement-level discrepancies**: Three quantitative results in Section 2 and Appendix A omit a scaling factor or burn-in/non-zero-visit hypothesis in their literal preprint statements. Explicit counterexamples and sharp repaired theorems under standard Lean axioms are recorded in [Formalization Notes](#formalization-notes).
- **Experimental sections**: Sections 4–6 and Appendices B, C, E (and the neural-network experimental setup of Appendix D) present empirical evaluations and deep-RL benchmarks on Atari and MuJoCo rather than theorem statements, and are outside formalization scope.

## Module Map

### Reusable Library Prerequisites (`PaperLib/`)

- `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`: Kernel-based finite tabular MDP primitives.
- `PaperLib.Probability.GaussianTail.MaxExpectationBounds`: Lower/upper expectation bounds and quantitative Sudakov–Fernique Gaussian covariance comparisons for maxima of independent Gaussians.
- `PaperLib.Probability.StochasticApproximation.AsynchronousContraction`: Adapted Robbins–Monro thinning and asynchronous sup-norm contraction convergence.
- `PaperLib.Probability.Cdf.CramerDistance`: Centered CDF Cramér metric $\ell_2$, Hilbert inner product, bootstrap shift/scaling, and categorical projection $\Pi_C$.
- `PaperLib.Statistics.Sufficiency.CochranSampleMean`: Cochran independence of sample mean and sum of squared deviations, and chi-squared law of Gaussian sample variances.
- `PaperLib.Probability.FiltrationEnlargement.Basic`: Filtration enlargement independence helper lemmas.

### Paper Modules (`Papers/arxiv_2506_19478/`)

| Module | Contents & Source Mapping |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2506_19478/Defs.lean) | Tabular MDPs, $Q^\pi$ & $Q^*$, unique optimal policies, action gaps, and two-sided bandit MDP (Figures 1 and 4) |
| [`DistributionalUpdates.lean`](Papers/arxiv_2506_19478/DistributionalUpdates.lean) | $b_{r,\gamma}\#$, $T^\pi$, $\Pi_C T^\pi$, $\mathcal{F}_{C,m+1}$, $\mathcal{F}_{Q,m}$, $\rho_\tau^\kappa$ (Eq. (4)), SARSA bias, Algorithms 1–2, `adaptiveBeta` (Eq. (1)) |
| [`BanditOverestimation.lean`](Papers/arxiv_2506_19478/BanditOverestimation.lean) | Lemma A.1, Theorem A.2, Proposition 2.1, and Notes 1–2 counterexamples & repairs |
| [`BanditSampleVariance.lean`](Papers/arxiv_2506_19478/BanditSampleVariance.lean) | Propositions 2.2 & A.3 ($\gamma^2$/$\gamma^4$ chi-squared laws) and Note 3 counterexample & $\gamma = 1$ case |
| [`CategoricalPolicyEval.lean`](Papers/arxiv_2506_19478/CategoricalPolicyEval.lean) | Remarks F.1 & F.6, Lemma F.3, and Lemma F.5 |
| [`BoundedCramerKernels.lean`](Papers/arxiv_2506_19478/BoundedCramerKernels.lean) | Bounded-support Cramér bounds, Giry measurability, and conditional transition identities |
| [`DoubleEvalBounds.lean`](Papers/arxiv_2506_19478/DoubleEvalBounds.lean) | Inductive invariants and side-agnostic Cramér inner-product decomposition for `addqStep` |
| [`CategoricalDoubleEval.lean`](Papers/arxiv_2506_19478/CategoricalDoubleEval.lean) | Lemma F.4 (adaptive double categorical policy evaluation) |
| [`MeanCramerTransport.lean`](Papers/arxiv_2506_19478/MeanCramerTransport.lean) | Hunt's bounded conditional dominated convergence, Cramér-to-mean bounds, and `addqStep` mean identities |
| [`CategoricalControlDiff.lean`](Papers/arxiv_2506_19478/CategoricalControlDiff.lean) | Twin-estimator expectation difference $Q^B_t - Q^A_t \to 0$ a.s. |
| [`CategoricalControlMeans.lean`](Papers/arxiv_2506_19478/CategoricalControlMeans.lean) | Step 1 of Theorems 3.1 & F.2 ($Q^A_t, Q^B_t \to Q^*$ a.s.) |
| [`CategoricalControl.lean`](Papers/arxiv_2506_19478/CategoricalControl.lean) | Theorems 3.1 & F.2, `addq_adaptive_rule_admissible`, and `thm_3_1_addq_categorical_control_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_19478
lake exe axioms --module Papers.arxiv_2506_19478
```

## Formalization Notes

During formalization of Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, and Martin Slowik, *"ADDQ: Adaptive Distributional Double Q-Learning"* (`arXiv:2506.19478v1`), three quantitative statements in Section 2 and Appendix A of `main.tex` were found to require minor hypothesis or scaling refinements for literal validity. Each discrepancy is accompanied by a public counterexample theorem and a repaired statement proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_19478`.

---

### 1. Missing $\sigma$ Scaling in Lemma A.1

- **Source location**: `main.tex`, lines 879–929 (Lemma A.1, Eq. (2), `arXiv:2506.19478v1`).
- **Discrepancy**:
  1. Eq. (2) (`main.tex:894`) states
     $$\left|\mathbb{E}\left[\max_{1 \le i \le k} \frac{1}{n_i}\sum_{j=1}^{n_i} X_j^i\right] - \mathbb{E}\left[\max_{1 \le i \le k} \frac{1}{n}\sum_{j=1}^{n} X_j^i\right]\right| \le \sqrt{2\gamma\ln k}$$
     for $X_j^i \stackrel{\mathrm{iid}}{\sim} \mathcal{N}(\mu, \sigma^2)$ and $\gamma := \max_{i \ne i'} \lvert 1/n_i + 1/n_{i'} - 2/n \rvert$. Both the variance identity in the proof (`main.tex:917-925`, writing $2/n$ and $1/n_i + 1/n_{i'}$ without $\sigma^2$) and the final bound omit the standard-deviation factor $\sigma$. Because scaling rewards by $\sigma$ multiplies the left-hand side by $\sigma$, the unscaled right-hand side $\sqrt{2\gamma\ln k}$ fails whenever $\sigma$ is large. The sharp bound via Sudakov–Fernique comparison is $\sigma\sqrt{\delta\ln k} \le \sigma\sqrt{2\delta\ln k}$ (writing $\delta$ for the maximum pairwise inverse-count discrepancy).
  2. Typographical slips in the surrounding text: `main.tex:880` prints `1/n_{n_i}` for `1/n_i`, and `main.tex:928` prints `1/n_i + 1/n_{i'} \ge 2` for `2/n`.
- **Counterexample (`Papers/arxiv_2506_19478/BanditOverestimation.lean`)**:
  - `Papers.arxiv_2506_19478.not_lemma_a1_unscaled_without_sigma`: explicitly instantiates $k = 2$, $n = 2$, $m = (1, 1)$, $\mu = 0$, $\sigma = 20$, and $\delta = 1$ on an i.i.d. Gaussian product probability space, proving $\sqrt{2 \delta \ln k} < \lvert \mathbb{E}[\max_i Z_i] - \mathbb{E}[\max_i Y_i] \rvert$.
- **Repaired theorems (`Papers/arxiv_2506_19478/BanditOverestimation.lean`)**:
  - `Papers.arxiv_2506_19478.lemma_a1_diff_bound`: proves the $\sigma\sqrt{\delta \ln k}$ (and $\sigma\sqrt{2\delta \ln k}$) difference bound for arbitrary $\sigma \ge 0$.
  - `Papers.arxiv_2506_19478.lemma_a1_comparison`: proves the monotonicity comparison Eq. (3) for arbitrary $\sigma \ge 0$.

---

### 2. Missing Visited-Arms / Burn-In Condition in Theorem A.2

- **Source location**: `main.tex`, lines 932–974 (Theorem A.2, `arXiv:2506.19478v1`).
- **Related main-text statement (Proposition 2.1)**: `main.tex`, lines 305–307 (`arXiv:2506.19478v1`), which summarizes this overestimation lower bound for both `(s_0, "left")` and `(s_0, "right")` and inherits the same burn-in condition.
- **Discrepancy**:
  1. Theorem A.2 (`main.tex:932-939`) initializes $Q_0 = 0$ and updates `(s_0, "left")` at steps $t = 1, \dots, Nk$ (`main.tex:957`) using step sizes $1/T_{s,a}(t)$, requiring only $1/n_a(t) + 1/n_{a'}(t) \ge 2/N$ (`n_a(t) = T_{s_1, a}(t)`). When root updates begin before every arm in $s_1$ has been visited at least once ($n_a(t) = 0$), unvisited arms still carry their initial value $Q_t(s_1, a) = 0$ rather than a Gaussian sample mean; for large $\mu_1 > 0$, those initial $0$ entries pull the averaged root estimate strictly below $Q^*(s_0, \text{"left"}) + \frac{\gamma}{\sqrt{\pi \ln 2}}\frac{\sigma_1 \sqrt{\ln k_1}}{\sqrt{N}}$.
  2. Minor notation typos in `main.tex`: $1/T_{s,a}(t)$ is undefined on the first visit ($T_{s,a}(0) = 0$, whereas `main.tex:931` writes $(t+1)^{-1}$ starting from $z_0 = 0$), `main.tex:938` prints `T_{s_{,a}}(t)`, and `main.tex:953` writes $\mathcal{N}(\mu, t\sigma^2)$ instead of $\mathcal{N}(\mu, \sigma^2 / T_{s_1, a}(t))$.
- **Counterexample (`Papers/arxiv_2506_19478/BanditOverestimation.lean`)**:
  - `Papers.arxiv_2506_19478.not_thm_a2_from_zero_unvisited`: constructs an episodic cyclic run with $k_1 = 2$, $k_2 = 1$, $N = 1$, $\mu_1 = 10$, $\sigma_1 = 1$, $\gamma = 1/2$ starting from $Q_0 = 0$ with zero burn-in ($T_0 = 0$). All arms satisfy $n_i(N k_1) = N$ and $2/N \le 1/n_i(N k_1) + 1/n_j(N k_1)$, yet the expected bias is strictly below $\frac{\gamma}{\sqrt{\pi \ln 2}} \frac{\sigma_1 \sqrt{\ln k_1}}{\sqrt{N}}$.
- **Repaired theorems (`Papers/arxiv_2506_19478/BanditOverestimation.lean`)**:
  - `Papers.arxiv_2506_19478.thm_a2_repaired_episodicQ`: proves the lower bound over any post-burn-in update window $[T_0, T)$ during which every arm has already been visited (`0 < armVisitCount arm i (t + 1)`) and satisfies `2/N ≤ 1/n_i(t + 1) + 1/n_j(t + 1)`.
  - `Papers.arxiv_2506_19478.thm_a2_cyclic_postBurnIn`: non-vacuous instantiation on cyclic exploration over `[k₁ - 1, N * k₁)`.
  - `Papers.arxiv_2506_19478.prop_2_1_left_and_right`: repaired Proposition 2.1 for both `(s_0, "left")` and `(s_0, "right")`.
  - `Papers.arxiv_2506_19478.cyclicTargetBanditLeftQ_overestimation_ge` and `Papers.arxiv_2506_19478.cyclicTargetBanditLeftQ_overestimation_le`: exact target-matrix bounds after all arms are sampled $N$ times (`main.tex:968-974`), where no burn-in issue arises.

---

### 3. Missing Discount-Factor Scaling ($\gamma^2$, $\gamma^4$) in Propositions 2.2 and A.3

- **Source location**: `main.tex`, lines 347–349 (Proposition 2.2) and 1002–1044 (Proposition A.3) in `arXiv:2506.19478v1`.
- **Discrepancy**:
  1. Both Proposition 2.2 (`main.tex:348`) and Proposition A.3 (`main.tex:1005, 1044`) state that the sample variance of $\hat{\eta}^{\mathrm{cyc},\mathrm{tar}}(s_0, \text{"left"})$ is $\frac{\sigma_1^2}{N-1}\chi_{N-1}^2$-distributed with expectation $\sigma_1^2$ and variance $\frac{2\sigma_1^4}{N-1}$. However, `main.tex:1032-1034` defines $\hat{\eta}^{\mathrm{cyc},\mathrm{tar}}(s_0, \text{"left"}) = b_{0,\gamma}\# \hat{\eta}^{\mathrm{cyc},\mathrm{tar}}(s_1, a^*)$, where $b_{0,\gamma}(z) = \gamma z$. Since scaling a distribution by $\gamma$ multiplies its variance by $\gamma^2$, the sample variance at $(s_0, \text{"left"})$ has law $\frac{\gamma^2 \sigma_1^2}{N-1}\chi_{N-1}^2$, expectation $\gamma^2 \sigma_1^2$, and variance $\frac{2\gamma^4 \sigma_1^4}{N-1}$ (which agrees with the stated formula only at $\gamma = 1$, whereas Section 2.1 specifies $\gamma \in (0, 1)$).
  2. Minor typographical slips in the surrounding prose: `main.tex:1003` writes $(s_1, \text{"left"})$ for $(s_0, \text{"left"})$; `main.tex:1036` writes $X_1^a, \dots, X_k^a$ for $X_1^a, \dots, X_N^a$; and `main.tex:489-491` writes $M(\nu) = \frac{1}{n}\sum_{i=1}^n a_i p_i$ (extraneous $1/n$ alongside normalized weights $\sum p_i = 1$), $S^2(\nu) = \frac{1}{n-1}\sum_{i=1}^n p_i (a_i - M(\nu))^2$, and omits a closing parenthesis in $S^2(\eta_t^A(s,a)$. Note that for adaptive weighting in Section 3.2, `relReturnVariance` is invariant under multiplying the variance functional by any positive constant such as $N/(N-1)$ (`relReturnVariance_const_mul`).
- **Counterexample (`Papers/arxiv_2506_19478/BanditSampleVariance.lean`)**:
  - `Papers.arxiv_2506_19478.bandit_sampleVariance_gamma_half_witness` and `Papers.arxiv_2506_19478.not_prop_a3_without_gamma_sq`: construct the explicit `twoSidedBanditKernel` instance with $\gamma = 1/2$, $\sigma_1 = 1$, $k_1 = 2$, $k_2 = 1$, $N = 2$, showing $\mathbb{E}[S^2] = 1/4 \ne 1$ and $\mathbb{V}(S^2) = 1/8 \ne 2$.
- **Repaired theorems (`Papers/arxiv_2506_19478/BanditSampleVariance.lean`)**:
  - `Papers.arxiv_2506_19478.prop_a3_left`, `Papers.arxiv_2506_19478.prop_a3_left_cyclicStep`, `Papers.arxiv_2506_19478.prop_a3_right`, `Papers.arxiv_2506_19478.prop_a3_right_cyclicStep`: exact $\frac{\gamma^2 \sigma^2}{N-1}\chi_{N-1}^2$ distribution, mean $\gamma^2 \sigma^2$, and variance $\frac{2\gamma^4 \sigma^4}{N-1}$.
  - `Papers.arxiv_2506_19478.prop_a3_left_gamma_one`: recovers the unscaled formula at $\gamma = 1$.
