# Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical framework, Bayesian inference, expectation–maximization (EM) hyperparameter updates, greedy frame-selection algorithm, and weak-submodularity guarantees from Terhag, Knechtges, Basermann, Bach, Gerlach, Tank, and Tempone, *Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI* (`arXiv:2503.21443v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of Terhag, Knechtges, Basermann, Bach, Gerlach, Tank, and Tempone, *Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI* (`arXiv:2503.21443v1`). Each discrepancy is accompanied by a machine-checked counterexample on genuine sparse Bayesian learning (SBL) model instances satisfying all standing hypotheses of the paper, together with a proved amended statement in `Papers.arxiv_2503_21443`.

---

### 1. Real-Gaussian Marginal Likelihood Normalization (Section 2.2, `main.tex` line 275)

- **Source statement (`arXiv:2503.21443v1`, Section 2.2, line 275)**:
  For the real-valued Gaussian likelihood
  $$p(Y \mid X, \sigma^2) = \frac{\exp\left(-\frac{1}{2\sigma^2} \|A X - Y\|_F^2\right)}{(2\pi \sigma^2)^{NL/2}}$$
  and zero-mean Gaussian prior $p(X \mid \alpha) = \prod_{\ell=1}^L \mathcal{N}(0, \Gamma)$, the marginal likelihood is written as
  $$p(Y \mid \alpha, \sigma^2) = \int p(Y \mid X, \sigma^2) p(X \mid \alpha) \, dX = \frac{\exp\left(-\operatorname{tr}(Y^T \Sigma_y^{-1} Y)\right)}{\left(\pi^N \det \Sigma_y\right)^L},$$
  which uses the complex-Gaussian normalization $(\pi^N \det \Sigma_y)^{-L}$ and omits the factor $1/2$ in both the exponential and the denominator exponent.
- **Lean counterexample & amended theorem (`Papers.arxiv_2503_21443.ApplicationErrata` & `BayesianEM`)**:
  - `erratum_marginalLikelihood_counterexample`: on a valid $N = 1, M = 1, L = 1$ SBL instance (`A = transferMatrix (timeGrid 1 0 (1 / 4)) (freqGrid 1 1)`, `σ = 1`, `α = fun _ ↦ 1`, `Y = 0`), the true marginal integral equals `1 / Real.sqrt (6 * Real.pi)` whereas `printedMarginalLikelihood` evaluates to `1 / (3 * Real.pi) ≠ 1 / Real.sqrt (6 * Real.pi)`.
  - `integral_sblLikelihood_mul_sblPrior` and `repaired_marginalLikelihood_eq`: prove via exact Bochner integration that
    $$\int p(Y \mid X, \sigma^2) p(X \mid \alpha) \, dX = \frac{\exp\left(-\frac{1}{2} \operatorname{tr}(Y^T \Sigma_y^{-1} Y)\right)}{\left((2\pi)^N \det \Sigma_y\right)^{L/2}}.$$
  - Note that the log-marginal-likelihood objective $\mathcal{L}(\alpha, \sigma^2) = -\operatorname{tr}(Y^T \Sigma_y^{-1} Y) - L \log \det \Sigma_y$ in Eq. (8) (`main.tex` line 279) is unaffected because $\mathcal{L}(\alpha, \sigma^2) = 2 \log p(Y \mid \alpha, \sigma^2) + N L \log(2\pi)$ (`logMarginalCost_eq_log_marginalLikelihood`).

---

### 2. Log-Marginal-Likelihood Derivative Cross-Term and MacKay Update Denominator (Section 2.2, Eqs. (11)–(12), `main.tex` lines 293 & 299)

- **Source statement (`arXiv:2503.21443v1`, Section 2.2, Eqs. (11)–(12), lines 293 & 299)**:
  1. In Eq. (11) (line 293), the second equality collapses
     $$\operatorname{tr}\left(Y^T \Sigma_y^{-1} a_m a_m^T \Sigma_y^{-1} Y + Y^T \Sigma_y^{-1} a_{m+M} a_{m+M}^T \Sigma_y^{-1} Y\right) = \|Y^T \Sigma_y^{-1} a_m\|_2^2 + \|Y^T \Sigma_y^{-1} a_{m+M}\|_2^2$$
     into $\|Y^T \Sigma_y^{-1} (a_m + a_{m+M})\|_2^2$, dropping the cross term $2 \langle Y^T \Sigma_y^{-1} a_m, Y^T \Sigma_y^{-1} a_{m+M} \rangle$.
  2. In Eq. (12) (line 299), the MacKay fixed-point update for $m > 0$ is written as
     $$\alpha_m^{\text{new}} = \frac{\|(\mu_x)_m + (\mu_x)_{m+M}\|_2^2}{L \left(1 - \frac{1}{\alpha_m^{\text{old}}} \left((\Sigma_x)_{m,m} + (\Sigma_x)_{m+M,m+M}\right)\right)},$$
     carrying over the collapsed sum $\|(\mu_x)_m + (\mu_x)_{m+M}\|_2^2$ and writing $1$ instead of $2$ in the denominator (since $\alpha_m$ appears twice on the diagonal of $\Gamma$, at entries $m$ and $m+M$, so $\frac{\partial \Sigma_y}{\partial \alpha_m} = a_m a_m^T + a_{m+M} a_{m+M}^T$). As a consequence, the printed denominator can become negative for valid positive hyperparameters $\alpha_m > 0$, and positive fixed points of Eq. (12) do not solve $\frac{d\mathcal{L}}{d\alpha_m} = 0$.
- **Lean counterexamples & amended theorems (`Papers.arxiv_2503_21443.ApplicationErrata` & `BayesianEM`)**:
  - `erratum_costDeriv_counterexample`: on $N = 4, M = 1, L = 1$ with `A = transferMatrix (timeGrid 4 0 (1 / 4)) (freqGrid 1 1)`, `σ = 1`, `α = ![1, 1]`, and `Y = Matrix.of ![![3], ![3], ![0], ![0]]`, the true derivative $\frac{\partial \mathcal{L}}{\partial \alpha_1}$ equals $2/3$ whereas `printedCostDeriv` evaluates to $-4/3$.
  - `erratum_mackayAlphaUpdate_neg_counterexample`: on the same $N = 4, M = 1, L = 1$ Fourier model with `σ = 2`, `α = ![1, 1]`, and `Y = Matrix.of ![![3], ![0], ![-3], ![0]]`, `printedMackayAlphaUpdate` yields $-3 < 0$ (violating prior variance positivity $\alpha_1 > 0$), whereas the repaired update `mackayAlphaUpdate` yields $3/2 > 0$.
  - `erratum_mackayAlphaUpdate_fixedPoint_counterexample`: on the same model with `σ = 1`, `α = ![1, 4]`, and `Y = Matrix.of ![![3], ![0], ![-3], ![0]]`, $\alpha_1 = 4$ is an exact stationary point ($\frac{\partial \mathcal{L}}{\partial \alpha_1} = 0$) fixed by `mackayAlphaUpdate` (`= 4`), whereas `printedMackayAlphaUpdate` evaluates to $64/7 \neq 4$.
  - `hasDerivAt_logMarginalCost_succ`, `repaired_costDeriv_eq`, `mackay_denom_pos_transferMatrix`, and `mackayAlphaUpdate_eq_self_iff_deriv_eq_zero`: prove the exact derivative
    $$\frac{d\mathcal{L}}{d\alpha_m} = \|Y^T \Sigma_y^{-1} a_m\|_2^2 + \|Y^T \Sigma_y^{-1} a_{m+M}\|_2^2 - L\left(a_m^T \Sigma_y^{-1} a_m + a_{m+M}^T \Sigma_y^{-1} a_{m+M}\right)$$
    and prove that the repaired MacKay update
    $$\alpha_m^{\text{new}} = \frac{\|(\mu_x)_m\|_2^2 + \|(\mu_x)_{m+M}\|_2^2}{L \left(2 - \frac{1}{\alpha_m^{\text{old}}} \left((\Sigma_x)_{m,m} + (\Sigma_x)_{m+M,m+M}\right)\right)}$$
    has a strictly positive denominator for every Fourier transfer matrix (`0 < N`, `0 < L`) and satisfies $\alpha_m^{\text{new}} = \alpha_m^{\text{old}} \iff \frac{d\mathcal{L}}{d\alpha_m} = 0$.

---

### 3. Noise Variance Update Parenthesization (Section 2.2, Eq. (13), `main.tex` line 305)

- **Source statement (`arXiv:2503.21443v1`, Section 2.2, Eq. (13), line 305)**:
  The noise variance update is printed as
  $$\left(\sigma^2\right)^{\text{new}} = \frac{1}{N - K} \operatorname{tr}\left((I_N - A_{\mathcal{M}} A_{\mathcal{M}}^+ S_y)\right),$$
  placing the closing parenthesis after $S_y$ instead of around the orthogonal residual projector $(I_N - A_{\mathcal{M}} A_{\mathcal{M}}^+)$.
- **Lean counterexample & amended theorem (`Papers.arxiv_2503_21443.ApplicationErrata` & `BayesianEM`)**:
  - `erratum_sigmaSqUpdate_counterexample`: for $N = 3, K = 1, L = 1$ with the rank-1 orthogonal projection $P = \frac{1}{3} \mathbf{1}_3 \mathbf{1}_3^T$ onto the DC column of `transferMatrix` and $Y = [6, 6, 6]^T$, `printedSigmaSqUpdate` evaluates to $-105/2 < 0$, whereas the residual-projection formula `sigmaSqUpdate` evaluates to $0$.
  - `sigmaSqUpdate_nonneg` and `repaired_sigmaSqUpdate_eq_frobenius`: prove that for any orthogonal projection $P$ ($P^T = P$, $P^2 = P$) and $K < N, 0 < L$,
    $$\left(\sigma^2\right)^{\text{new}} = \frac{1}{N - K} \operatorname{tr}\left((I_N - P) S_y\right) = \frac{1}{(N - K) L} \|(I_N - P) Y\|_F^2 \ge 0.$$

---

### 4. Inverted Ratio Label on Horizontal Axis of Figure 6 (Section 4.2, `main.tex` line 536 / `figures/wsc_hist.pdf`)

- **Source statement (`arXiv:2503.21443v1`, Section 4.2, Eq. (33) and Figure 6, lines 528 & 536)**:
  Definition 4 and Eq. (33) define $c_{(\mathcal{X}, \mathcal{Y}, i)} := f_i(\mathcal{Y}) / f_i(\mathcal{X})$ for $\mathcal{X} \subset \mathcal{Y} \subset \Omega$ and $i \in \Omega \setminus \mathcal{Y}$, and the caption of Figure 6 reports values up to $\approx 2.52$ with $1.2\%$ exceeding $1$. The horizontal axis label rendered inside `figures/wsc_hist.pdf` prints the reciprocal $f_i(\mathcal{X}) / f_i(\mathcal{Y})$.
- **Lean verification (`Papers.arxiv_2503_21443.ApplicationErrata`)**:
  - `erratum_wscHist_axis_ratio_counterexample`: on the concrete $N = 4, M = 1$ SBL instance (`nonSubmodA`, `nonSubmodSigma`, `nonSubmodAlpha`) with $\mathcal{X} = \{0\} \subset \mathcal{Y} = \{0, 1\}$ and $i = 2$, $f_2(\mathcal{Y}) / f_2(\mathcal{X}) = 689 / 665 > 1$ whereas $f_2(\mathcal{X}) / f_2(\mathcal{Y}) = 665 / 689 < 1$.

---

### 5. Indexing and Notation Conventions (Sections 2.1–2.4)

- **Zero-based indexing of frequencies and frames (`Model.lean` & `GreedySubmodularity.lean`)**:
  - Time frames are indexed over `Fin N` (`0` to `N - 1`) rather than $1, \ldots, N$, and harmonic frequencies are indexed over `Fin M` (`0` to `M - 1`) with `freqGrid M Δf m = ((m : ℝ) + 1) * Δf`.
  - The $2M + 1$ columns of `transferMatrix` and rows of $X$ are indexed over `Fin (2 * M + 1)` (`0` for the DC component, `cosColIdx M m` for cosine components, and `sinColIdx M m` for sine components). In Eq. (5) (`main.tex` line 258), the inner product is written $\prod_{m=0}^{2M+1}$, which has $2M+2$ indices if 0-based; the formalization uses the exact $2M+1$ rows matching $\gamma \in \mathbb{R}^{2M+1}$.
  - In Sections 2.3–2.4, the subset projection $P_J$ is represented as the $N \times N$ diagonal projection matrix `projMatrix J` (`1` on $i \in J$, `0` otherwise), and the trace-reduction objective `sblObjective` is paired with `Optimization.weakSubmodularityConstant` from `PaperLib`.

## Source & Attribution

- **Title**: *Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI*
- **Author(s)**: Felix Terhag, Philipp Knechtges, Achim Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone
- **Copyright**: Copyright © 2025 Felix Terhag, Philipp Knechtges, Achim Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21443 (`arXiv:2503.21443v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, matrix-calculus identities, Bayesian posterior and marginalization theorems, EM/MacKay hyperparameter fixed-point theorems, Sherman–Morrison marginal gain positivity, weak submodularity of the trace-reduction objective, the $(1 - e^{-1/c_f})$ greedy approximation guarantee, frequency pruning invariance, and non-submodularity witnesses in Sections 2–4 of `arXiv:2503.21443v1` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external pillars.

Empirical clinical evaluations on real-time cardiac MRI scans from two univentricular-heart patients and jackknife resampling plots (Section 4, Figures 1–7, and Appendix A) are empirical data studies and lie outside deductive formalization, though the theoretical non-submodularity claim illustrated by Figure 6 is proved on an explicit $N = 4, M = 1$ trigonometric transfer matrix.

## Module Overview & Source Correspondence

| Source Section / Item (`arXiv:2503.21443v1`) | Lean Module | Key Declarations (`Papers.arxiv_2503_21443`) |
|:--- |:--- |:--- |
| Section 2.1 (Eq. (1)): Time/frequency grids and Fourier transfer matrix $A = [\mathbf{1}_N, \operatorname{Re}(B), \operatorname{Im}(B)]$ | `Papers/arxiv-2503.21443/Model.lean` | `timeGrid`, `freqGrid`, `transferMatrix`, `complex_exp_eq_transferMatrix`, `transferMatrix_row_ne_zero` |
| Section 2.2 (Eqs. (2)–(3)): Shared frequency prior $\Gamma = \operatorname{diag}(\gamma)$ and Gaussian likelihood $p(Y \mid X, \sigma^2)$ | `Papers/arxiv-2503.21443/Model.lean` | `priorVec`, `priorCov`, `posDef_priorCov`, `det_priorCov_eq`, `sblLikelihood`, `sblLikelihood_eq_frobenius`, `sblPrior`, `sblPrior_eq_prod` |
| Section 2.2 (Eqs. (4)–(9)): Posterior $(\mu_x, \Sigma_x)$, Woodbury identity, marginal likelihood, and derivatives of $\mathcal{L}(\alpha, \sigma^2)$ | `Papers/arxiv-2503.21443/BayesianEM.lean` | `dataCov`, `postCov`, `postCov_eq_woodbury`, `postMean`, `sblPosterior`, `sblMarginalLikelihood`, `sblLikelihood_mul_sblPrior_eq`, `integral_sblLikelihood_mul_sblPrior`, `logMarginalCost`, `hasDerivAt_logMarginalCost_succ` |
| Section 2.2 (Eqs. (10)–(13), Algorithm 1): MacKay & EM $\alpha_m$ updates, noise variance update $\sigma^2$, and EM iteration | `Papers/arxiv-2503.21443/BayesianEM.lean` | `mackayAlphaUpdate`, `emAlphaUpdate`, `mackayAlphaUpdate_eq_self_iff_deriv_eq_zero`, `emAlphaUpdate_eq_self_iff_deriv_eq_zero`, `sigmaSqUpdate`, `sigmaSqUpdate_nonneg`, `SBLPriorState`, `sblEMStep` |
| Section 2.3 (Eqs. (14)–(17), (25)–(26), Algorithm 2): Subset posterior, predictive covariance, spread measures ($\operatorname{tr}$, $\det^{1/N}$, $\lambda_1$), and greedy selection | `Papers/arxiv-2503.21443/GreedySubmodularity.lean` | `projMatrix`, `subsetPostCov`, `subsetPostMean`, `predPostCov`, `predPostMean`, `traceSpread`, `detSpread`, `detSpread_eq_prod_eigenvalues`, `maxEigSpread`, `IsOptimalLabelSet`, `greedyLabelSet` |
| Section 2.4 (Eqs. (18)–(24), Lemma 5, Main Theorem): Trace-reduction objective $f(J)$, Sherman–Morrison gain $f_i(J) > 0$, weak submodularity, and $(1 - e^{-1/c_f})$ greedy bound | `Papers/arxiv-2503.21443/GreedySubmodularity.lean` (with `PaperLib/Optimization/SubmodularityRatio/WeakSubmodularity.lean`) | `sblObjective`, `marginalReturn_sblObjective_eq_sm`, `marginalReturn_sblObjective_pos`, `sblObjective_monotone`, `sblObjective_isWeaklySubmodular`, `weakSubmodularityConstant_sblObjective_le`, `greedyLabelSet_approx`, `greedyLabelSet_approx_of_isOptimalLabelSet` |
| Section 3: Threshold pruning $\epsilon_{\text{thresh}} = 0.01 \max_{m > 0} \alpha_m$ and zero-variance column invariance | `Papers/arxiv-2503.21443/ApplicationErrata.lean` | `pruningThreshold`, `activeFreqSet`, `prunedAlpha`, `postMean_rows_eq_zero_of_alpha_eq_zero`, `dataCov_prunedAlpha_eq_sum_active` |
| Section 4 (Fig. 6): Concrete non-submodularity witness ($c_f > 1$) and formalization notes verification | `Papers/arxiv-2503.21443/ApplicationErrata.lean` | `nonSubmodA`, `marginalReturn_nonSubmod_singleton`, `marginalReturn_nonSubmod_pair`, `not_isSubmodular_nonSubmodObjective`, `one_lt_weakSubmodularityConstant_nonSubmod`, `erratum_*` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_21443'
lake exe axioms --module 'Papers.arxiv_2503_21443'
```
