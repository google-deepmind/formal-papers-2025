# Almost Unbiased Liu Type Estimator in Bell Regression Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Caner Tanış, Yasin Asar
- **Title**: *Almost Unbiased Liu Type Estimator in Bell Regression Model: Theory, Simulation and Application*
- **Source**: `arXiv:2505.20946v2` (`main.tex`)

## Scope

This Lean 4 formalization covers the mathematical theory in **Sections 1–3** of `arXiv:2505.20946v2` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external megatheorems:

- **Section 1 & Section 2 (`BellModel.lean`, `Estimators.lean`)**: Dobiński's identity, the Bell probability mass function (`PMF ℕ`), mean and variance formulas in terms of $\theta$ and $\mu = \theta e^{\theta}$ (`Real.lambertW`), overdispersion ($\mathrm{Var}(Y) > \mathbb{E}[Y]$ for $\mu > 0$), Bell regression log-likelihood, score vector, Fisher information matrix $V = X^\top W X$, IRLS / Fisher scoring iteration, MLE asymptotics, and the construction, bias, covariance, matrix MSE (MMSE), and scalar MSE spectral decompositions of the Bell Liu-type estimator (LTE), Almost Unbiased Liu-Type Estimator (AULTE), and Modified Almost Unbiased Liu-Type Estimator (MAULTE).
- **Section 3 & Subsection 3.1 (`Comparisons.lean`)**: Exact spectral differences and repaired strict superiority theorems for squared bias (`\ref{sb:LTE:AULTE}`, `\ref{sb:LTE:MAULTE}`, `\ref{sb:AULTE:MAULTE}`), scalar variance superiority of AULTE over LTE (`\ref{var:LTE:AULTE}`), the Trenkler–Toutenburg (1990) positive-definite MMSE dominance criterion (`\ref{lemma: 3.1}`), necessary and sufficient MMSE dominance theorems (`\ref{MMSE:LTE:AULTE}`, `\ref{MMSE:LTE:MAULTE}`, `\ref{mmse:AULTE:MAULTE}`), the partial derivative $\partial \mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})/\partial d$, exact stationarity of the componentwise minimizers $d_j$, the median estimator $d_{\mathrm{opt}}$ (`\ref{dopt}`), and the empirical LTE biasing parameter $d_{\mathrm{LTE}}$ (Eq. (38)).
- **Non-Vacuity & Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**: Concrete non-degenerate Bell regression models (`BellSpectralSetup`), joint intended-domain non-vacuity witnesses, and compiling counterexamples for five Section 3 theorem statements in `arXiv:2505.20946v2` where edge-case non-degeneracy conditions ($k + d \ne 0$, $d \ne \lambda_j$, $\beta \ne 0$) or root signs/intervals were misstated; the corresponding sharp amended statements are proved in `Comparisons.lean`.

Sections 4 and 5 of `arXiv:2505.20946v2` report Monte Carlo simulation tables and empirical real-data regressions and are outside the scope of formal proof, except for the closed-form biasing parameter formulas Eq. (`\ref{dopt}`) and Eq. (38).

## Section-to-Module Mapping

| Source Section (`arXiv:2505.20946v2`) | Lean 4 Module | Key Declarations |
| --- | --- | --- |
| Sec. 1–2, Eqs. (1)–(8) (Bell PMF, moments, Lambert $W$, overdispersion, IRLS MLE, spectral setup) | `Papers/arxiv_2505_20946/BellModel.lean` | `dobinski_bell_eq`, `bellPMF`, `bellMeanOfMu`, `bellVarianceOfMu`, `bellMeanOfMu_lt_bellVarianceOfMu`, `fisherScoringStep`, `bellMleEstimate`, `BellSpectralSetup`, `BellSpectralSetup.mseMle_eq_sum` |
| Subsec. 2.1, Eqs. (9)–(15) (Bell LTE, bias, covariance, MMSE, MSE) | `Papers/arxiv_2505_20946/Estimators.lean` | `vDMinus`, `vKPlus`, `lteMatrix`, `lteEstimate`, `lteCov`, `lteBias`, `lteMmse`, `lteMse_eq_sum` |
| Subsec. 2.2, Def. 2.1, Eqs. (16)–(22) (Bell AULTE, bias, covariance, MMSE, MSE) | `Papers/arxiv_2505_20946/Estimators.lean` | `almostUnbiasedEstimator`, `aulteMatrix`, `aulteEstimate`, `aulteEstimate_eq_almostUnbiased`, `aulteCov`, `aulteBias`, `aulteMmse`, `aulteMse_eq_sum` |
| Subsec. 2.3, Eqs. (23)–(29) (Bell MAULTE, bias, covariance, MMSE, MSE) | `Papers/arxiv_2505_20946/Estimators.lean` | `maulteMatrix`, `maulteMatrix_eq_poly`, `maulteEstimate`, `maulteBiasAuxMatrix`, `maulteBias`, `maulteCov`, `maulteMmse`, `maulteMse_eq_sum` |
| Sec. 3, Thms. 3.1–3.4, Eqs. (30)–(34) (squared bias and scalar variance comparisons) | `Papers/arxiv_2505_20946/Comparisons.lean` | `squaredBias_lte_sub_aulte_eq`, `squaredBias_aulte_lt_lte`, `lteMaulteBiasPoly`, `squaredBias_maulte_lt_lte`, `aulteMaulteBiasPoly`, `squaredBias_maulte_lt_aulte`, `variance_lte_sub_aulte_eq`, `variance_aulte_lt_lte` |
| Sec. 3, Lemma 3.1 & Thms. 3.5–3.7 (Trenkler–Toutenburg lemma and MMSE dominance) | `Papers/arxiv_2505_20946/Comparisons.lean` | `posDef_sub_vecMulVec_iff`, `mmse_lte_sub_aulte_posDef_iff`, `mmse_lte_sub_maulte_posDef_iff`, `mmse_aulte_sub_maulte_posDef_iff` |
| Subsec. 3.1 & Sec. 4, Eq. (37) (`\ref{dopt}`) & Eq. (38) (optimal biasing parameter) | `Papers/arxiv_2505_20946/Comparisons.lean` | `hasDerivAt_aulteMse`, `aulteOptimalDComponent`, `aulteOptimalDComponent_stationary`, `sampleMedian`, `aulteOptimalD`, `lteRecommendedD` |
| Sec. 3 non-vacuity and formalization notes counterexamples | `Papers/arxiv_2505_20946/Errata.lean` | `nonDegenerateBellSetup2`, `exists_joint_nonvacuous_aulte_lt_lte`, `counterexample_sb_LTE_AULTE`, `counterexample_sb_LTE_MAULTE`, `counterexample_sb_AULTE_MAULTE`, `counterexample_MMSE_LTE_MAULTE_root_sign`, `counterexample_MMSE_LTE_MAULTE_singular`, `counterexample_MMSE_LTE_MAULTE_mid_zero`, `counterexample_mmse_AULTE_MAULTE` |

## Formalization Notes

The following discrepancies occur in the compiled statements of five comparison theorems in Section 3 of `main.tex` (`arXiv:2505.20946v2`). Each item is accompanied by a compiling counterexample on a concrete non-degenerate `BellSpectralSetup` model in `Papers/arxiv_2505_20946/Errata.lean` and a sharp amended theorem in `Papers/arxiv_2505_20946/Comparisons.lean`.

---

### 1. Omitted non-degeneracy conditions $k + d \ne 0$ and $\beta \ne 0$ in `Theorem \ref{sb:LTE:AULTE}`

- **Source location**: `main.tex`, Section 3, `Theorem \ref{sb:LTE:AULTE}` (lines 518–546, Eq. (30)).
- **Note**: The theorem states that if $(\lambda_j - d)(\lambda_j + d + 2k) > 0$ for all $j = 1, \dots, p$, then $\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 - \|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 > 0$. However, Eq. (30) gives
  $$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 - \|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 = (k + d)^2 \sum_{j=1}^p \alpha_j^2 \frac{(\lambda_j - d)(\lambda_j + d + 2k)}{(\lambda_j + k)^4}.$$
  When $d = -k$ (or $\beta = 0$), the condition $(\lambda_j - d)(\lambda_j + d + 2k) = (\lambda_j + k)^2 > 0$ holds for every $j$, yet the squared-bias difference equals $0$ rather than being strictly positive.
- **Counterexample and formalization**: `counterexample_sb_LTE_AULTE` in `Papers/arxiv_2505_20946/Errata.lean` instantiates `nonDegenerateBellSetup2` ($\lambda = (4, 1)$, $\beta = (2, 1) \ne 0$) with $k = 1, d = -1$. The repaired strict inequality `squaredBias_aulte_lt_lte` in `Papers/arxiv_2505_20946/Comparisons.lean` includes $k + d \ne 0$ and $\beta \ne 0$ (and `squaredBias_aulte_le_lte` gives the non-strict bound without those extra conditions).

---

### 2. Sign inversion in root intervals of `Theorem \ref{sb:LTE:MAULTE}`

- **Source location**: `main.tex`, Section 3, `Theorem \ref{sb:LTE:MAULTE}` (lines 548–577, Eqs. (31)–(32)).
- **Note**: In Eq. (31), the squared-bias difference is
  $$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 - \|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 = \sum_{j=1}^p \frac{(k + d)^2 \alpha_j^2 f_j(d)}{(\lambda_j + k)^6},$$
  where $f_j(d) = (\lambda_j - d)(k + d)(d - (2\lambda_j + k))(d + \lambda_j + 2k)$. Because the leading coefficient of $f_j(d)$ in $d^4$ is $-1$ (from $(\lambda_j - d)$), $f_j(d)$ is strictly *negative* on the three intervals stated in the theorem ($d > 2\lambda_j + k$, $-k < d < \lambda_j$, and $d < -\lambda_j - 2k$), where MAULTE therefore has strictly *larger* squared bias than LTE whenever $\beta \ne 0$. Positivity $f_j(d) > 0$ holds instead on $(-\lambda_j - 2k, -k) \cup (\lambda_j, 2\lambda_j + k)$.
- **Counterexample and formalization**: `counterexample_sb_LTE_MAULTE` in `Papers/arxiv_2505_20946/Errata.lean` exhibits $k = 1, d = 0 \in (-k, \lambda_j)$ on `nonDegenerateBellSetup2` where $\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 - \|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 < 0$. The amended theorem `squaredBias_maulte_lt_lte` in `Papers/arxiv_2505_20946/Comparisons.lean` uses $(-\lambda_j - 2k, -k) \cup (\lambda_j, 2\lambda_j + k)$ and $\beta \ne 0$.

---

### 3. Missing square in $\sqrt{2(\lambda_j + k)}$ and sign inversion in `Theorem \ref{sb:AULTE:MAULTE}`

- **Source location**: `main.tex`, Section 3, `Theorem \ref{sb:AULTE:MAULTE}` (lines 579–607, Eqs. (33)–(34)).
- **Note**: The quadratic factor of $g_j(d)$ in Eq. (34) is $(d - \lambda_j)^2 - 2(\lambda_j + k)^2$, whose roots are $\lambda_j \pm \sqrt{2}(\lambda_j + k)$ rather than $\lambda_j \pm \sqrt{2(\lambda_j + k)}$. Moreover, because the leading term of $g_j(d)$ in $d^4$ is $-d^4$, $g_j(d)$ is strictly *negative* on the intervals stated in the theorem ($d > \lambda_j + \sqrt{2(\lambda_j + k)}$, $\lambda_j - \sqrt{2(\lambda_j + k)} < d < \lambda_j$, and $d < -\lambda_j - 2k$), where MAULTE has strictly *larger* squared bias than AULTE. Positivity $g_j(d) > 0$ holds on $(-\lambda_j - 2k, \lambda_j - \sqrt{2}(\lambda_j + k)) \cup (\lambda_j, \lambda_j + \sqrt{2}(\lambda_j + k))$.
- **Counterexample and formalization**: `counterexample_sb_AULTE_MAULTE` in `Papers/arxiv_2505_20946/Errata.lean` takes $k = 1, d = 9/10$ on `nonDegenerateBellSetup2` (lying inside both $\lambda_j - \sqrt{2(\lambda_j + k)} < d < \lambda_j$ and $\lambda_j - \sqrt{2}(\lambda_j + k) < d < \lambda_j$) and proves $\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 - \|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 < 0$. The amended theorem `squaredBias_maulte_lt_aulte` in `Papers/arxiv_2505_20946/Comparisons.lean` uses the corrected intervals and $\beta \ne 0$.

---

### 4. Root sign discrepancy and omitted $d \ne \lambda_j$, $k + d \ne 0$ conditions in `Theorem \ref{MMSE:LTE:MAULTE}`

- **Source location**: `main.tex`, Section 3, `Theorem \ref{MMSE:LTE:MAULTE}` (lines 695–727).
- **Note**: The $j$-th diagonal eigenvalue of $S_2 = \mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}) - \mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}})$ is
  $$\frac{(\lambda_j - d)^2 (k + d)^2 \bigl(2(\lambda_j + k)^2 - (d + k)^2\bigr)}{\lambda_j (\lambda_j + k)^6}.$$
  First, the roots of $2(\lambda_j + k)^2 - (d + k)^2$ are $-k \pm \sqrt{2}(\lambda_j + k)$ rather than $k \pm \sqrt{2}(\lambda_j + k)$. Second, even inside $(-k - \sqrt{2}(\lambda_j + k), -k + \sqrt{2}(\lambda_j + k))$, the factor $(\lambda_j - d)^2 (k + d)^2$ vanishes at $d = \lambda_j$ and at $d = -k$, making $S_2$ singular (hence not positive definite).
- **Counterexample and formalization**: `counterexample_MMSE_LTE_MAULTE_root_sign` ($\lambda_0 = 1/10, k = 10, d = 10$), `counterexample_MMSE_LTE_MAULTE_singular` ($k = 1, d = \lambda_1 = 1$), and `counterexample_MMSE_LTE_MAULTE_mid_zero` ($k = 1, d = -k = -1$) in `Papers/arxiv_2505_20946/Errata.lean` prove `¬ (covDiffLteMaulte S.V k d).PosDef` in each case. The amended theorem `mmse_lte_sub_maulte_posDef_iff` in `Papers/arxiv_2505_20946/Comparisons.lean` states the equivalence under $-k - \sqrt{2}(\lambda_j + k) < d < -k + \sqrt{2}(\lambda_j + k)$, $d \ne \lambda_j$, and $k + d \ne 0$.

---

### 5. Omitted $d \ne \lambda_j$ condition in `Theorem \ref{mmse:AULTE:MAULTE}`

- **Source location**: `main.tex`, Section 3, `Theorem \ref{mmse:AULTE:MAULTE}` (lines 729–756).
- **Note**: The $j$-th diagonal eigenvalue of $S_3 = \mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}}) - \mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}})$ is
  $$\frac{(\lambda_j - d)^2 (\lambda_j + 2k + d)^2 (k + d)(2\lambda_j + k - d)}{\lambda_j (\lambda_j + k)^6}.$$
  When $d = \lambda_j$ for some index $j$, the inequality $(k + d)(2\lambda_i + k - d) > 0$ holds for every $i = 1, \dots, p$ (since $\lambda_j + k > 0$ and $2\lambda_i + k - \lambda_j > 0$ whenever $2\lambda_i + k > \lambda_j$), yet the $j$-th eigenvalue of $S_3$ vanishes so $S_3 \succ 0$ fails.
- **Counterexample and formalization**: `counterexample_mmse_AULTE_MAULTE` in `Papers/arxiv_2505_20946/Errata.lean` takes $k = 1, d = \lambda_1 = 1$ on `nonDegenerateBellSetup2` ($\lambda = (4, 1)$) and proves `¬ (covDiffAulteMaulte S.V 1 1).PosDef`. The amended theorem `mmse_aulte_sub_maulte_posDef_iff` in `Papers/arxiv_2505_20946/Comparisons.lean` includes $d \ne \lambda_j$ for all $j$.

## Source & Attribution

- **Title**: *Almost Unbiased Liu Type Estimator in Bell Regression Model: Theory, Simulation and Application*
- **Authors**: Caner Tanış, Yasin Asar
- **Copyright**: Copyright © 2025 Caner Tanış and Yasin Asar, retained under the license.
- **Source URL**: https://arxiv.org/abs/2505.20946 (`arXiv:2505.20946v2`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2505_20946/` and `Papers/arxiv_2505_20946.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:2505.20946v2`.
- **Non-Endorsement Notice**: No endorsement of this formalization by Caner Tanış, Yasin Asar, or arXiv is implied.
