# IAPO Estimators in the Exponentiated Fréchet Case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavlina K. Jordanova and Evelina Veleva, *"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`).

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Pavlina K. Jordanova and Evelina Veleva, *"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`, compiled source `AMEE2025ArXiv.tex`).

### 1. Algebraic Cancellation in the Left-Fence Cutoff Condition (Section 2, lines 87–91)

#### Source location (`arXiv:2506.12743v1`)
`AMEE2025ArXiv.tex`, Section 2, lines 87–91 (preceding equation `(\ref{paL})` and referenced in Theorem 1(i), line 110).

#### Discrepancy description
For $X \in \mathrm{Exp\text{-}Fr}(\alpha, \lambda; 0, 1)$ with $\alpha > 0$, $\lambda > 0$, and $p \in (0, 0.5]$, Lemma 1(i) (`\label{EFaLF}`, line 75) gives the theoretical asymmetric left $p$-fence
$$
L^A(X, p) = \frac{2 - p}{p}\left\{-\log\left[1 - (1 - p)^{1/\alpha}\right]\right\}^{-1/\lambda}
  - 2\frac{1 - p}{p}\left[-\log\left(1 - 2^{-1/\alpha}\right)\right]^{-1/\lambda}.
$$
In lines 87–90, the condition $L^A(X, p) \ge 0$ is rewritten as
$$
\frac{2 - p}{2 p (1 - p)}\left\{-\log\left[1 - (1 - p)^{1/\alpha}\right]\right\}^{-1/\lambda}
  \ge \left[-\log\left(1 - 2^{-1/\alpha}\right)\right]^{-1/\lambda}
\iff \left(\frac{2 p (1 - p)}{2 - p}\right)^{\lambda}\log\left[1 - (1 - p)^{1/\alpha}\right]
  \ge \log\left(1 - 2^{-1/\alpha}\right),
$$
and $p_0 \in (0, 0.5]$ is defined in lines 90–91 as the solution of
$$
\left(\frac{2 p (1 - p)}{2 - p}\right)^{\lambda}\log\left[1 - (1 - p)^{1/\alpha}\right]
  = \log\left[1 - 2^{-1/\alpha}\right].
$$

Because both terms of `(\ref{EFaLF})` carry a common denominator $p > 0$, dividing by $2(1 - p)/p > 0$ cancels $1/p$ from both sides and yields the coefficient $\frac{2 - p}{2(1 - p)}$ rather than $\frac{2 - p}{2 p (1 - p)}$. Retaining the uncancelled factor $p$ alters both the sign characterization of $L^A(X, p)$ and the solvability of the cutoff equation on $(0, 0.5]$: for instance, when $\alpha = 1$ and $\lambda = 1$ (standard unit-scale Fréchet distribution, satisfying $\alpha > 0$, $\lambda > 0$, $\mu = 0$, $\sigma = 1 > 0$),
1. at $p = 1/4 \in (0, 1/2]$, $L^A(X, 1/4) = -\frac{5}{2 \log 2} < 0$ and $p_{A,L,1/4}(X) = 0$, whereas the uncancelled inequality holds strictly since $\frac{2(1/4)(3/4)}{7/4}\log(1/4) = -\frac{3}{7}\log 2 > -\log 2 = \log(1 - 2^{-1})$; and
2. for every $p \in (0, 1/2]$, $\frac{2 p (1 - p)}{2 - p}\log p > -\log 2$, so the uncancelled cutoff equation has no root $p_0 \in (0, 1/2]$.

#### Formal counterexamples in Lean 4
Both counterexamples are proved on the canonical Borel probability measure `Papers.arxiv_2506_12743.expFrechetMeasure 1 1 0 1` in `Papers/arxiv_2506_12743/ExponentiatedFrechet.lean`:
* `Papers.arxiv_2506_12743.asymLeftFence_expFrechetMeasure_one_one_one_fourth_neg`: proves that on `expFrechetMeasure 1 1 0 1` at $p = 1/4 \in (0, 1/2]$, `asymLeftFence (expFrechetMeasure 1 1 0 1) (1 / 4) < 0` and `asymLeftOutsideProb (expFrechetMeasure 1 1 0 1) (1 / 4) = 0`, while the uncancelled logarithmic inequality holds strictly.
* `Papers.arxiv_2506_12743.not_exists_uncancelled_left_cutoff_one_one`: proves that for $\alpha = 1, \lambda = 1$, no $p \in (0, 1/2]$ satisfies the uncancelled cutoff equation.

#### Amended statement in Lean 4
With the cancelled ratio $\frac{2(1 - p)}{2 - p}$, the equivalence and unique cutoff root hold for all $\alpha > 0$ and $\lambda > 0$ (`Papers/arxiv_2506_12743/ExponentiatedFrechet.lean`):
* `Papers.arxiv_2506_12743.asymLeftFence_expFrechetMeasure_zero_one_nonneg_iff`: proves for all $\alpha > 0$, $\lambda > 0$, and $p \in (0, 1/2]$ that
  $$
  L^A(X, p) \ge 0 \iff \left(\frac{2(1 - p)}{2 - p}\right)^{\lambda}\log\left[1 - (1 - p)^{1/\alpha}\right] \ge \log\left(1 - 2^{-1/\alpha}\right).
  $$
* `Papers.arxiv_2506_12743.existsUnique_asymLeftFence_expFrechetMeasure_eq_zero`, `Papers.arxiv_2506_12743.expFrechetLeftCutoff`, and `Papers.arxiv_2506_12743.expFrechetLeftCutoff_log_eq`: establish existence and uniqueness of the interior root $p_0 = \mathrm{expFrechetLeftCutoff}(\alpha, \lambda) \in (0, 1/2)$ solving
  $$
  \left(\frac{2(1 - p_0)}{2 - p_0}\right)^{\lambda}\log\left[1 - (1 - p_0)^{1/\alpha}\right] = \log\left(1 - 2^{-1/\alpha}\right).
  $$
* `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_eq_zero`, `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_of_gt_cutoff`, and `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_eq`: prove Theorem 1(i) for general location–scale parameters $(\alpha, \lambda; \mu, \sigma)$, showing that $p_{A,L,p}(X) = 0$ on $(0, p_0]$ and equals formula `(\ref{paL})` on $(p_0, 1/2]$.

## Source & Attribution

* **Title**: IAPO estimators in Exponentiated Fréchet case
* **Authors**: Pavlina K. Jordanova and Evelina Veleva
* **Copyright**: Copyright © 2025 Pavlina K. Jordanova and Evelina Veleva (retained under the source license).
* **Source**: [https://arxiv.org/abs/2506.12743](https://arxiv.org/abs/2506.12743) (`arXiv:2506.12743v1`, posted 2025-06-15).
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and "as-available", without warranties of any kind.
* **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2506_12743.lean` and `Papers/arxiv_2506_12743/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted and translated into Lean 4 from `arXiv:2506.12743v1` (including the algebraic correction to the left-fence cutoff equation noted in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

* **Scope**: Every analytical definition, formula, lemma, theorem, estimator equation, uniqueness property, and asymptotic consistency statement across Sections 1–5 of `arXiv:2506.12743v1` is formalized on Borel probability measures on `ℝ` (`MeasureTheory.Measure ℝ`) and finite/countable observation spaces (`Fin n → ℝ` and `ℕ → ℝ`). Section 4 also discusses empirical Monte Carlo simulations (`1000` simulated paths of sample sizes `n = 30, …, 500` and R-generated confidence-interval plots in Figures 3–6, whose R code and image files are not included in the `arXiv:2506.12743v1` source archive); the mathematical results underlying Section 4 — the uninformative boundary limit as $p \to (1/2)^-$, regular variation of the right tail with index $-\alpha\lambda$, and almost-sure strong consistency of the empirical asymmetric fences, outside-value relative frequencies, IAPO shape/exponent estimators $(\hat{\alpha}_n^A, \hat{\lambda}_n^A)$, tail-index product $\hat{\alpha}_n^A \hat{\lambda}_n^A$, and extreme-quantile estimator $\hat{F}_n^\leftarrow(p)$ (specialized to the simulation grid $(p_1, p_2) = (1/5, 1/3)$ and benchmark $(\alpha, \lambda) = (0.5, 1.3)$) — are formalized in full.

## Section-to-Module Mapping

| Paper section (`arXiv:2506.12743v1`) | Lean module | Key formalized contents |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers/arxiv_2506_12743.lean` | Re-exports all five modules for `Papers.arxiv_2506_12743`. |
| Section 1 (Introduction: asymmetric $p$-fences and outside probabilities, symmetric coincidence) & Sections 2, 5 (location–scale invariance) | `Papers/arxiv_2506_12743/AsymmetricFences.lean` | `asymRightFence`, `asymLeftFence`, `asymRightOutsideProb`, `asymLeftOutsideProb`, linear and median-centered representations, median bounds, monotonicity/strict monotonicity, coincidence with `symRightFence` and `symRightOutsideProb` on symmetric continuous strictly increasing laws (instantiated on `gaussianReal 0 1`), and positive affine equivariance and invariance. |
| Section 2 (Exponentiated Fréchet distribution, Lemma 1, Theorem 1, parameter dependence) | `Papers/arxiv_2506_12743/ExponentiatedFrechet.lean` | `expFrechetPDFReal`, `expFrechetPDF`, and `expFrechetMeasure`, normalization, closed-form CDF, continuity and strict monotonicity on $(\mu, \infty)$, location–scale pushforward, $\alpha = 1$ specialization to `frechetScaleMeasure`, right-tail regular variation with index $-\alpha\lambda$, quantile function, Lemma 1, unique left-fence cutoff `expFrechetLeftCutoff` (with counterexamples and repair for lines 88–90), Theorem 1, and strict decrease of $p_{A,R,p}(X)$ in $\lambda > 0$. |
| Section 3 (Order statistics, empirical CDF, Type-1 sample quantiles) | `Papers/arxiv_2506_12743/EmpiricalQuantiles.lean` | Piecewise order-statistic representation of `empiricalCdfOfFintype`, tie-free and atomless i.i.d. evaluations $F_n(X_{i:n}) = i/n$, `empiricalQuantileTypeOne`, ceiling and R `Type = 1` integer/floor formulas, left-continuity, measurability, affine equivariance, and localized Kolmogorov–Smirnov quantile and survival convergence bridges. |
| Section 3 (Empirical asymmetric fences, outside frequencies, IAPO-NM and IAPO estimators) | `Papers/arxiv_2506_12743/IapoEstimators.lean` | `empiricalAsymRightFence`, `empiricalAsymLeftFence`, `empiricalAsymRightOutsideCount`, `empiricalAsymRightOutsideFreq`, distribution-general Glivenko–Cantelli consistency, `IsIapoNmSolution`, `IsIapoSolution`, logarithmic decoupling into `\label{EqIAPOlambda}` and `\label{EqIAPOalpha}`, strict monotonicity of `iapoKernelRatio`, global uniqueness `IsIapoSolution.unique`, totalized estimators `iapoLambda`, `iapoAlpha`, `iapoTailIndex`, and `iapoQuantile`, affine invariance/equivariance, and deterministic filter consistency. |
| Sections 3–5 (Population Fisher identities, boundary behavior, strong consistency, simulation benchmark) | `Papers/arxiv_2506_12743/IapoConsistency.lean` | Almost-sure order-statistic CDF evaluation in the Exponentiated Fréchet model, population outside-probability characterization of `IsIapoNmSolution`, Fisher consistency and $p$-choice independence of the population IAPO equations, level-swap symmetry, uninformative $p \to (1/2)^-$ limit, almost-sure strong consistency (`ae_tendsto_iapoEstimators_expFrechetMeasure` and `ae_tendsto_iapoEstimators_infinitePi_expFrechetMeasure`), simulation-grid specialization `(1 / 5, 1 / 3)`, and joint benchmark witness at $(\alpha, \lambda) = (1/2, 13/10)$. |
