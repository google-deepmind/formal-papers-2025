# On the supremum and its location of the standardized uniform empirical process (`arXiv:2512.17674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical process* (`arXiv:2512.17674v1`).

## Formalization Notes

Statement discrepancy noted during the Lean 4 formalization of Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical process* (`arXiv:2512.17674v1`, compiled source `MaximizerStandardizedEmpiricalProcess.tex`).

### 1. Transposed empirical quantile notation in Remark 1 (`MaximizerStandardizedEmpiricalProcess.tex`, line 253)

* **Location in `arXiv:2512.17674v1`**: Section 1, Remark 1 (`MaximizerStandardizedEmpiricalProcess.tex`, line 253).
* **Printed statement**: To deduce $\frac{r}{n} \xrightarrow{\mathcal{D}} Z$ from $\tau_n = X_{r:n} \xrightarrow{\mathcal{D}} Z$ and uniform convergence of the empirical quantile function $F_n^{-1}$ on $(0, 1)$, the intermediate relation is written as
  $$\frac{r}{n} = F_n^{-1}(X_{r:n}).$$
* **Analysis and counterexample under standing assumptions**: Let $X_1, \dots, X_n$ ($n \ge 1$) be independent $\mathrm{Uniform}(0, 1)$ random variables and $F_n^{-1}(u) = \inf \{t \in \mathbb{R} : F_n(t) \ge u\}$ the empirical quantile function. For every $u \in (0, 1]$, $F_n^{-1}(u)$ belongs to the sample set $\{X_1, \dots, X_n\}$ (`Papers.arxiv_2512_17674.exists_eq_genInvCdf_empiricalCdfOfFintype`), whereas $\frac{r}{n}$ takes values in the deterministic grid $\{\frac{1}{n}, \dots, 1\}$. Since continuous $\mathrm{Uniform}(0, 1)$ coordinates miss $\{\frac{1}{n}, \dots, 1\}$ almost surely, the literal relation $\frac{r}{n} = F_n^{-1}(X_{r:n})$ holds with probability $0$ for every $n \ge 1$:
  * `Papers.arxiv_2512_17674.ae_maxOrderRatio_ne_genInvCdf_orderStatistic` and `Papers.arxiv_2512_17674.probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero` prove $\mathbb{P}\!\left(\frac{r}{n} = F_n^{-1}(X_{r:n})\right) = 0$ for every $n \ge 1$ and any mutually independent $\mathrm{Uniform}(0, 1)$ sample under standard Lean axioms.
  * `Papers.arxiv_2512_17674.unifPi_two_maxOrderRatio_eq_genInvCdf_eq_zero` specializes this on the concrete product space $\mathrm{Uniform}(0, 1)^{\otimes 2}$ ($n = 2$).
* **Formalization**: The roles of $F_n$ and $F_n^{-1}$ in the intermediate identity are transposed:
  * Deterministically for all $n \ge 1$ and samples in $(0, 1)^n$, $X_{r:n} = F_n^{-1}\!\left(\frac{r}{n}\right)$ (`Papers.arxiv_2512_17674.genInvCdf_empiricalCdfOfFintype_maxOrderRatio`).
  * Almost surely for independent $\mathrm{Uniform}(0, 1)$ observations, $\frac{r}{n} = F_n(X_{r:n})$ (`Papers.arxiv_2512_17674.ae_empiricalCdfOfFintype_maxLoc_eq_maxOrderRatio`).
  Using $X_{r:n} = F_n^{-1}\!\left(\frac{r}{n}\right)$ together with the uniform bound $\sup_{u \in (0, 1]} \lvert F_n^{-1}(u) - u \rvert \le d_{\mathrm{KS}}(\hat{\mu}_n, \mathrm{Uniform}(0, 1))$ (`Papers.arxiv_2512_17674.abs_genInvCdf_empiricalCdfOfFintype_sub_le`) and Glivenko–Cantelli yields $\lvert \frac{r}{n} - \tau_n \rvert \xrightarrow{\mathbb{P}} 0$ (`Papers.arxiv_2512_17674.tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge`) and the stated conclusion $\frac{r}{n} \xrightarrow{\mathcal{D}} Z$ (`Papers.arxiv_2512_17674.tendstoInDistribution_stdUniformMaxOrderRatio`) without any additional hypothesis.

### 2. Discontinuity of the joint Skorokhod functional $L = (a \circ |\cdot|, M \circ |\cdot|)$ on $C[0, 1]$ (`MaximizerStandardizedEmpiricalProcess.tex`, line 234)

* **Location in `arXiv:2512.17674v1`**: Section 1 (`MaximizerStandardizedEmpiricalProcess.tex`, line 234).
* **Printed statement**: $L := (a, M)$ is claimed to be "continuous on $C[0, 1]$".
* **Counterexamples under standing definitions**: When $|\gamma|$ attains its supremum at more than one point of $[0, 1]$, the earliest maximizer $a(|\gamma|) = \inf\{t \in [0, 1] : |\gamma(t)| = \|\gamma\|_\infty\}$ is discontinuous:
  * `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_const_one` proves $\neg\,\mathrm{ContinuousAt}(L, 1)$ at the constant path $1 \in C[0, 1]$.
  * `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_zero` proves $\neg\,\mathrm{ContinuousAt}(L, 0)$ even on the closed Brownian bridge subspace $C_0[0, 1] = \{f \in C[0, 1] : f(0) = f(1) = 0\}$ via $\gamma_n(t) = (n+1)^{-1} t(1-t) \to 0$ with $L(\gamma_n)_1 = 1/2 \neq 0 = L(0)_1$.
* **Formalization**: Restrict continuity to paths $\gamma \in C[0, 1]$ whose modulus $|\gamma|$ has a unique global maximizer (`Papers.arxiv_2512_17674.continuousAt_argmaxSupAbsFunctional_ofContinuous`), which holds $\mathbf{P}^{\mathrm{BB}}$-almost surely (`Papers.arxiv_2512_17674.ae_unique_maximizer_abs_brownianBridge`), so the Continuous Mapping Theorem step $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$ (`Papers.arxiv_2512_17674.tendstoInDistribution_unweightedMaxLoc_and_sup`) holds without additional hypotheses.

## Source & Attribution

* **Title**: *On the supremum and its location of the standardized uniform empirical process*
* **Author(s)**: Dietmar Ferger (Fakultät Mathematik, Technische Universität Dresden)
* **Copyright**: Copyright © 2025 Dietmar Ferger (retained under CC BY 4.0).
* **Source**: <https://arxiv.org/abs/2512.17674> (`arXiv:2512.17674v1`); arXiv math.PR (2025)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2512_17674.lean` and `Papers/arxiv_2512_17674/`, together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint in which definitions, statements, and proofs were translated into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

Every definition, construction, lemma, theorem, and remark of `arXiv:2512.17674v1` is formalized inside `namespace Papers.arxiv_2512_17674`:

* **Results proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  * **Section 1 (Order-statistic representation, left limits, maximizer location, uniqueness, and reflection symmetry)**:
    * Deterministic order-statistic supremum identity (Eq. (3)) on $(0, 1)^n$ without tie-freeness assumptions, together with reflection invariance under $x_i \mapsto 1 - x_i$.
    * Left-limit process $Q_n(t-)$ and left-limit convergence $\lim_{s \uparrow t} Q_n(s) = Q_n(t-)$ on $(0, 1)$.
    * Interior attainment set $\{t \in (0, 1) \mid \max\{Q_n(t), Q_n(t-)\} = V_n\}$, earliest maximizer $\tau_n$ (Eq. (4)), maximizing order-statistic index $r$ (Eq. (5)), deterministic identity $\tau_n = X_{r:n}$, Borel measurability of $r$ and $\tau_n$, almost-sure uniqueness of $r$ and $\tau_n$, and joint reflection symmetry $(\tau_n, V_n) \stackrel{\mathcal{D}}{=} (1 - \tau_n, V_n)$ (Eq. (6)).
  * **Section 1 (Unweighted empirical process contrast in $\mathcal{D}[0, 1]$)**:
    * Unweighted empirical path $u_n(t) = \sqrt{n}(F_n(t) - t)$ in Skorokhod space $\mathcal{D}[0, 1]$, supremum $W_n = \sup_{0 \le t \le 1} \lvert u_n(t) \rvert$, earliest maximizer $\sigma_n$, and joint functional $L(f) = (a(\lvert f \rvert), M(\lvert f \rvert))$ with Borel measurability, discontinuity counterexamples `not_continuousAt_argmaxSupAbsFunctional_const_one` and `not_continuousAt_argmaxSupAbsFunctional_zero` on $C[0, 1]$ / $C_0[0, 1]$ (see `## Formalization Notes`), and sharp continuity at continuous paths whose modulus has a unique maximizer.
    * Donsker's functional central limit theorem $u_n \xrightarrow{\mathcal{D}} B$ in $\mathcal{D}[0, 1]$, continuous mapping $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$, almost-sure uniqueness of $T = a(\lvert B \rvert)$, and stochastic non-independence of $(T, W)$ under standard Brownian bridge measure (established directly via local-bridge sub-Gaussian and Mills-ratio tail estimates without assuming the background joint excursion density formula cited from Ferger 2001).
  * **Section 2 & Remark 1 (Maximal inequality, boundary localization, sharpness, and quantile convergence)**:
    * Discrete finite-grid martingale-square optional-stopping inequality, half-interval bound (Eq. (10)), and Lemma 1 two-sided maximal inequality (Eq. (9)) on $[a, 1 - a]$.
    * Boundary truncation $\alpha_n = (\log \log n)^{-1}$, decomposition $V_n = \max\{Y_n, Z_n\}$, interior negligibility $a_n^{-1} Y_n \xrightarrow{\mathbb{P}} 0$ (Eq. (11)), localization inclusion (Eq. (13)), finite-sample localization bound (Eq. (14)), symmetric three-way decomposition (Eq. (16)), and sharpness at the atom $x = 0$.
    * Repaired Remark 1 quantile/CDF identities $F_n^{-1}(r / n) = X_{r:n} = \tau_n$ and $F_n(X_{r:n}) = r / n$ a.s., probability-zero disproof of the transposed relation $r / n = F_n^{-1}(X_{r:n})$ (see `## Formalization Notes`), Kolmogorov–Smirnov bound $\sup_{u \in (0, 1]} \lvert F_n^{-1}(u) - u \rvert \le d_{\mathrm{KS}}(\hat{\mu}_n, \mathrm{Uniform}(0, 1))$, almost-sure uniform convergence $F_n^{-1} \to \mathrm{id}$ on $(0, 1)$, and $\lvert r / n - \tau_n \rvert \xrightarrow{\mathbb{P}} 0$.
  * **Section 1 & Theorem 1 (Jaeschke extreme-value limit and asymptotic independence)**:
    * Section 1 recalls `jaeschke_tendstoInDistribution_empiricalSup` (Eq. (2)) and `chibisov_tendsto_probReal_empiricalSup_le` ($V_n \xrightarrow{\mathbb{P}} \infty$), Theorem 1 (Eq. (7)), the intermediate concentration steps (Eqs. (12), (15), (17)), and the Remark 1 limit $r / n \xrightarrow{\mathcal{D}} Z$ follow under standard Lean axioms from `ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit` (`PaperLib/Probability/ExtremeValue/JaeschkeLimit.lean`), formalizing D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical distribution function on subintervals*, *Ann. Statist.* **7** (1979), no. 1, 108–115, Theorem 1 (Eq. (2): $a_n V_n - b_n \xrightarrow{\mathcal{D}} \mathrm{Gumbel}(\log 2, 1)$).

## Module Inventory

| Module | Source correspondence | Main Lean declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2512_17674` | Umbrella export (`arXiv:2512.17674v1`) | Re-exports all paper modules below |
| `Papers.arxiv_2512_17674.OrderStatRepresentation` | Section 1, Eqs. (3), (4), (6) | `stdUniformOrderStatScore`, `stdUniformEmpiricalLeftLim`, `tendsto_nhdsLT_stdUniformEmpiricalProcess`, `stdUniformEmpiricalSup_eq_sup'_score`, `stdUniformEmpiricalSup_one_sub` |
| `Papers.arxiv_2512_17674.MaximizerLocation` | Section 1, Eqs. (4), (5), (6) | `stdUniformArgmaxSet`, `stdUniformMaxOrderIdx`, `stdUniformMaxLoc`, `stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx`, `ae_unique_stdUniformMaxOrderIdx`, `ae_unique_stdUniformMaxLoc`, `identDistrib_stdUniformMaxLoc_stdUniformEmpiricalSup_one_sub` |
| `Papers.arxiv_2512_17674.UnweightedComparison` | Section 1, unweighted contrast in $\mathcal{D}[0, 1]$ | `unweightedUniformEmpiricalPath`, `unweightedUniformEmpiricalSup`, `unweightedUniformMaxLoc`, `argmaxSupAbsFunctional`, `continuousAt_argmaxSupAbsFunctional_ofContinuous`, `not_continuousAt_argmaxSupAbsFunctional_const_one`, `not_continuousAt_argmaxSupAbsFunctional_zero`, `tendstoInDistribution_unweightedUniformEmpiricalPath`, `tendstoInDistribution_unweightedMaxLoc_and_sup`, `ae_unique_maximizer_abs_brownianBridge`, `not_indepFun_brownianBridge_argmaxAbs_and_norm` |
| `Papers.arxiv_2512_17674.GridMartingaleMaximal` | Section 2, Eq. (10) (discrete grid foundation) | `unifPi`, `probReal_max_grid_gt_le`, `sum_grid_step_le_log` |
| `Papers.arxiv_2512_17674.MaximalInequality` | Section 2, Lemma 1 (Eqs. (9), (10)) | `probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le`, `probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le`, `probReal_sup_Icc_div_sqrt_gt_le` |
| `Papers.arxiv_2512_17674.AsymptoticIndependence` | Section 2, Eqs. (11), (13), (14), (16) | `jaeschkeTruncSeq`, `stdUniformInteriorSup`, `stdUniformOuterSup`, `stdUniformEmpiricalSup_eq_max_interior_outer`, `tendsto_prob_inv_jaeschkeScale_mul_interiorSup_gt`, `maxLoc_mem_Ioc_imp_outerSup_le_interiorSup`, `probReal_maxLoc_mem_Ioc_le`, `probReal_jaeschke_le_eq_two_mul_add` |
| `Papers.arxiv_2512_17674.MainTheorem` | Section 1 (Chibisov 1966, Eq. (2), Theorem 1 / Eq. (7)) & Section 2 (Eqs. (12), (15), (16), (17)) | `jaeschke_tendstoInDistribution_empiricalSup`, `chibisov_tendsto_probReal_empiricalSup_le`, `tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_gt`, `tendsto_probReal_maxLoc_mem_Ioc_zero`, `tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo`, `stdBernoulliHalfMeasure`, `tendsto_probReal_maxLoc_and_jaeschke_le`, `tendstoInDistribution_maxLoc_and_jaeschke`, `tendstoInDistribution_stdUniformMaxLoc`, `not_tendsto_probReal_maxLoc_and_jaeschke_le_at_zero`, `exists_main_theorem_witness` |
| `Papers.arxiv_2512_17674.MaximizerIndexLimit` | Section 1, Remark 1 | `stdUniformMaxOrderRatio`, `genInvCdf_empiricalCdfOfFintype_maxOrderRatio`, `ae_empiricalCdfOfFintype_maxLoc_eq_maxOrderRatio`, `probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero`, `abs_genInvCdf_empiricalCdfOfFintype_sub_le`, `ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioo`, `tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge`, `tendstoInDistribution_stdUniformMaxOrderRatio`, `tendstoInDistribution_maxOrderRatio_and_jaeschke`, `exists_maximizer_index_limit_witness` |
