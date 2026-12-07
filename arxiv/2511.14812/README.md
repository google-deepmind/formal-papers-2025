# Formalization of `arXiv:2511.14812v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Charles D. Coleman, *The Asymptotic Equivalence of Level-Based and Share-Based
Loss Functions* (`arXiv:2511.14812v1`, `Asymptotic_Equivalence.tex`).

## Source & Attribution

- **Title**: *The Asymptotic Equivalence of Level-Based and Share-Based Loss Functions*
- **Author(s)**: Charles D. Coleman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2511.14812 (`arXiv:2511.14812v1`); arXiv math.ST (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope

- Formalizes Sections 1–5 (`aseq`, `wedlf`, `aeexamples`, `small_sample`, including Lemma 1,
  Theorem 1, Corollary 1, Remarks 1–2, Proposition 1, Examples 1–2, and the Section 5 small-sample
  tables) plus multi-realization ratio and asymptotic ranking comparison theorems.
- Section 6 (`empirical`, `Asymptotic_Equivalence.tex:595–614`, Table 4 `tab:measures`) summarizes
  an external empirical comparison of 1990 postcensal county population estimates and 1980 U.S.
  Census county counts against 1990 U.S. Census counts across 3,141 counties from Davis (1994),
  which is not bundled with the source preprint and is not tabulated in Lean; its underlying
  two-realization ratio and ranking comparison statements are proved in `WeightedCesaro.lean`.
- Where compiled statements in `arXiv:2511.14812v1` omit scaling or regularity hypotheses (see
  `## Formalization Notes` below), both machine-checked counterexamples under the original
  hypotheses and sharp repaired theorems are formalized under standard Lean axioms.

## Module Structure & Source Correspondence

| Module | Source Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2511_14812.lean`](Papers/arxiv_2511_14812/) | Umbrella | Re-exports all seven sub-modules |
| [`Papers/arxiv_2511_14812/Defs.lean`](Papers/arxiv_2511_14812/Defs.lean) | Sec. 2 (`aseq`), Sec. 3 opening, Sec. 4 | Empirical sums, shares, losses, asymptotic equivalence notions, sharp differential-vs-ratio equivalence + counterexamples, loss families, level-share identities, `CesaroRegularityAssumptions` |
| [`Papers/arxiv_2511_14812/SmallSampleAndBenchmarks.lean`](Papers/arxiv_2511_14812/SmallSampleAndBenchmarks.lean) | Sec. 5 (`small_sample`), Sec. 3 benchmarks | Two-unit small-sample counterexample (`small_sample_not_equivalent`, `smallSample_ape_asymptoticallyEquivalent_yet_small_sample_strict`), i.i.d. benchmark `(benchmarkMeasure, benchmarkX, benchmarkY)`, outlier perturbation, non-independent exchangeable `mixtureBenchmarkMeasure` |
| [`Papers/arxiv_2511_14812/WeightedCesaro.lean`](Papers/arxiv_2511_14812/WeightedCesaro.lean) | Sec. 3.1 (`thm:cesaro_mean_ratio_full`, `cor:asymptotic_equivalence`, `rem:explicit_contants`, `rem:exchangeability`), Sec. 4, Sec. 6 comparisons | Power-difference inequalities ($p > 0$), general share-weighted Cesàro limit, Cobb-Douglas & standard loss equivalences (ID, total share error, $L^2$, APE, Webster $\chi^2$, Pearson $\chi^2$, Huntington-Hill), ratio/ranking preservation (`ae_tendsto_shareLoss_ratio_and_ranking_benchmark`), de Finetti exchangeable convergence (`ae_tendsto_share_xWeighted_cesaro_of_exchangeable` with finite $p$-th moments and bounded Cobb-Douglas forms), benchmark instantiations |
| [`Papers/arxiv_2511_14812/CesaroCounterexamples.lean`](Papers/arxiv_2511_14812/CesaroCounterexamples.lean) | Sec. 3.1 (`thm:cesaro_mean_ratio_full`, `rem:explicit_contants`) | Sharpness counterexamples for $n^{p+q}$ scaling, $\mu_x = \mu_y$, and $K = \mu_y^{p+q}$ |
| [`Papers/arxiv_2511_14812/ConvergenceRate.lean`](Papers/arxiv_2511_14812/ConvergenceRate.lean) | Sec. 3.2 (`prop:cn_speed`, `eq:cn_decomp`) | $O_p(\cdot)$ and pathwise $O(\cdot)$ calculi, sparse-deviation identity & rate, exchangeable $O_p(n^{-1/2})$ convergence rate under finite second moments |
| [`Papers/arxiv_2511_14812/CombinedRateAndBenchmarks.lean`](Papers/arxiv_2511_14812/CombinedRateAndBenchmarks.lean) | Sec. 3.2 (`prop:cn_speed`, `eq:cn_decomp`) | Exact `CesaroRegularityAssumptions` + exchangeability rigidity (`ae_eq_of_cesaroRegularityAssumptions_of_exchangeable`), three-term perturbed exchangeable rate decomposition (`exists_rate_decomp_of_perturbed_exchangeable`), benchmark rate theorems (`exists_rate_decomp_benchmarkOutlier`, `exists_rate_decomp_noisyBenchmarkPerturbed`) |
| [`Papers/arxiv_2511_14812/HeavyTailedCounterexample.lean`](Papers/arxiv_2511_14812/HeavyTailedCounterexample.lean) | Sec. 3.2 (`prop:cn_speed`) | I.i.d. geometric-power process $3^{\mathrm{Geom}(3/4)}$ satisfying `(A1)`–`(A4)` ($p=1$, $w \equiv 1$, uniform `(A2)` Cesàro boundedness, $X_i,Y_i \ge 1$) with infinite second moments, non-tight $\sqrt{n}(c_n - 1)$, and failure of $c_n - 1 = O_p(n^{-1/2})$ |

## Formalization Notes

Each item below documents a statement discrepancy or omitted scaling or regularity hypothesis in
`arXiv:2511.14812v1` (`Asymptotic_Equivalence.tex`) under the
paper's standing assumptions, paired with compiled standard-Lean-axioms counterexamples and sharp
repaired statements.

1. **Differential vs. ratio asymptotic equivalence (`Asymptotic_Equivalence.tex:55`,
   `arXiv:2511.14812v1`, Section 2)**:
   After defining differential asymptotic equivalence
   ($\lim_{n \to \infty} (\bar{L}_n - K \bar{\ell}_n) = 0$ a.s. for some $K > 0$) and ratio
   asymptotic equivalence ($\lim_{n \to \infty} \bar{\ell}_n / \bar{L}_n = K'$ a.s. for some
   $K' > 0$), Section 2 states without side conditions on $\bar{L}_n$ or $\bar{\ell}_n$ that the
   two definitions are equivalent. Neither implication holds in general, even for strictly positive
   level sequences:
   * If $\bar{L}_n \to 0$ and $\bar{\ell}_n = o(\bar{L}_n)$ (e.g. $X_0 = 2, Y_0 = 1$ and
     $X_i = Y_i = 1$ for $i \ge 1$ with $L(u,v) = |u - v|$), differential equivalence holds while
     $\bar{\ell}_n / \bar{L}_n \to 0$
     (`Papers.arxiv_2511_14812.exists_pos_levels_lossAsymptoticallyEquivalent_not_ratio`).
   * If $\bar{L}_n \to \infty$ with $\bar{\ell}_n / \bar{L}_n \to K' \in (0, \infty)$ while
     $\bar{L}_n - K \bar{\ell}_n$ diverges for every $K > 0$ (e.g. $X_{2k} = Y_{2k} = 2$,
     $X_{2k+1} = 1$, $Y_{2k+1} = 2^{-(k+1)}$ with $L(u,v) = |u - v| / v$), ratio equivalence holds
     while differential equivalence fails
     (`Papers.arxiv_2511_14812.exists_pos_levels_lossRatioEquivalent_not_asymptoticallyEquivalent`).
   * *Sharp repair*: assuming $\bar{\ell}_n$ (or $\bar{L}_n$) is almost surely eventually bounded
     away from $0$ and $\infty$ (or converges a.s. to a limit in $(0, \infty)$) makes the two
     notions equivalent with $K' = K^{-1}$
     (`Papers.arxiv_2511_14812.isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd`
     and `Papers.arxiv_2511_14812.isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos`).

2. **Scaling factor $n^{p+q}$, share-weight evaluation, and equal-means condition
   (`Asymptotic_Equivalence.tex:219–366`, `arXiv:2511.14812v1`, Theorem 1
   `thm:cesaro_mean_ratio_full` and Corollary 1 `cor:asymptotic_equivalence`)**:
   * In Step 1 (`Asymptotic_Equivalence.tex:251–263`), rewriting $S_{xn}^{-p}$ as $(S_{xn}/n)^{-p}$
     omits the factor $n^{-p}$ and shifts $w(X_i)$ to $w(x_i)$. Consequently, for general weights
     $w$ the level average $\frac{1}{n}\sum_{i=1}^n |X_i - Y_i|^p w(x_i)$ scales as
     $n^p \cdot \frac{1}{n}\sum_{i=1}^n |x_i - y_i|^p w(x_i)$
     (`Papers.arxiv_2511_14812.ae_tendsto_share_xWeighted_cesaro`). For homogeneous Cobb-Douglas
     weights $w(y) = y^q$, homogeneity contributes an additional $n^q$, yielding the exact
     total-loss scaling $\bar{L}_n - \mu_y^{p+q} n^{p+q} \bar{\ell}_n \to 0$, i.e.
     $\bar{L}_n - \mu_y^{p+q} n^{p+q-1} \sum_{i=1}^n |x_i - y_i|^p y_i^q \to 0$
     (`Papers.arxiv_2511_14812.isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY` and
     `Papers.arxiv_2511_14812.isScaledLossAsymptoticallyEquivalentWith_cobbDouglasX`).
     Unscaled equivalence holds in general when $p + q = 0$ (e.g. $L(u,v) = |u - v| / v$ at
     $p = 1, q = -1$, `Papers.arxiv_2511_14812.isLossAsymptoticallyEquivalentWith_ape`), while
     for $p + q \ne 0$ unscaled equivalence fails under all hypotheses of Theorem 1
     (`Papers.arxiv_2511_14812.exists_cesaroRegularityAssumptions_eq_means_not_unscaled`).
   * In Step 3 (`Asymptotic_Equivalence.tex:323`), $|D_n^{(G)}| = O(|c_n - 1|^{\min(p,1)})$
     vanishes only when $\mu_x = \mu_y$ (so $c_n \to 1$). Under Assumptions `(A1)`–`(A5)` with
     $\mu_x \ne \mu_y$, neither unscaled nor $n^p$-scaled asymptotic equivalence holds at
     $K = \mu_x^p$ or $K = \mu_y^p$
     (`Papers.arxiv_2511_14812.exists_cesaroRegularityAssumptions_ne_means_not_scaled`).
   * *Sharp repair*: adding $\mu_x = \mu_y$ and scaling $\bar{\ell}_n$ by $n^{p+q}$ restores both
     convergence and asymptotic equivalence.

3. **Cobb-Douglas scale constant $K = \mu_y^{p+q}$ (`Asymptotic_Equivalence.tex:410–415`,
   `arXiv:2511.14812v1`, Remark 1 `rem:explicit_contants`(6))**:
   Remark 1(6) states the scale constant for $L(X,Y) = |X - Y|^p Y^q$ as $K = \mu_y$ in place of
   $K = \mu_y^{p+q}$ (which agree only when $p + q = 1$). On the i.i.d. benchmark
   (`benchmarkMeasure`, $\mu_y = 2$) at $p = 3, q = -1$ ($p + q = 2$), $n^2$-scaled equivalence
   holds at $K = \mu_y^{3-1} = 4$ and fails at $K = \mu_y = 2$
   (`Papers.arxiv_2511_14812.not_isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark_mu`).

4. **Finite second moments from `(A1)` in Proposition 1 (`Asymptotic_Equivalence.tex:464–471`,
   `arXiv:2511.14812v1`, `prop:cn_speed`)**:
   The proof of Proposition 1 invokes `(A1)` ($\mathbb{E}|X_i|^p < \infty$, $\mathbb{E}|Y_i|^p <
   \infty$ for $p > 0$) to apply a conditional central limit theorem giving
   $c_n - \mu_x / \mu_y = O_p(n^{-1/2})$. When $0 < p < 2$ (including $p = 1$), `(A1)`–`(A4)`
   with $w \equiv 1$ (including uniform `(A2)` Cesàro boundedness), exchangeability (even i.i.d.
   coordinates with $X_i, Y_i \ge 1$), and $\mu_x = \mu_y = 3$ imply neither finite second moments
   nor $\sqrt{n}(c_n - 1) = O_p(1)$ nor $c_n - 1 = O_p(n^{-1/2})$
   (`Papers.arxiv_2511_14812.exists_exchangeable_cesaro_p_one_not_sqrt_tight`, using i.i.d.
   $X_i, Y_i \sim 3^{\mathrm{Geom}(3/4)}$).
   * *Sharp repair*: assuming finite second moments (`MemLp (X 0) 2 μ` and `MemLp (Y 0) 2 μ`)
     yields $c_n - \mu_x / \mu_y = O_p(n^{-1/2})$ for every exchangeable process with positive
     target mean $\mu_y > 0$
     (`Papers.arxiv_2511_14812.isBigOInProb_sumRatio_sub_of_exchangeable`).

5. **Equation `(2)` inversion and interaction between `(A5)` and exact exchangeability
   (`Asymptotic_Equivalence.tex:507–545`, `arXiv:2511.14812v1`, `prop:cn_speed` and
   `eq:cn_decomp`)**:
   * Rearranging $S_{yn} = c_n S_{xn} + \sum_{i=1}^n \delta_{i,n}$ and dividing by $S_{xn}$ gives
     $c_n = S_{yn}/S_{xn} - S_{xn}^{-1}\sum_{i=1}^n \delta_{i,n}$
     (`Papers.arxiv_2511_14812.sumRatio_eq_inv_sub_sparse_decomp`), whose first right-hand term
     is $S_{yn}/S_{xn} = c_n^{-1}$ rather than $c_n$ (`Asymptotic_Equivalence.tex:538` substitutes
     the $O_p(n^{-1/2})$ expansion of $c_n$ instead of $c_n^{-1}$); eliminating $c_n S_{xn}$
     instead gives $c_n - 1 = -(S_{xn} + S_{yn})^{-1}\sum_{i=1}^n \delta_{i,n}$
     (`Papers.arxiv_2511_14812.sumRatio_sub_one_eq_sparse_decomp`).
   * Because $\delta_{i,n} = Y_i - c_n X_i$ satisfies $|\delta_{i,n}| \le \varepsilon_n \to 0$ on
     $G_n$ with $|B_n|/n \to 0$, Conditions `(A3)` and `(A5)` together with $O_p(|B_n|)$ control
     of $\sum_{i \in B_n} |\delta_{i,n}|$ force $\mu_x = \mu_y$ and
     $c_n - 1 = O(\varepsilon_n) + O_p(|B_n|/n)$ without exchangeability
     (`Papers.arxiv_2511_14812.sumRatio_sub_one_sparse_rate` and
     `Papers.arxiv_2511_14812.sumRatio_sub_one_sparse_rate_of_ae_bdd`). Moreover, combining
     `(A1)`–`(A5)` directly with exact bivariate exchangeability—with no extra moment or
     sparse-sum hypotheses—forces $\mu_x = \mu_y$ and $X_i = Y_i$ almost surely for every $i$
     (`Papers.arxiv_2511_14812.ae_eq_of_cesaroRegularityAssumptions_of_exchangeable` and
     `Papers.arxiv_2511_14812.exists_rate_decomp_of_cesaroRegularityAssumptions_of_exchangeable`).
   * *Sharp repair*: perturbing an exchangeable finite-second-moment pair `(X₀, Y₀)` on $G_n$
     (within $\varepsilon_n$) and on a sparse outlier set $S_n$ yields the full non-degenerate
     three-term decomposition $c_n - \mu_x/\mu_y = U_n + V_n + W_n$ with
     $U_n = O_p(n^{-1/2})$, $V_n = O(\varepsilon_n)$, and $W_n = O_p(|S_n|/n)$
     (`Papers.arxiv_2511_14812.exists_rate_decomp_of_perturbed_exchangeable`,
     `Papers.arxiv_2511_14812.exists_rate_decomp_benchmarkOutlier`, and
     `Papers.arxiv_2511_14812.exists_rate_decomp_noisyBenchmarkPerturbed`, with all three
     components simultaneously non-zero on `(benchmarkMeasure, benchmarkX, noisyPerturbedY)`).
