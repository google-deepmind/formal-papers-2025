# The Kelly Criterion and Utility Function Optimisation for Stochastic Binary Games (`arXiv:2502.16859v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven D Miller, *The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games: Submartingale And Supermartingale Regimes* (`arXiv:2502.16859v1`, `KELLYBINARYFINAL.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies identified in the compiled LaTeX source `KELLYBINARYFINAL.tex` (`arXiv:2502.16859v1`) during formalization. Each entry cites the exact location in `KELLYBINARYFINAL.tex` and points to compiling counterexample theorems and amended results in `Papers/arxiv-2502.16859/`.

---

### 1. Single-Game Covariance of Win and Loss Counts (Section 2, Lemma 2.4, lines 208–219)

- **Source statement**: Lemma 2.4 asserts $\mathbf{COV}(U, V) = 0$ on the ground that $U$ and $V$ represent counts from two independent sets of Bernoulli trials.
- **Note**: Within a single $N$-trial game where $U$ is the number of wins and $V = N - U$ is the number of losses, $U + V = N$ almost surely (`ae_winCount_add_lossCount_eq`), so $\mathbf{COV}(U, V) = -N p(1 - p)$ (`cov_winCount_lossCount`). For every $N \ge 1$ and $1/2 < p < 1$, this covariance is strictly negative (`errata_lem_2_4_cov_lt_zero`, `errata_lem_2_4_cov_ne_zero`, `errata_lem_2_4_cov_ne_zero_three_fifths`) and $U, V$ are not independent (`errata_lem_2_4_not_indepFun`).
- **Formalized statement**: Both the exact single-game covariance $\mathbf{COV}(U, V) = -N p(1 - p)$ (`cov_winCount_lossCount`) and the zero-covariance identity for two independent binomial samples (`cov_of_indepFun_binomial`) are proved in `Papers/arxiv-2502.16859/BinaryGame.lean`.

### 2. Single-Game Variance and Volatility of Net Wins (Section 2, Lemma 2.5, lines 220–240)

- **Source statement**: Lemma 2.5 states $\mathbf{VAR}(W) = \mathbf{VAR}(U - V) = 2 N p(1 - p)$ and $\boldsymbol{\sigma}(W) = \sqrt{2 N p(1 - p)}$ for $W = U - V$ with $N = U + V$, substituting $\mathbf{COV}(U, V) = 0$ from Lemma 2.4.
- **Note**: Substituting $\mathbf{COV}(U, V) = -N p(1 - p)$ into $\mathbf{VAR}(U - V) = \mathbf{VAR}(U) + \mathbf{VAR}(V) - 2\mathbf{COV}(U, V)$ yields $\mathbf{VAR}(W) = 4 N p(1 - p)$ and $\boldsymbol{\sigma}(W) = 2\sqrt{N p(1 - p)}$ (`variance_netWins`, `sqrt_variance_netWins`), differing from $2 N p(1 - p)$ for every $N \ge 1$ and $1/2 < p < 1$ (`errata_lem_2_5_variance_ne`, `errata_lem_2_5_variance_ne_three_fifths`).
- **Formalized statement**: Both the single-game identities (`variance_netWins`, `sqrt_variance_netWins`) and the independent two-sample counterparts (`variance_sub_of_indepFun_binomial`, `sqrt_variance_sub_of_indepFun_binomial`) are proved in `Papers/arxiv-2502.16859/BinaryGame.lean`.

### 3. Binomial Shannon Entropy Expansions and Boundary Display (Section 2.1, Lemma 2.8 & Corollary 2.9, lines 279–311)

- **Source statement**:
  1. Equation `(2.31)` (lines 282–284) and equation `(2.34)` (line 304) write the third sum of $\mathscr{H}(U)$ as $-\sum_{\alpha=0}^{N} \binom{N}{\alpha} p^\alpha (1 - p)^{N - \alpha} \alpha \log(1 - p)$.
  2. Equation `(2.32)` (lines 288–290) writes $p^\beta (1 - q)^{N - \beta}$ in the first sum of $\mathscr{H}(V)$ and $\beta \log(1 - q)$ in the third sum.
  3. Corollary 2.9 (line 310) prints $\mathscr{H}(U = \alpha) = \mathscr{H}(V = \beta) = \beta$ at $p = 1, q = 0$.
- **Note**:
  1. Expanding $\log\bigl(\binom{N}{\alpha} p^\alpha (1 - p)^{N - \alpha}\bigr)$ produces $(N - \alpha)\log(1 - p)$ rather than $\alpha\log(1 - p)$; for $N \ge 1$ and $1/2 < p < 1$, the literal right-hand side differs from the Shannon entropy of $\mathrm{Bin}(N, p)$ by $-N(2p - 1)\log(1 - p) \ne 0$ (`errata_lem_2_8_exponent_typo`, `errata_lem_2_8_exponent_typo_three_fifths`).
  2. For $V \sim \mathrm{Bin}(N, q)$ with $q = 1 - p$, the first sum has coefficient $q^\beta (1 - q)^{N - \beta}$ and the third sum has factor $(N - \beta)\log(1 - q)$; for $N \ge 1$ and $1/2 < p < 1$, the literal display strictly underestimates the Shannon entropy of $\mathrm{Bin}(N, q)$ (`errata_lem_2_8_loss_typo`, `errata_lem_2_8_loss_typo_three_fifths`).
  3. At $p = 1, q = 0$, the entropies vanish (`= 0` rather than `= \beta`).
- **Formalized statement**: Formalized in `Papers/arxiv-2502.16859/Entropy.lean` (`binomialShannonEntropy_eq_three_sums`, `binomialShannonEntropy_symm_eq_three_sums`, `binomialShannonEntropy_one`, `binomialShannonEntropy_zero`).

### 4. Optimal Kelly Fraction Sign When $p < 1/2$ (Section 3, Theorem 3.4, lines 401–406)

- **Source statement**: Theorem 3.4 states that $\mathbf{U}(\mathcal{F}, p)$ is maximized for $\mathcal{F} = \mathcal{F}_K = |p - q|$.
- **Note**: For $p \ge 1/2$, $|p - q| = p - q = 2p - 1 \in [0, 1]$ is indeed the global maximizer on $[0, 1)$ (`isMaxOn_kellyUtility_Ico_abs`). When $0 < p < 1/2$, however, the signed critical point is $p - q < 0$, whereas betting the positive fraction $|p - q| = q - p > 0$ on the unfavorable outcome yields $\mathbf{U}(|p - q|, p) < 0 = \mathbf{U}(0, p)$ (`errata_thm_3_4_abs_suboptimal_of_lt_half`, consistent with Corollary 3.6).
- **Formalized statement**: Formalized in `Papers/arxiv-2502.16859/KellyUtility.lean` (`kellyUtility_le_kellyFraction`, `isMaxOn_kellyUtility_Ico_abs`).

### 5. Endpoint Strict Inequalities for Utility Positivity and Probability Monotonicity (Section 3, Proposition 3.9(1) & Lemma 3.11, lines 467, 526–555)

- **Source statement**: Proposition 3.9(1) writes $\mathbf{U}(\mathcal{F}, p) > 0$ on $[0, \mathcal{F}_K] \cup (\mathcal{F}_K, \mathcal{F}_*]$, and Lemma 3.11 writes $\mathbf{U}(\mathcal{F}, p) > \mathbf{U}(\mathcal{F}, \widehat{p})$ for $p > \widehat{p} > 1/2$ and $\mathcal{F} \in [0, 1]$.
- **Note**: At $\mathcal{F} = 0$, $\mathbf{U}(0, p) = 0$ for every $p$, so $\mathbf{U}(0, p) = \mathbf{U}(0, \widehat{p})$ (`errata_lem_3_11_at_zero`) and $\mathbf{U}(0, p) = \mathbf{U}(\mathcal{F}_*(p), p) = 0$.
- **Formalized statement**: Strict positivity $\mathbf{U}(\mathcal{F}, p) > 0$ holds on the open interval $(0, \mathcal{F}_*(p))$ (`kellyUtility_pos_iff`), and strict monotonicity $\mathbf{U}(\mathcal{F}, p) > \mathbf{U}(\mathcal{F}, \widehat{p})$ holds on $(0, 1)$ (`kellyUtility_lt_kellyUtility_of_lt`), with non-strict inequalities at the endpoints (`kellyUtility_nonneg_iff`, `kellyUtility_le_kellyUtility_of_le`) in `Papers/arxiv-2502.16859/KellyUtility.lean`.

### 6. Sign of the Cubic Correction to the Zero-Growth Critical Fraction $\mathcal{F}_*$ (Section 3, Lemma 3.12, lines 565–626)

- **Source statement**: Lemma 3.12 writes $\mathcal{F}_* \sim 2\mathcal{F}_K + \frac{\mathcal{F}_K^2}{\frac{3}{8} - \mathcal{F}_K^2}$ (equation `(3.44)`, line 572, with $\mathcal{F}_K^3$ in the proof line 621), giving a positive cubic correction $+\frac{8}{3}\mathcal{F}_K^3$ above $2\mathcal{F}_K$.
- **Note**: Expanding $\log(1 \pm \mathcal{F}_*)$ only to order $\mathcal{F}_*^3$ omits the fourth-order term $-\frac{1}{4}\mathcal{F}_*^4 \sim -4\mathcal{F}_K^4$, which has the same $O(\mathcal{F}_K^4)$ order as $\frac{1}{3}\mathcal{F}_K\mathcal{F}_*^3 \sim \frac{8}{3}\mathcal{F}_K^4$. Combining both terms flips the cubic coefficient from $+\frac{8}{3}$ to $-\frac{4}{3}$: for every $p \in (1/2, 1)$, $\mathcal{F}_*(p) < 2\mathcal{F}_K(p)$ (`criticalFraction_lt_two_mul_kellyFraction`, `errata_lem_3_12_cubic_sign`, `errata_lem_3_12_at_thirteen_twentyfifths`), and $\mathcal{F}_*(p) = 2\mathcal{F}_K(p) - \frac{4}{3}\mathcal{F}_K(p)^3 + O(\mathcal{F}_K(p)^5)$.
- **Formalized statement**: Formalized in `Papers/arxiv-2502.16859/KellyUtility.lean` via the explicit fifth-order bounds `two_mul_kellyFraction_sub_cubic_lt_criticalFraction` and `criticalFraction_lt_two_mul_kellyFraction_sub_cubic_add_quintic`, together with `isBigO_criticalFraction_cubic` and `tendsto_criticalFraction_cubic_coeff`.

### 7. Path Infimum vs. Limit Inferior in the Positive-Growth Regime (Section 3, Remark 3.10(1), line 491)

- **Source statement**: Remark 3.10(1) states that when $\mathbf{U}(\mathcal{F}, p) > 0$, $\lim_{N \to \infty} \mathscr{W}(N) = \infty$ almost surely and $\mathbf{P}(\inf \mathscr{W}(N) > M) = 1$ for all $M > 0$.
- **Note**: Over the full trajectory $N \ge 0$, $\inf_{N \ge 0} \mathscr{W}(N) \le \mathscr{W}(0) = W_0$ almost surely, so $\mathbf{P}(\inf_{N \ge 0} \mathscr{W}(N) > M) = 0$ whenever $M \ge W_0$ (`measureReal_iInf_kellyWealth_gt_eq_zero_of_ge`). Even for $0 < M < W_0$, a finite initial streak of $k$ consecutive losses reduces wealth to $W_0(1 - \mathcal{F})^k \le M$ with positive probability $(1 - p)^k > 0$, so $\mathbf{P}(\inf_{N \ge 0} \mathscr{W}(N) > M) < 1$ (`measureReal_iInf_kellyWealth_gt_lt_one`, `errata_rem_3_10_1_measureReal_iInf_gt_lt_one`, `errata_rem_3_10_1_pos_kellyUtility`, `errata_rem_3_10_1_three_fifths`).
- **Formalized statement**: Replacing $\inf_{N \ge 0}$ by $\liminf_{N \to \infty}$ gives $\mathbf{P}(\liminf_{N \to \infty} \mathscr{W}(N) > M) = 1$ for all $M \in \mathbb{R}$ (`measureReal_liminf_kellyWealth_gt_eq_one`) and $\lim_{N \to \infty} \mathbf{P}(\mathscr{W}(N) > M) = 1$ (`tendsto_measureReal_kellyWealth_gt`) in `Papers/arxiv-2502.16859/LongRunBehavior.lean`.

### 8. Arithmetic Wealth vs. Logarithmic Wealth in Overbetting and Critical Regimes (Section 4, Theorem 4.1(2)–(3), lines 651–659, 702–724)

- **Source statement**: Theorem 4.1(2)–(3) asserts that for $p > 1/2$, $\mathscr{W}(N)$ is a supermartingale for $\mathcal{F} \in (\mathcal{F}_*, 1]$ and a martingale for $\mathcal{F} = \mathcal{F}_*$ (printed as $\mathcal{F} \in (\mathcal{F}_*, 1)$ on line 655), deducing $\mathbf{E}[\mathscr{W}(N + 1) \mid \mathfrak{F}_N] \le \mathscr{W}(N)$ from $\mathscr{W}(N)\exp(\mathbf{U}(\mathcal{F}, p)) \le \mathbf{E}[\mathscr{W}(N + 1) \mid \mathfrak{F}_N]$ when $\exp(\mathbf{U}(\mathcal{F}, p)) \le 1$.
- **Note**: The conditional Jensen bound $\mathscr{W}(N)\exp(\mathbf{U}(\mathcal{F}, p)) \le \mathbf{E}[\mathscr{W}(N + 1) \mid \mathfrak{F}_N]$ is a lower bound, not an upper bound. The exact conditional expectation is $\mathbf{E}[\mathscr{W}(N + 1) \mid \mathfrak{F}_N] = \mathscr{W}(N)(1 + \mathcal{F}(2p - 1))$ (`condExp_kellyWealth_succ`), so for $W_0 > 0$, $p > 1/2$, and every $\mathcal{F} \in (0, 1]$, arithmetic wealth $\mathscr{W}(N)$ is a strict submartingale (`submartingale_kellyWealth`), hence neither a supermartingale on $(\mathcal{F}_*, 1]$ (`errata_thm_4_1_not_supermartingale_kellyWealth`, `errata_thm_4_1_not_supermartingale_three_fifths`) nor a martingale at $\mathcal{F} = \mathcal{F}_*$ (`errata_thm_4_1_not_martingale_kellyWealth_criticalFraction`, `errata_thm_4_1_not_martingale_three_fifths`).
- **Formalized statement**: In `Papers/arxiv-2502.16859/MartingaleRegimes.lean`, the regime transition at $\mathcal{F}_*$ is proved for logarithmic wealth $\log \mathscr{W}(N)$ (`submartingale_logKellyWealth_of_mem_Icc_criticalFraction`, `supermartingale_logKellyWealth_of_mem_Ioo_criticalFraction`, `martingale_logKellyWealth_criticalFraction`), while arithmetic wealth is a supermartingale when $p \le 1/2$ (`supermartingale_kellyWealth_of_le_half`) and a martingale when $p = 1/2$ or $\mathcal{F} = 0$ (`martingale_kellyWealth_of_fair`, `martingale_kellyWealth_zero`).

### 9. Single-Game Expected Wealth vs. Factored Binomial Surrogate and Doob Maximal Bounds (Section 4, Lemma 4.3, Corollaries 4.5 & 4.8, Subsection 4.1, Lemma 4.7, lines 746–807, 847, 864)

- **Source statement**:
  1. Lemma 4.3 writes $\overline{\mathbf{E}[\mathscr{W}(N)]} = \mathscr{W}(0)(1 + p\mathcal{F})^N (1 - q\mathcal{F})^N$ by factoring $\mathbf{E}[(1 + \mathcal{F})^U (1 - \mathcal{F})^V] = \mathbf{E}[(1 + \mathcal{F})^U]\mathbf{E}[(1 - \mathcal{F})^V]$, and Corollary 4.5 (line 788) and Figure 3 (line 795) substitute $\mathcal{F} = \mathcal{F}_K = p - q$ into this factored expression for $\mathbf{E}[\mathscr{W}(N)]$.
  2. Subsection 4.1 and Figure 4 (lines 798–807) state that $\mathscr{W}(0)(1 + \mathcal{F}(2p - 1) - pq\mathcal{F}^2)^N$ decreases monotonically in $N$ whenever $\mathcal{F} > \mathcal{F}_*$, citing $p = 0.53$ and $\mathcal{F} = 0.2$.
  3. Lemma 4.7 eq. `(4.49)` (line 847) and Corollary 4.8 eq. `(4.55)` (line 864) place $\overline{\mathbf{E}[\mathscr{W}(N)]}$ in the numerator of Doob's submartingale maximal upper bound.
- **Note**:
  1. Because $U + V = N$ in a single $N$-trial game, the exact expectation is $\mathbf{E}[\mathscr{W}(N)] = \mathscr{W}(0)(1 + \mathcal{F}(2p - 1))^N$ (`integral_kellyWealth`). Since $(1 + p\mathcal{F})(1 - q\mathcal{F}) = 1 + \mathcal{F}(2p - 1) - p(1 - p)\mathcal{F}^2 < 1 + \mathcal{F}(2p - 1)$ for $p \in (0, 1)$ and $\mathcal{F} \ne 0$, the factored surrogate strictly underestimates $\mathbf{E}[\mathscr{W}(N)]$ (`factoredExpectedWealth_lt_integral_kellyWealth`, `errata_lem_4_3_factoredExpectedWealth_ne`, `errata_lem_4_3_ne_three_fifths`).
  2. Exact expected wealth increases with $N$ for all $\mathcal{F} > 0$ and $p > 1/2$ (`strictMono_integral_kellyWealth`), while the surrogate base $1 + \mathcal{F}(2p - 1) - p(1 - p)\mathcal{F}^2$ is $< 1$ if and only if $\mathcal{F} > (2p - 1)/(p(1 - p))$ (`factoredExpectedWealth_base_lt_one_iff`). Since $(2p - 1)/(p(1 - p)) > 4(2p - 1) > \mathcal{F}_*(p)$, at $p = 0.53$ and $\mathcal{F} = 0.2 \in (\mathcal{F}_*(0.53), 1)$ the surrogate base equals $250509/250000 > 1$, so the sequence grows strictly to $\infty$ (`errata_sec_4_1_factoredExpectedWealth_grows_at_53_100`).
  3. Replacing $\mathbf{E}[\mathscr{W}(N)]$ by the strictly smaller surrogate $\overline{\mathbf{E}[\mathscr{W}(N)]}$ no longer yields Doob's upper bound on concrete single-step submartingale games (`errata_lem_4_7_factored_bound_false`, `errata_cor_4_8_factored_bound_false`).
- **Formalized statement**: Formalized in `Papers/arxiv-2502.16859/DoobApplications.lean` (`integral_kellyWealth`, `factoredExpectedWealth_lt_integral_kellyWealth`, `isBigO_factoredExpectedWealth_sub`, `tendsto_factoredExpectedWealth_div_integral_kellyWealth`, `factoredExpectedWealth_base_lt_one_iff`, `measureReal_sup'_kellyWealth_ge_le`, `measureReal_sup'_kellyWealth_kellyFraction_ge_le`).

### 10. Multiplicative vs. Additive Doob Decomposition (Section 4, Proposition 4.11, lines 898–939)

- **Source statement**: Proposition 4.11 states that $\mathscr{W}(N) = \mathscr{M}(N) + A(N)$ where $\mathscr{M}(N) = \mathscr{W}(N)(1 + \mathcal{F}(2p - 1))^{-N}$ is a martingale and $A(N) = \mathscr{W}(0)(1 + \mathcal{F}(2p - 1))^N - \mathscr{M}(0)$ is deterministic.
- **Note**: $\mathscr{M}(N)$ is indeed a martingale (`martingale_discountedKellyWealth`) satisfying the multiplicative factorization $\mathscr{W}(N) = \mathscr{M}(N)(1 + \mathcal{F}(2p - 1))^N$ (`kellyWealth_eq_discountedKellyWealth_mul`) and the expectation identity $\mathbf{E}[\mathscr{W}(N)] = \mathbf{E}[\mathscr{M}(N)] + A(N)$ (`integral_kellyWealth_eq_discounted_add_drift`). However, the pathwise additive relation $\mathscr{W}(N) = \mathscr{M}(N) + A(N)$ fails with positive probability at $N = 1$ (`errata_prop_4_11_not_ae_eq_discounted_add_drift`, `errata_prop_4_11_three_fifths`), and the true additive Doob predictable part $\sum_{k < N} \mathcal{F}(2p - 1)\mathscr{W}(k)$ (`ae_predictablePart_kellyWealth`) is random for $N \ge 2$ (`errata_prop_4_11_predictablePart_not_ae_const`).
- **Formalized statement**: Both the exact additive Doob decomposition (`MeasureTheory.martingalePart`, `MeasureTheory.predictablePart`, `ae_predictablePart_kellyWealth`, `ae_martingalePart_kellyWealth`, `integral_predictablePart_kellyWealth`) and the multiplicative discounted-martingale decomposition (`martingale_discountedKellyWealth`, `kellyWealth_eq_discountedKellyWealth_mul`, `integral_kellyWealth_eq_discounted_add_drift`) are proved in `Papers/arxiv-2502.16859/DoobApplications.lean`.

### 11. Second-Order Wealth Expansion, Variance Scaling, and Near-Fair Limit (Section 5, Lemma 5.1, Proposition 5.2, Corollary 5.3, lines 943–1024)

- **Source statement**:
  1. Lemma 5.1 (lines 946, 968) writes $\mathscr{W}(N) \sim \mathscr{W}(0)\bigl(1 + \mathcal{F}(U - V) + \mathcal{F}^2(\frac{1}{2}U(U - 1) - \frac{1}{2}V(V - 1)) + O(\mathcal{F}^3)\bigr)$.
  2. Proposition 5.2 (lines 988, 992) states $\mathbf{VAR}(\mathscr{W}(N)) \sim 2|\mathscr{W}(0)|^2 N p(1 - p)$ and $\boldsymbol{\sigma}(\mathscr{W}(N)) \sim \sqrt{2|\mathscr{W}(0)|^2 N p(1 - p)}$ (restoring $\mathcal{F}^2$ on line 1003).
  3. Corollary 5.3 (lines 1015–1022) expands $(2p - 1)^2 = 4p^2 - 4p + 1$ at $\mathcal{F} = \mathcal{F}_K = 2p - 1$ and drops $4p^2 - 4p$ for $p > 1/2$ close to $1/2$, concluding $\mathbf{VAR}(\mathscr{W}(N)) \sim 2|\mathscr{W}(0)|^2 N p(1 - p)$.
- **Note**:
  1. Expanding $(1 + \mathcal{F})^U (1 - \mathcal{F})^V$ to second order in $\mathcal{F}$ gives $\frac{1}{2}U(U - 1) + \frac{1}{2}V(V - 1) - U V = \frac{1}{2}((U - V)^2 - N)$ (`quadraticKellyWealth_eq_winCount_lossCount`), omitting $-U V$ and flipping the sign of $\frac{1}{2}V(V - 1)$; on $N = 2$ with $U = V = 1$ (which has probability $p(1 - p) > 0$, `errata_lem_5_1_measureReal_pos`), the residual is $-W_0 \mathcal{F}^2 \ne O(\mathcal{F}^3)$ for $W_0 \ne 0$ (`errata_lem_5_1_quadratic_coeff_error`).
  2. In a single $N$-trial game, $\mathbf{VAR}(\mathscr{W}(0)(1 + \mathcal{F}(U - V))) = 4 W_0^2 N p(1 - p)\mathcal{F}^2$ (`variance_linearKellyWealth`, `tendsto_variance_kellyWealth_div_sq`), differing from $2|\mathscr{W}(0)|^2 N p(1 - p)$ both by the missing $\mathcal{F}^2$ factor and by the single-game factor $4$ vs. $2$ (`errata_prop_5_2_missing_F_sq_and_factor_two`).
  3. As $p \to (1/2)^+$, $(2p - 1)^2 = 4p^2 - 4p + 1 \to 0$ rather than $1$, so the ratio of the first-order Kelly variance $4 W_0^2 N p(1 - p)(2p - 1)^2$ to $2 W_0^2 N p(1 - p)$ tends to $0$ rather than $1$ (`errata_cor_5_3_ratio_tendsto_zero`).
- **Formalized statement**: Formalized in `Papers/arxiv-2502.16859/VolatilityAndFractionalKelly.lean` alongside the exact second moment and variance formulas (`integral_sq_kellyWealth`, `variance_kellyWealth`, `sqrt_variance_kellyWealth`).

### 12. Minor Typographical slips in `KELLYBINARYFINAL.tex`

Several typographical misprints in `KELLYBINARYFINAL.tex` are resolved directly in the formalization:
- Line 139: $p = q = 1$ for $p + q = 1$.
- Line 146: $\mathbf{P}(V = \beta; N \mid V = \beta - 1; N - 1) = q = 1 - p$ if $\beta = \beta - 1$ (should be $p$).
- Line 191: $\alpha\binom{N}{\alpha} = \binom{N-1}{\alpha-1}$ (missing factor $N$).
- Line 493: `a.d` for `a.s.`; line 497: $\lim_{N \to \infty} \sup \mathscr{W}(N) = 0$ for $\liminf_{N \to \infty} \mathscr{W}(N) = 0$; line 508: $\lim_{N \to 0} x^N = 0$ for $\lim_{N \to \infty} x^N = 0$.
- Lines 733, 737: $\mathscr{Z}(N)$ for $\mathscr{Z}(I)$; line 740: $1 + 2\mathcal{F} - \mathcal{F}$ for $1 + 2p\mathcal{F} - \mathcal{F}$.
- Lines 863–864: $\mathscr{W}(f(p))^N$ for $\mathscr{W}(0)f(p)^N$; line 870: stray parenthesis; line 876: `=\le`.
- Line 888: `"where \mathscr{S}(N) is a martingale"` for $\mathscr{M}(N)$; line 926: $(1 - p)(1 + \mathcal{F})$ for $(1 - p)(1 - \mathcal{F})$; line 936: $(1 + \mathcal{F}(2p + 1))^N$ for $(1 + \mathcal{F}(2p - 1))^N$.
- Line 960: $(1 - \mathcal{F})^V \sim 1 + V\mathcal{F} - \frac{1}{2}V(V - 1)\mathcal{F}^2$ for $1 - V\mathcal{F} + \frac{1}{2}V(V - 1)\mathcal{F}^2$; line 976: $1 - Np\mathcal{F}$ for $1 - Nq\mathcal{F}$.
- Line 1033: $q = 0.475$ for $1 - 0.515 = 0.485$; line 1037: $\frac{1}{50}\mathscr{W}(N)$ for $\frac{1}{50}\mathscr{W}(N - 1)$.
- Line 1069: $q^{N-\beta}$ for $(1 - q)^{N-\beta}$; line 1076: $\mathbf{E}[\exp(\xi U)]$ on the middle term for $\mathbf{M}_N(V, \xi)$.

## Source & Attribution

- **Title**: *The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games: Submartingale And Supermartingale Regimes*
- **Author(s)**: Steven D Miller
- **Copyright**: Copyright © 2025 Steven D Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16859 (`arXiv:2502.16859v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and Section 3 Remark 3.10 asymptotic/ruin statements in `KELLYBINARYFINAL.tex` (Sections 1–6 and Appendix A), including both exact single-game identities and independent two-sample counterparts where the source text conflates dependent win/loss counts with independent binomial samples. All statement and formula discrepancies found in `arXiv:2502.16859v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.
- **Namespace**: All declarations across `Papers/arxiv-2502.16859.lean` and `Papers/arxiv-2502.16859/*.lean` reside inside `namespace Papers.arxiv_2502_16859`.

## Module Map

- [`Papers/arxiv-2502.16859.lean`](Papers/arxiv_2502_16859/): Root module re-exporting all seven submodules.
- [`BinaryGame.lean`](Papers/arxiv_2502_16859/BinaryGame.lean): Canonical product probability space `(ℕ → ℝ, bernoulliGameMeasure p)` via `Measure.infinitePi`, abstract i.i.d. `{1, -1}` Bernoulli game model, win/loss counts (`winCount`, `lossCount`, `netWins`), proportional-betting wealth recursion (`kellyWealth`, `kellyBet`), multiplicative binomial factorization (`kellyWealth_eq_pow_winCount_lossCount`), exact moments and covariance (Section 2, Section 3 Lemma 3.1, Appendix A).
- [`Entropy.lean`](Papers/arxiv_2502_16859/Entropy.lean): Two-outcome Shannon entropy (`binaryGameEntropy`), bridges to `Real.binEntropy` and `InformationTheory.shannonEntropy`, strict concavity, global maximizer `log 2` at `p = 1/2`, boundary characterizations, and discrete binomial Shannon entropy expansions (Section 2.1).
- [`KellyUtility.lean`](Papers/arxiv_2502_16859/KellyUtility.lean): Logarithmic growth-rate utility (`kellyUtility`), Kelly fraction (`kellyFraction`), bridges to `ProbabilityTheory.expectedLogGrowth` and `ProbabilityTheory.binaryKellyFraction`, concavity and global optimality on `(-1, 1)` and `[0, 1)`, Shannon entropy identity `U(F_K, p) = log 2 - H(p)`, zero-growth critical threshold `criticalFraction` $F_*(p) \in (F_K(p), 1)$, monotonicity in `p`, and fifth-order small-edge asymptotics (Section 3).
- [`MartingaleRegimes.lean`](Papers/arxiv_2502_16859/MartingaleRegimes.lean): Pre-trial natural filtration (`kellyFiltration`), step independence, conditional expectations, conditional Jensen inequality, submartingale/supermartingale/martingale regime classification for arithmetic wealth $\mathscr{W}(N)$ and logarithmic wealth $\log \mathscr{W}(N)$, and almost-sure critical-fraction oscillation $\limsup_{N \to \infty} \mathscr{W}(N) = \infty$ and $\liminf_{N \to \infty} \mathscr{W}(N) = 0$ (Section 3 Remark 3.10(3) and Section 4 Theorem 4.1).
- [`LongRunBehavior.lean`](Papers/arxiv_2502_16859/LongRunBehavior.lean): Multi-trial growth factor identities, Strong Law of Large Numbers convergence $\frac{1}{N} \log(\mathscr{W}(N)/\mathscr{W}(0)) \to \mathbf{U}(F, p)$ a.s., almost-sure divergence to $+\infty$ when $\mathbf{U}(F, p) > 0$, limit inferior vs. trajectory infimum probability analysis, almost-sure ruin $\mathscr{W}(N) \to 0$ when $\mathbf{U}(F, p) < 0$, and full-bankroll (`F = 1`) ruin vs. deterministic doubling at `p = 1` (Section 1, Section 3 Remark 3.10(1), (2), (4), (5), and Section 4.1).
- [`DoobApplications.lean`](Papers/arxiv_2502_16859/DoobApplications.lean): Exact expected wealth $\mathscr{W}(0)(1 + F(2p - 1))^N$ vs. factored binomial surrogate $\mathscr{W}(0)(1 + pF)^N(1 - qF)^N$, exponential upper bounds and small-fraction asymptotics, Doob submartingale maximal inequality, finite-horizon non-explosion, additive Doob decomposition (`MeasureTheory.martingalePart`, `MeasureTheory.predictablePart`), and multiplicative discounted-wealth martingale (Section 4).
- [`VolatilityAndFractionalKelly.lean`](Papers/arxiv_2502_16859/VolatilityAndFractionalKelly.lean): Exact second moment, variance, and volatility of proportional-betting wealth (`integral_sq_kellyWealth`, `variance_kellyWealth`, `sqrt_variance_kellyWealth`), small-fraction Taylor expansions, linear-estimate volatility, and fractional Kelly strategies $F_K = f \mathcal{F}_K$ ($f \in [1/2, 1)$) showing strictly lower growth rate and strictly lower volatility than full Kelly (Sections 5–6 and Appendix A).
