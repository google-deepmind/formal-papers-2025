# Clustering of Large Deviations Events in Heavy-Tailed Moving Average Processes (`arXiv:2506.10256`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Clustering of large deviations events in heavy-tailed moving average processes: the catastrophe principle in the short-memory case* by Jiaqi Wang and Gennady Samorodnitsky (`arXiv:2506.10256`, `arXiv:2506.10256v1`, compiled source `ClusteringLDPheavy0609.tex`).

## Source & Attribution

- **Title**: *Clustering of large deviations events in heavy-tailed moving average processes: The catastrophe principle in the short-memory case*
- **Author(s)**: Jiaqi Wang, Gennady Samorodnitsky
- **Copyright**: Copyright © 2026 Jiaqi Wang, Gennady Samorodnitsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10256 (`arXiv:2506.10256`); DOI: https://doi.org/10.1016/j.spa.2025.104850; Stochastic Processes and their Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Non-Vacuity Notes

- Standing non-rigorous discussions in Remark 1 (pointing to long-memory and negative-dependence extensions) are out of formal theorem scope and are recorded in the correspondence table below.
- In addition to the general continuous linear operator formulation on `EuclideanSpace ℝ (Fin d)`, explicit $d \times d$ matrix-coefficient (`matrixCoeffs`) specializations and a concrete non-degenerate two-dimensional symmetric Pareto moving-average model ([IntendedDomainWitness.lean](Papers/arxiv_2506_10256/IntendedDomainWitness.lean), with $A_k = 2^{-|k|} I_2$ for all $k \in \mathbb{Z}$, $\mathcal{A} = 3 I_2$, $\Gamma = \{y : \|y\| > 1\}$, $\Psi = \{y : \|y\| > 2\}$, and $\mu(\Psi) = 2^{-\alpha} \in (0, 1)$) jointly inhabit all hypotheses across both finite-variance ($\alpha = 5/2 > 2$) and infinite-variance ($\alpha = 3/2 \in (1, 2]$) regimes.

## Formalization Notes

- **Uniform coefficient bound in the $\alpha > 2$ case of Lemma 3.2 (`ClusteringLDPheavy0609.tex:611-658`, `arXiv:2506.10256v1`)**:
  - Lemma 3.2 assumes $\sum_{i = -\infty}^{\infty} |\beta_{in}| \le n L$ for $L > 0$, and then states: *"If $\alpha \le 2$, assume also that for some $B > 0$ we have $|\beta_{in}| \le B$ for all $i, n$."* Under this phrasing, the uniform bound $|\beta_{in}| \le B$ is omitted when $\alpha > 2$. However, for $\alpha > 2$, part (a) (and consequently the truncated-sum component of part (b)) does not hold without a uniform bound $|\beta_{in}| \le B$: concentrating total $\ell^1$ mass $\beta_{0, n} = n$ at a single index yields $\sum_i |\beta_{in}| = n$ and $\sum_i \beta_{in}^2 = n^2$, making the right-hand side of the bound in part (a) constant in $n$ and strictly smaller than the actual tail probability for appropriate $\delta, \tau > 0$. (Section 4, lines 836–837, applies Lemma 3.2 in the $\alpha > 2$ case with $B = A_{\mathrm{abs}}$.)
  - **Counterexample (`Papers/arxiv-2506.10256/SeriesConcentration.lean`)**: `Papers.arxiv_2506_10256.counterexample_wlln_bounded_unbounded_beta_gt_two` constructs a probability space `Measure.infinitePi (fun _ : ℤ ↦ symParetoThreeMeasure)` carrying i.i.d. centered regularly varying symmetric Pareto innovations $(Z_i)_{i \in \mathbb{Z}}$ of index $\alpha = 3 > 2$ ($\mathbb{E}[Z_0^2] = 3$) and weights $\beta_{0, n} = n$, $\beta_{i, n} = 0$ ($i \ne 0$). These satisfy $\sum_i |\beta_{in}| = n \le n \cdot 1$ and $\sum_i \beta_{in}^2 = n^2 < \infty$, yet at $\delta = 1, \tau = 6$ for every $n \ge 1$,
    $$P\Bigl(\Bigl|\sum_{i=-\infty}^{\infty} \beta_{in} Z_i \mathbf{1}_{\{|\beta_{in} Z_i| \le 6n\}}\Bigr| > n\Bigr) = P(1 < |Z_0| \le 6) = \frac{215}{216} > 2^{-1/48} = \left(\frac{n^2 \cdot 6 \cdot 1}{\mathbb{E}[Z_0^2]\sum_i \beta_{in}^2}\right)^{-1/48}.$$
  - **Repaired statements (`Papers/arxiv-2506.10256/SeriesConcentration.lean`)**: Requiring $|\beta_{in}| \le B$ for all $\alpha > 1$ (matching how Lemma 3.2 is invoked in Section 4) restores both part (a) and part (b) in `wlln_bounded_trunc_of_gt_two`, `wlln_bounded_full_of_gt_two`, `wlln_bounded_part_a_ennreal`, and `wlln_bounded_part_b_ennreal`. Additionally, part (b) is proved across the full range $1 < \alpha \le 2$ (the source writes $1 < \alpha < 2$ at line 657 while applying $1 < \alpha \le 2$ in Section 4 at line 879), and [SeriesConcentration.lean](Papers/arxiv_2506_10256/SeriesConcentration.lean) provides both real-valued bounds (either assuming $\sum_i |\beta_{in}|^{\alpha - \varepsilon} < \infty$ or taking $\varepsilon \in (0, \min(1, \alpha - 1)]$) and unconditional `ℝ≥0∞`-valued bounds (`wlln_bounded_part_a_ennreal`, `wlln_bounded_part_b_ennreal`) handling infinite variance/power-sum cases uniformly.

## Module Architecture

### Paper Formalization (`Papers/arxiv-2506.10256/`)

| Module | Contents |
| :--- | :--- |
| [../arxiv-2506.10256.lean](Papers/arxiv_2506_10256/) | Public umbrella exporting all 12 paper modules |
| [Defs.lean](Papers/arxiv_2506_10256/Defs.lean) | Asymptotic relations $\sim, \gg$, moving average $X_k$, partial sums $S_j^n$, weights $\gamma_{i,n},\zeta_{i,n}$, `IsFailureSet`, point process $N_n$, exit/stopping times $(J_n^{\Psi,+}, J_n^{\Psi,-}), (J_n^+, J_n^-)$, and limit laws |
| [SeriesConcentration.lean](Papers/arxiv_2506_10256/SeriesConcentration.lean) | Lemma 3.1 truncated variance, Prokhorov concentration (Lemma 6.1), symmetric Pareto counterexample, and repaired real/`ℝ≥0∞` Lemma 3.2 bounds |
| [OperatorNegligibility.lean](Papers/arxiv_2506_10256/OperatorNegligibility.lean) | $o(n)$ multivariate operator-series tail decay and secondary-sum negligibility $P(\|D_n\| > n\varepsilon) = o(n P(\mathcal{A} Z_0 \in n\Gamma))$ |
| [IntendedDomainWitness.lean](Papers/arxiv_2506_10256/IntendedDomainWitness.lean) | Non-degenerate 2D symmetric Pareto moving-average witness for all $\alpha > 1$, $\alpha = 5/2$, and $\alpha = 3/2$ |
| [MovingAverage.lean](Papers/arxiv_2506_10256/MovingAverage.lean) | Short-memory operator-norm estimates, $\sum_i \|\zeta_{i,n}\| = o(n)$, a.s. summability, $S_0^n = C_n + D_n$ split, and strict shift stationarity |
| [MaximalErgodic.lean](Papers/arxiv_2506_10256/MaximalErgodic.lean) | Maximal weak law of large numbers over $[0, \lfloor n\theta \rfloor]$ via strong law and tail truncation |
| [ExitTimes.lean](Papers/arxiv_2506_10256/ExitTimes.lean) | Rectangle/interval characterizations, a.e. measurability, and eventual a.s. finiteness of $(J_n^{\Psi,+}, J_n^{\Psi,-})$ |
| [LimitCriteria.lean](Papers/arxiv_2506_10256/LimitCriteria.lean) | Borel measurability of $N_n$, compactly supported test-function lift, Laplace convergence criterion, Lemma 3.5 conditional averaging limit, and 2D quadrant-survival criterion |
| [CatastropheEquivalence.lean](Papers/arxiv_2506_10256/CatastropheEquivalence.lean) | Proposition 1 five-way equivalence, Eq. `(e:LRprob)`, Eq. `(e:almost.same)`, Remark 4 Portmanteau bounds, and Lemma 3.3 double-jump negligibility |
| [RangeCatastrophe.lean](Papers/arxiv_2506_10256/RangeCatastrophe.lean) | Corollary 2.1 forward/backward consecutive-window range catastrophe equivalences and fixed-lag conditional persistence $P(B_j(n,\Gamma) \mid B_0(n,\Gamma)) \to 1$ |
| [PointProcessLimit.lean](Papers/arxiv_2506_10256/PointProcessLimit.lean) | Lemma 3.4 exponential reduction, Laplace functional convergence, Theorem 2.1 point-process limit $N_n \mid B_0(n,\Gamma) \Rightarrow \epsilon_{(U,X)}$, Remark 2 uniform jump location, and witness/matrix specializations |
| [ClusterSizeLimit.lean](Papers/arxiv_2506_10256/ClusterSizeLimit.lean) | Common-window sum $T_n(\theta_1,\theta_2)$ bounds, quadrant survival convergence, Theorem 2.2 cluster-size limit, Remark 3 $\Psi = \Gamma$ / $(J_n^+, J_n^-)$ specializations, and witness/matrix specializations |

### Shared Foundations (`PaperLib/Probability/RegularVariation/`)

| Module | Contents |
| :--- | :--- |
| [MultivariateTail.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/MultivariateTail.lean) | Punctured compactified space $[-\infty, \infty]^d \setminus \{0\}$, vague rescaled tail measures, `IsVaguelyRegularlyVarying`, Portmanteau bounds, and integrability of moments $< \alpha$ |
| [Univariate.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/Univariate.lean) | Univariate regular variation, tail balance, Karamata truncated variance dichotomy, and Pareto witnesses |
| [Multivariate.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/Multivariate.lean) | Invertible continuous linear equivariance, conditional weak convergence on $\mathbb{R}^d$, and symmetric Pareto / Gaussian witnesses |
| [WeightedSeries.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/WeightedSeries.lean) | Fuk–Nagaev concentration bounds for weighted $\mathbb{Z}$-series of regularly varying innovations |
| [HeavyTailedWalk.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/HeavyTailedWalk.lean) | Metric $\varepsilon$-neighborhood perturbation calculus (`innerCthickening`) and heavy-tailed finite-window weak law |
| [SingleBigJump.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RegularVariation/SingleBigJump.lean) | Hult–Lindskog–Mikosch–Samorodnitsky Portmanteau single-big-jump limits and finite-window catastrophe symmetric-difference theorem |

## Source-to-Lean Correspondence

| Compiled source (`ClusteringLDPheavy0609.tex`) | Lean declaration(s) |
| :--- | :--- |
| Moving average, short-memory coeffs, rare events (`eq:def_moving_avg`, `eq:def_coeff1`, `e:rare.event`, `e:first.stop`) | `movingAvg`, `coeffAbsSum`, `totalCoeff`, `matrixCoeffs`, `rareEvent`, `firstStopPos`, `lastStopNeg` ([Defs.lean](Papers/arxiv_2506_10256/Defs.lean)) |
| Remark 1 (`rk:extensions`) | Informal remark on failure of `eq:def_coeff1` (outside theorem scope) |
| Assumption 2.1 (`ass:failure.set`, `eq:def_Gamma`) | `IsFailureSet` ([Defs.lean](Papers/arxiv_2506_10256/Defs.lean)) |
| Theorem 2.1 (`thm:ptprocess`) | `tendsto_cond_rescaledPointProcess`, `tendsto_finiteMeasure_cond_rescaledPointProcess`, `tendsto_cond_integral_rescaledPointProcess` ([PointProcessLimit.lean](Papers/arxiv_2506_10256/PointProcessLimit.lean)) |
| Remark 2 (`rk:unif.time`) | `tendsto_cond_jump_time_interval`, `tendsto_cond_jump_location_uniform` ([PointProcessLimit.lean](Papers/arxiv_2506_10256/PointProcessLimit.lean)) |
| Theorem 2.2 (`thm:cluster_size`) | `tendsto_cond_rescaledClusterExit`, `tendsto_finiteMeasure_cond_rescaledClusterExit`, `tendsto_cond_integral_rescaledClusterExit` ([ClusterSizeLimit.lean](Papers/arxiv_2506_10256/ClusterSizeLimit.lean)) |
| Remark 3 (`rk:spec.psi`) & `(e:first.stop)` | `tendsto_cond_rescaledClusterExit_self`, `tendsto_cond_firstStop_lastStop` ([ClusterSizeLimit.lean](Papers/arxiv_2506_10256/ClusterSizeLimit.lean)) |
| Fixed-lag persistence (Introduction) | `tendsto_cond_rareEvent_shift_one` ([RangeCatastrophe.lean](Papers/arxiv_2506_10256/RangeCatastrophe.lean)) |
| Proposition 1 (`prop:equiProb`, `e:LRprob`, `e:almost.same`) | `equiProb_one_two`, `equiProb_two_three`, `equiProb_three_four`, `equiProb_four_five`, `catastrophe_equiProb`, `tendsto_rareEvent_div_single_tail`, `tendsto_symmDiff_rareEvent_exists_jump_div` ([CatastropheEquivalence.lean](Papers/arxiv_2506_10256/CatastropheEquivalence.lean)) |
| Corollary 2.1 (`c:range`, `e:almost.same.range`) | `tendsto_symmDiff_range_rareEvent_div`, `tendsto_symmDiff_range_partialSum_div`, `tendsto_symmDiff_neg_range_rareEvent_div` ([RangeCatastrophe.lean](Papers/arxiv_2506_10256/RangeCatastrophe.lean)) |
| Remark 4 (`rk:equiv`) | `le_liminf_rareEvent_div_norm_ge`, `limsup_rareEvent_div_norm_ge_le`, `tendsto_rareEvent_div_norm_ge` ([CatastropheEquivalence.lean](Papers/arxiv_2506_10256/CatastropheEquivalence.lean)) |
| Lemma 3.1 (`lemma:Varbound`) | `varbound_of_gt_two`, `varbound_isRegularlyVarying_of_le_two`, `truncated_variance_bound_and_rv` ([SeriesConcentration.lean](Papers/arxiv_2506_10256/SeriesConcentration.lean)) |
| Lemma 3.2 (`lemma:WLLN_bounded`) | `counterexample_wlln_bounded_unbounded_beta_gt_two`, `wlln_bounded_trunc_of_gt_two`, `wlln_bounded_full_of_gt_two`, `wlln_bounded_of_le_two`, `wlln_bounded_of_le_two_of_le_sub_one`, `wlln_bounded_part_a_ennreal`, `wlln_bounded_part_b_ennreal` ([SeriesConcentration.lean](Papers/arxiv_2506_10256/SeriesConcentration.lean)) |
| Lemma 3.3 (`l:elem.fact`, `e:two.big.sum`) | `tendsto_sum_double_norm_gt_div_rareEvent_zero`, `tendsto_sum_double_norm_gt_neg_floor_div_rareEvent_zero` ([CatastropheEquivalence.lean](Papers/arxiv_2506_10256/CatastropheEquivalence.lean)) |
| Lemma 3.4 (`coro:sum_exp_equi`, `e:event.i`) | `tendsto_sum_integral_exp_singleJumpIndexEvent_sub_div_zero`, `tendsto_sum_exp_singleJumpIndexEvent_sub_div_zero` ([PointProcessLimit.lean](Papers/arxiv_2506_10256/PointProcessLimit.lean)) |
| Lemma 3.5 (`lemma:equiExp2`, `e:ave.cond`) | `tendsto_avg_cond_exp_neg`, `tendsto_uncond_ratio_exp_neg` ([LimitCriteria.lean](Papers/arxiv_2506_10256/LimitCriteria.lean)) |
| Lemma 6.1 (`lemma:Concentration`) | `prokhorov_concentration_finset`, `prokhorov_concentration_tsum` ([SeriesConcentration.lean](Papers/arxiv_2506_10256/SeriesConcentration.lean)) |
