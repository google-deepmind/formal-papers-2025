# Formalization of *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan, **Testing Random Effects for Binomial Data** (`arXiv:2504.13977`; staged LaTeX source dated `2025-11-03` without an explicit version suffix in `SOURCE_LICENSE.txt`).

## Source & Attribution

- **Title**: *Testing Random Effects for Binomial Data*
- **Author(s)**: Lucas Kania, Larry Wasserman, Sivaraman Balakrishnan
- **Copyright**: Copyright © 2025 Lucas Kania, Larry Wasserman, Sivaraman Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13977 (`arXiv:2504.13977v3`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**:
  - **Section 2 & Appendices C–D**: Binomial random-effects mixing distributions `MixingDist := ProbabilityMeasure unitInterval`, expected fingerprints, $1$-Wasserstein minimax testing framework, quantile Chebyshev bounds, Le Cam lower bounds, total variation via $\chi^2$ (`Model.lean`, `TestingFramework.lean`).
  - **Section 3 & Appendices A, B, E**: Kravchuk polynomial orthogonality and divergence bounds (`Kravchuk.lean`), Wasserstein translation, Bobkov–Ledoux concentration, empirical coupling, and variance lower bound (`WassersteinTransport.lean`), Chebyshev-to-Bernstein coefficient bounds and Fejér–Korovkin uniform approximation (`ChebyshevBernstein.lean`, `PolyApproximation.lean`), Hahn–Banach / Riesz–Markov moment-matching duality and Kong–Valiant construction (`DualityMomentMatching.lean`), order-2 U-statistic multinomial $\ell_1$ test (`MultinomialL1.lean`), plug-in test, debiased Pearson $\chi^2$ test, two-point perturbation `twoPointHalf`, and global minimax rates (`GoodnessOfFit.lean`).
  - **Section 4 & Appendices F–G**: Random-to-fixed reduction, reflection symmetry, simple-null mean and debiased $\ell_2$ homogeneity tests, random-effects $1/n$ and fixed-effects small/medium/large-$p_0$ lower bounds, and repaired local minimax theorem (`HomogeneitySimpleUpper.lean`, `HomogeneitySimple.lean`).
  - **Section 5 & Appendix H (`H.1`–`H.2`)**: Conservative variance U-statistic oracle test, Hoeffding permutation Bennett inequality for $\hat\mu$, truncated $\hat\eta$ bounds, sample-split debiased Cochran's $\chi^2$ test (`truncatedTest`), composite lower bound, sample-range test (`rangeTest`), and restricted optimality for $t \lesssim \sqrt{n}$ (`HomogeneityCompositeOracle.lean`, `HomogeneityComposite.lean`).
  - **Section 6.1 & Appendices I–L**: Confidence set inversion (`invertedConfidenceSet_coverage`), goodness-of-fit modified Pearson/LRT/MLE/MOM procedures and unbiased moment estimator, varying-$t_i$ simple-null tests, and equal-$t$ and varying-$t_i$ finite-sample and asymptotic Cochran/$R_1$/$R_2$ composite homogeneity tests with finite-sample unbiasedness (`Applications.lean`). The accompanying simulation repository reference (Appendix I), Monte Carlo plot figures (Section 3.4 and Appendices J.1–J.3), and external empirical dataset tables (rosiglitazone meta-analysis in Section 6.1 and U.S. county voting counts in Appendix K) contain no further mathematical theorems or proofs beyond the procedures and mixing-distribution families formalized in `GoodnessOfFit.lean`, `DualityMomentMatching.lean`, `HomogeneitySimple.lean`, and `Applications.lean`.
  - **Errata verification and repairs**: Several source statements required mathematical repairs (`strict >` quantile rejection, $0 \le j \le t$ in `abstract_chi2_bound`, $t \ge 2$ and $\min$ instead of $\max$ in `random_effects_homogeneity_testing`, and the $t \lesssim \sqrt{n}$ regime for composite homogeneity); full details and concrete counterexamples on genuine carriers appear in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean).

## Module Map

| Paper Sections / Appendices | Lean Module | Key Contents |
| --- | --- | --- |
| Umbrella re-export | [`Papers/arxiv-2504.13977.lean`](Papers/arxiv_2504_13977/) | Publicly exports all 15 paper modules |
| Sec. 2, 3.1, 5 (`1`–`6`, `14`–`15`) | [`Model.lean`](Papers/arxiv_2504_13977/Model.lean) | `MixingDist`, moments, Bernstein basis, `marginalMeasure`, `w1Dist`, `w1DistToSet`, 1D CDF & Kantorovich duality |
| Sec. 2, 5, Apps. C–D | [`TestingFramework.lean`](Papers/arxiv_2504_13977/TestingFramework.lean) | `quantile`, `ValidTest`, risks, critical separations, `mean_difference_dominates_std`, `general_lb`, `lecam_lb`, $\chi^2$/TV tools |
| Sec. 3.2, 4, App. A | [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean) | `kravchuk`, `normKrawtchouk`, orthogonality, `tvbound`, `tvbound_ext`, `abstract_chi2_bound`, `chi2bound`, `bernstein_deviation`, 1st/2nd variances |
| Sec. 3.1, 3.4, 5, App. B | [`WassersteinTransport.lean`](Papers/arxiv_2504_13977/WassersteinTransport.lean) | `w1_translation_mixing`, `bobkovConstant`, empirical $W_1$ concentration and binomial coupling, `sq_le_mixingVar_of_le_w1DistToSet_pointMassSet` |
| Sec. 3.2, App. B (Proposition 3) | [`ChebyshevBernstein.lean`](Papers/arxiv_2504_13977/ChebyshevBernstein.lean) | `shiftedChebyshev`, `chebBernsteinCoeff`, Rababah & Vinayak saddle-point bounds, `prop_coeff_bound` |
| Sec. 3.2, App. B (Lemma 7) | [`PolyApproximation.lean`](Papers/arxiv_2504_13977/PolyApproximation.lean) | Fejér–Korovkin kernel, `uniform_approx_by_Bernstein`, `w1Dist_le_bernstein_witness` |
| Sec. 3.2 (Lemma 1) | [`MultinomialL1.lean`](Papers/arxiv_2504_13977/MultinomialL1.lean) | `debiasedChi2Stat`, `debiasedPearsonTest`, U-statistic variance decomposition, `multinomial_l1_rates` |
| Sec. 3.2, 3.4, App. E.2 (Corollary 2, Lemma 10) | [`DualityMomentMatching.lean`](Papers/arxiv_2504_13977/DualityMomentMatching.lean) | `approx_witness`, Hahn–Banach / Riesz–Markov `best_poly_approx`, `w1_max_distance`, `moment_matching_distributions` |
| Sec. 4.1, Apps. F, G.1 | [`HomogeneitySimpleUpper.lean`](Papers/arxiv_2504_13977/HomogeneitySimpleUpper.lean) | `reduction_ext`, `reduction`, `norm_ineq`, reflection symmetry, `meanTest`, `debiasedL2HomogTest`, `localMinimaxTest`, `t1_homogeneity`, `t2_homogeneity_truncated_p` |
| Sec. 4, App. G (`G.2`–`G.3`) | [`HomogeneitySimple.lean`](Papers/arxiv_2504_13977/HomogeneitySimple.lean) | `conditional_lb`, `randomEffects_lowerBound`, `critical_sep_lb_by_chi2`, `small_p0_lb`, `medium_p0_lb`, `large_p0_lb`, `random_effects_homogeneity_testing` |
| Sec. 3, App. E | [`GoodnessOfFit.lean`](Papers/arxiv_2504_13977/GoodnessOfFit.lean) | `pluginTest`, `plugin_test`, `fingerprint_test`, `globalMinimaxTest`, `globalMinimaxTest_rates`, `twoPointHalf`, `global_minimax_rates` |
| Sec. 5.1–5.2, App. H (`H.1.1`–`H.1.2`) | [`HomogeneityCompositeOracle.lean`](Papers/arxiv_2504_13977/HomogeneityCompositeOracle.lean) | `hatV`, `oracleTest`, `variance_hatV_le`, `rates_oracle_test_ub`, `hatMu`, `hatMu_bernstein_tail`, `hatEta`, `eta_bounds` |
| Sec. 5.1–5.2, App. H (`H.1.2`–`H.2`) | [`HomogeneityComposite.lean`](Papers/arxiv_2504_13977/HomogeneityComposite.lean) | Sample splitting, `truncatedTest`, `rates_truncated_test_ub`, `composite_minimax_lower_bound`, `rangeTest`, `rangeTest_disproves_n_inv_sqrt_rate`, `rates_oracle_test`, `rates_truncated_test` |
| Sec. 6.1, App. J.2, App. L (`L.1`–`L.3`) | [`Applications.lean`](Papers/arxiv_2504_13977/Applications.lean) | `invertedConfidenceSet_coverage`, GOF Pearson/LRT/MLE/MOM tests, varying-$t_i$ product law, finite-sample & asymptotic Cochran/$R_1$/$R_2$ & unbiased `varyingHatV`/`varyingHatMu` |
| Source discrepancy witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) | Formal counterexamples on canonical carriers for items in [Formalization Notes](#formalization-notes) |

## Main Formalized Results

- **Goodness-of-fit testing**: `plugin_test`, `multinomial_l1_rates`, `fingerprint_test`, `globalMinimaxTest_rates`, `globalMinimaxTest_large_t_rate`, and `global_minimax_rates`.
- **Simple-null homogeneity testing**: `reduction`, `randomEffects_lowerBound`, `t1_homogeneity`, `t2_homogeneity_truncated_p`, `small_p0_lb`, `medium_p0_lb`, `large_p0_lb`, and `random_effects_homogeneity_testing`.
- **Composite homogeneity testing**: `rates_oracle_test_ub`, `eta_bounds`, `rates_truncated_test_ub`, `composite_minimax_lower_bound`, `rangeTest_risk`, `rangeTest_disproves_n_inv_sqrt_rate`, `rates_oracle_test`, and `rates_truncated_test`.
- **Confidence sets & empirical/varying-$t_i$ procedures**: `invertedConfidenceSet_coverage`, `unbiasedMomentEst_expectation`, `exists_mleEstimator`, `exists_momEstimator`, `varyingHatV_expectation`, `varyingHatMu_expectation`, and `ValidTest` / `ValidVaryingTest` validity theorems for all finite-sample procedures in Appendices J.2 and L.

## Formalization Notes

Every entry below refers to the compiled LaTeX source `TestingRandomEffects.tex` (`arXiv:2504.13977`, dated `2025-11-03` in `SOURCE_LICENSE.txt`; no explicit version tag appears in staged source metadata). Each substantive item has a compiling Lean 4 counterexample on genuine canonical paper carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) and a repaired statement proved under standard Lean axioms across the corresponding modules.

---

### 1. Substantive Mathematical Errata (with Compiling Lean Counterexamples)

### 1.1 Unnormalized uniform Bernstein approximation (Lemma 7, Section 3.2)
- **Source claim**: States for arbitrary $f \in \operatorname{Lip}_1[0,1]$ and $k = \sqrt{t}$ that there exist Bernstein coefficients $c_k \in \mathbb{R}^{t+1}$ with $\lVert c_k \rVert_\infty \le 1$ and $\sup_{x \in [0,1]} |f(x) - \sum_{j=0}^t c_{j,k} B_{j,t}(x)| \le 2 / \sqrt{t}$ (and likewise writes $|f(j/t)| \le j/t$ in the proof).
- **Discrepancy**: Adding a constant offset preserves the $1$-Lipschitz property while shifting $\sup_{[0,1]} |f|$, so $\lVert c_k \rVert_\infty \le 1$ can fail unless $f$ is normalized at a basepoint (e.g., $f(1/2) = 0$ or subtracting $f(1/2)$).
- **Counterexample**: [`erratum_uniform_approx_by_Bernstein_unnormalized`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $t = 4$, $k = 2$, and $f(x) = 3$ on `unitInterval`, where every degree-$4$ Bernstein polynomial with $|c_j| \le 1$ is bounded by $1$ on $[0, 1]$, forcing uniform error $\ge 2 > 1 = 2/\sqrt{4}$.
- **Repaired formalization**: `uniform_approx_by_Bernstein` (assuming $f(1/2) = 0$, yielding $\lVert c_k \rVert_\infty \le 1$) and shift-normalized `uniform_approx_by_Bernstein_sub_mid` in [`PolyApproximation.lean`](Papers/arxiv_2504_13977/PolyApproximation.lean).

### 1.2 Omitted $j = 0$ index in $\chi^2$ moment bound (Lemma 4, Appendix A.2)
- **Source claim**: Assumes $E_{u \sim \pi_0}[B_{j,t}(u)] \ge C^{-1} B_{j,t}(p)$ only for $1 \le j \le t$ and concludes $\chi^2(P_{\pi_0}, P_{\pi_1}) \le C \cdot M_p(\pi_1, \pi_0)$ (while the proof places $P_{\pi_0}$ in the denominator, corresponding to $\chi^2(P_{\pi_1}, P_{\pi_0})$ as written in the subsequent $\chi^2$ bound).
- **Discrepancy**: In the proof's $\chi^2$ expansion, the sum starts at $j = 0$, so omitting $j = 0$ allows $P_{\pi_0}(\{0\}) = 0 < P_{\pi_1}(\{0\})$, making `chiSqDiv (marginalMeasure 1 π₁) (marginalMeasure 1 π₀)` (and `chiSqDiv (marginalMeasure 1 π₀) (marginalMeasure 1 π₁)` when $P_{\pi_1}(\{1\}) = 0$) equal to $\top$.
- **Counterexample**: [`erratum_abstract_chi2_bound_missing_zero`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $t = 1$, $p = 1/2$, $C = 2$, $\pi_0 = \delta_1$, and $\pi_1 = \delta_0$: the condition holds on $\{1\}$, yet both `chiSqDiv (marginalMeasure 1 π₀) (marginalMeasure 1 π₁)` and `chiSqDiv (marginalMeasure 1 π₁) (marginalMeasure 1 π₀)` equal $\top$.
- **Repaired formalization**: `abstract_chi2_bound` and `abstract_chi2_bound_eq` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean) require the lower bound across all $0 \le j \le t$ (`Finset.Iic t`) for `chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)`.

### 1.3 Missing square root in extended total variation bound (Lemma 3, Appendix A.1)
- **Source claim**: Writes $\sqrt{p^t \wedge (1-p)^t} \cdot M_p(\pi_1, \pi_0) / 2 \le V(P_{\pi_1}, P_{\pi_0})$.
- **Discrepancy**: Both Lemma 2 and the proof of Lemma 3 carry $\sqrt{M_p(\pi_1, \pi_0)}$; without the square root the lower bound exceeds $1$ on separated point masses.
- **Counterexample**: [`erratum_tvbound_ext_missing_sqrt`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $p = 1/2$, $t = 2$, $\pi_1 = \delta_1$, $\pi_0 = \delta_0$, giving $M_{1/2}(\pi_1, \pi_0) = 8$ and unrooted LHS $2 > 1 \ge V(P_{\pi_1}, P_{\pi_0})$.
- **Repaired formalization**: `tvbound_ext` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean) uses `Real.sqrt (momentDist t p π₁ π₀) / 2` on both sides.

### 1.4 Middle Bernstein deviation bound (Proposition 2, Appendix A.2)
- **Source claim**: Claims for $p \in (0, 1/2]$ and $0 \le j \le t$ that
  $|B_{j,t}(u)/B_{j,t}(p) - 1| \le (1 + ((1-p)/p)^{j/t} |u - p| / (1 - p))^t - 1$.
- **Discrepancy**: In the proof of Proposition 2, Jensen's inequality is applied in reverse to the convex function $v \mapsto ((1-p)/p)^v$ for $(1-p)/p \ge 1$.
- **Counterexample**: [`erratum_bernstein_deviation_middle`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) (and `bernstein_deviation_middle_counterexample` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean)) witnesses $t = 3$, $j = 2$, $p = 1/9$, $u = 2/9$, where $|B_{2,3}(2/9)/B_{2,3}(1/9) - 1| = 5/2 > 19/8$.
- **Repaired formalization**: `bernstein_deviation` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean) proves the sharp bound $(1 + |u - p|/p)^j (1 + |u - p|/(1 - p))^{t - j} - 1 \le (1 + |u - p|/p)^t - 1$, from which `general_chi2_bound` follows directly.

### 1.5 Signed $\Delta$ in first Kravchuk variance bound (Remark 1, Appendix A.3)
- **Source claim**: Bounds $\operatorname{Var}_{X \sim \operatorname{Bin}(t, q)}[\tilde{K}_1(X, p, t)] \le \mu_p / t + \Delta / t - \Delta^2 / t$ where $\Delta = q - p$ (and similarly writes $d_1 / t$ in the mixture variance bound).
- **Discrepancy**: Since $(1 - 2p)\Delta$ can be positive when $p > 1/2$ and $\Delta < 0$, the upper bound requires $|\Delta|$ (and $\int |q - p|\, d\pi$ under mixing).
- **Counterexample**: [`erratum_kravchuk1_variance_signed_delta`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $t = 1$, $q = 1/4$, $p = 3/4$, giving variance $3/16 > -9/16$.
- **Repaired formalization**: `kravchuk1_variance_binomial_le` and `kravchuk1_variance_marginal_le` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean).

### 1.6 Missing factor of $2$ in second Kravchuk self-variance (Remark 2, Appendix A.3)
- **Source claim**: States $\operatorname{Var}_{X \sim \operatorname{Bin}(t, p)}[\tilde{K}_2(X, p, t)] = \mu_p^2 / ((t - 1)t)$.
- **Discrepancy**: Setting $q = p$ in the general binomial variance formula in Remark 2 gives $2 \mu_p^2 / ((t - 1)t)$ (twice the stated expression, and the general expansion carries the factor $2$ correctly).
- **Counterexample**: [`erratum_kravchuk2_variance_binomial_self_factor`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $t = 2$, $p = 1/2$, where the variance is $1/16 \ne 1/32$.
- **Repaired formalization**: `kravchuk2_variance_binomial_self` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean).

### 1.7 Second Kravchuk off-center variance upper bound (Remark 2, Appendix A.3)
- **Source claim**: Bounds $\operatorname{Var}_{X \sim \operatorname{Bin}(t, q)}[\tilde{K}_2(X, p, t)]$ using signed $\Delta$, $\Delta^3$ and coefficient $2(1/t^2 + \mu_p/t)$ on $\Delta^2$.
- **Discrepancy**: Bounding $(1 - 2p)\Delta$ and $(1 - 2p)\Delta^3$ requires $|\Delta|$ and $|\Delta|^3$, and since $2 / ((t - 1)t) \le 4 / t^2$ for $t \ge 2$, the constant part of the $\Delta^2$ coefficient is $4 / t^2$ rather than $2 / t^2$, giving $4(1/t^2 + \mu_p/t)\Delta^2$.
- **Counterexample**: [`erratum_kravchuk2_variance_quad_coeff`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $t = 2$, $q = 1/4$, $p = 1/2$, where the stated expression equals $-13/256 < 15/256$.
- **Repaired formalization**: `kravchuk2_variance_binomial_le` and `kravchuk2_variance_marginal_le` in [`Kravchuk.lean`](Papers/arxiv_2504_13977/Kravchuk.lean).

### 1.8 Missing factor of $1/2$ in extended random-to-fixed reduction (Lemma 11, Appendix F)
- **Source claim**: Claims $W_1(\tilde\pi, \pi_0) \ge \epsilon$ with probability at least $1 - \delta$ whenever $W_1(\pi, \pi_0) \ge \epsilon \ge C_\delta [J(\pi_0)/\sqrt{n} + 1/n]$.
- **Discrepancy**: The proof and the specialized statement in Section 4.1 prove $W_1(\tilde\pi, \pi_0) \ge \epsilon / 2$. At $W_1(\pi, \delta_0) = \epsilon$ with a symmetric two-point mixing distribution, $\mathbb{P}(W_1(\tilde\pi, \delta_0) \ge \epsilon)$ can be $1/2$ for odd $n$, below $1 - \delta$ whenever $\delta < 1/2$.
- **Counterexample**: [`erratum_reduction_ext_missing_half`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses $\delta = 1/4$, $p_0 = 0$, $n = 385$, $\epsilon = 192/385$, and $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{384/385}$, where every hypothesis holds yet $P(W_1(\tilde\pi, \delta_0) \ge \epsilon) = 1/2 < 3/4 = 1 - \delta$.
- **Repaired formalization**: `reduction_ext` and `reduction` in [`HomogeneitySimpleUpper.lean`](Papers/arxiv_2504_13977/HomogeneitySimpleUpper.lean) conclude `ε / 2 ≤ w1Dist (empiricalMixingMeasure p) π₀`.

### 1.9 One-sided mean test at $p_0 = 1$ or negative first-moment shifts (Section 4.1, Lemma 12)
- **Source claim**: Defines the mean test one-sided as $I(T_{1, p_0}(X) > q_\alpha(P_{\pi_0}, T_{1, p_0}))$ and states in Lemma 12 that $W_1(\tilde\pi, \delta_{p_0}) \ge \epsilon/2$ together with $p_0 \lesssim \epsilon$ implies $d_1(\tilde\pi, p_0) \gtrsim \epsilon$.
- **Discrepancy**: Near $p_0 = 1$, deviations shift the mean downward ($d_1 < 0$), so the one-sided upper-tail statistic $T_{1, p_0}$ can fail completely while a two-sided statistic $|T_{1, p_0}|$ detects deviations near both endpoints $0$ and $1$. (Lemma 12 also relies on $p_0 \le \epsilon/8$ near $0$ or symmetry via $p \mapsto 1 - p$ near $1$.)
- **Counterexample**: [`erratum_meanTestRaw_negative_d1`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) (via `meanTestRaw_risk_one_at_one` in [`HomogeneitySimpleUpper.lean`](Papers/arxiv_2504_13977/HomogeneitySimpleUpper.lean)) proves that `meanTestRaw n t 1 α` is valid at level $\alpha$ yet has Type II error `1` at separation $\epsilon = 1$ for all $n \ge 1, t \ge 1$, and $0 < \alpha < 1$.
- **Repaired formalization**: `meanTest` (using `|kravchuk1Stat n t (p₀ : ℝ) x|`) and `t1_homogeneity` in [`HomogeneitySimpleUpper.lean`](Papers/arxiv_2504_13977/HomogeneitySimpleUpper.lean).

### 1.10 Local homogeneity rate: $\min$ vs. $\max$ and $t = 1$ degeneracy (Theorem 4, Section 4.1)
- **Source claim**: In the $t \lesssim \sqrt{n}$ regime of the local homogeneity theorem, writes
  $\epsilon_*(n, t, \pi_0) \asymp \max(1/n, \mu_{p_0}, \mu_{p_0}^{1/2} / (t^{1/2} n^{1/4}))$, without explicitly excluding $t = 1$.
- **Discrepancy**:
  1. At $t = 1$, $P_{\pi}$ only identifies the first moment $m_1(\pi)$, so any distribution with mean $1/2$ is indistinguishable from $\delta_{1/2}$: $\epsilon_*(n, 1, \delta_{1/2}) \ge 1/2$ for every $n$.
  2. The second and third terms must be combined by $\min(\mu_{p_0}, \mu_{p_0}^{1/2} / (t^{1/2} n^{1/4}))$ rather than $\max$ (matching the piecewise regime split); under $\max$, at $p_0 = 1/2$ the rate would stay $\ge \mu_{1/2} = 1/4$ as $n \to \infty$.
- **Counterexample**: [`erratum_random_effects_homogeneity_max_and_t1`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses both: at $t = 1$ and $p_0 = 1/2$, $\frac{1}{2}(\delta_0 + \delta_1)$ gives `marginalMeasure 1 = marginalMeasure 1 (diracMixing halfPoint)` and `w1Dist = 1/2`, forcing $1/2 \le \operatorname{localCriticalSeparation} n\, 1\, \alpha\, \beta\, (\delta_{1/2})$ for all $n$; at $t = 2$ and $p_0 = 1/2$, $\operatorname{localCriticalSeparation} n\, 2\, (1/4)\, (1/4)\, (\delta_{1/2}) < c \cdot \mu_{1/2}$ for every $c > 0$ and large $n$.
- **Repaired formalization**: `random_effects_homogeneity_testing` in [`HomogeneitySimple.lean`](Papers/arxiv_2504_13977/HomogeneitySimple.lean) assumes $2 \le t$ and proves the exact rate `max (1 / n) (min μ_{p₀} (√(μ_{p₀}) / (√t · n^{1/4})))`, simplifying to `max (1 / n) (√(μ_{p₀}) / (√t · n^{1/4}))` when $\sqrt{n} \le t$.

### 1.11 Composite homogeneity minimax rate for large $t$ (Lemma 22, Sections 5.1–5.2)
- **Source claim**: States $\epsilon_*(n, t, S) \gtrsim \max(n^{-1/2}, t^{-1/2} n^{-1/4})$ unconditionally in $t$, and hence claims unconstrained optimality $\epsilon_* \asymp \max(n^{-1/2}, t^{-1/2} n^{-1/4})$ for `oracleTest` and `truncatedTest`; the large-$t$ proof writes the $\chi^2$ bound as $\frac{1}{4 \cdot 2^n}[(1 - 2\gamma)^n + (1 + 2\gamma)^n]$.
- **Discrepancy**:
  1. In the Ingster–Suslina identity (Appendix H.2), `+ 1` is omitted on the left-hand side ($\chi^2 + 1$ vs. $\chi^2$), and the factor $(1 / (1/2 \mp \gamma))^n = 2^n / (1 \mp 2\gamma)^n$ is inverted to $(1 \mp 2\gamma)^n / 2^n$, replacing an expression bounded below by $2^{n-1}$ with one that decays exponentially in $n$.
  2. When $t$ grows much faster than $n \log n$, the composite problem actually becomes *easier* than $n^{-1/2}$: the sample-range test `rangeTest` separates point masses at rate $O(1/n + \sqrt{\log(2n/\alpha)/t})$, which drops strictly below any multiple of $n^{-1/2}$ when $t \gg n \log(n/\alpha)$. (Intuitively, $\tilde\pi$ concentrates on a single point mass under $H_0$, so empirical spread scales as $\sqrt{\log(n/\alpha)/t}$, whereas under $H_1$ the spread scales as $W_1(\pi, S)$ up to $1/n$ sampling noise.)
- **Counterexample**: [`erratum_global_minimax_rates_homogeneity_large_t`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) witnesses both: `rangeTest_disproves_n_inv_sqrt_rate` constructs $(n, t)$ with $n \ge 1, t \ge 2$ making `compositeCriticalSeparation n t α β pointMassSet` strictly smaller than any positive multiple of $\max(n^{-1/2}, t^{-1/2} n^{-1/4})$, and proves the lower bound $2^{n-1} \le \frac{1}{4}(1/(1/2 - \gamma))^n + \frac{1}{4}(1/(1/2 + \gamma))^n$ for all $n \ge 1$ and $\gamma \in (0, 1/2)$.
- **Repaired formalization**: `composite_minimax_lower_bound` proves the sound global lower bound `max (1 / n) (1 / (√t · n^{1/4}))`, `rangeTest_risk` establishes the $1/n + \sqrt{\log(2n/\alpha)/t}$ upper bound, and `rates_oracle_test` and `rates_truncated_test` prove minimax optimality of both tests on the regime $t \le K \sqrt{n}$ ([`HomogeneityComposite.lean`](Papers/arxiv_2504_13977/HomogeneityComposite.lean)).

### 1.12 Auxiliary proof-step and notation discrepancies (Section 5, Appendix E.2, Appendix G.2)
- **Source claims**:
  1. Section 5 writes $W_1(\pi, S) = \sup_{s \in S} W_1(\pi, s)$ while calling it the shortest distance and using $\inf$/$\min$ elsewhere.
  2. In the medium-$t$ lower bound proof (Appendix E.2), $\binom{t}{m}$ is bounded by $\binom{t}{L+1}$ for $L + 1 \le m \le t$.
  3. In the random-effects $1/n$ lower bound proof (Appendix G.2), the text writes the union $A = \bigcup_{i=1}^n \{p_i = p_0\}$, omits $/n$ in $(1 - C_\alpha)^n$, and asserts strict inequality $(1 - C_\alpha / n)^n - \alpha > \beta$.
- **Discrepancy**: (1) $\sup_{s \in S} W_1(\delta_0, s) = 1 \ne 0$; (2) $\binom{t}{m}$ increases up to $m = \lfloor t/2 \rfloor$, so $\binom{6}{1} < \binom{6}{2}$; (3) conditioning requires the intersection $\bigcap_{i=1}^n \{p_i = p_0\}$, and at $n = 1$ with $C_\alpha = 1 - (\alpha + \beta)$ one has $(1 - C_\alpha)^1 - \alpha = \beta$ rather than strict $> \beta$.
- **Counterexample**: [`erratum_gof_proof_steps`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) verifies all three assertions simultaneously.
- **Repaired formalization**: `w1DistToSet` uses `sInf` ([`Model.lean`](Papers/arxiv_2504_13977/Model.lean)); `globalCriticalSeparation_medium_t_lb` bounds $\binom{t}{m}$ via $t^m / ((L+1)!(L+1)^{m-L-1})$ ([`GoodnessOfFit.lean`](Papers/arxiv_2504_13977/GoodnessOfFit.lean)); `randomEffects_lowerBound` uses the intersection event and sets $c = (1 - (\alpha + \beta))/2$ ([`HomogeneitySimple.lean`](Papers/arxiv_2504_13977/HomogeneitySimple.lean)).

### 1.13 Weak $\ge$ quantile rejection on discrete nulls and zero-variance equality in Lemma 8 (Section 3.1, Appendices C, J.2, and L)
- **Source claim**: Defines upper-tail quantiles via $q_\alpha(P, T) = \inf\{u : P(T > u) \le \alpha\}$ together with weak exceedance $\psi = I(T \ge t)$ where $t = \sup_{P \in D_0} q_\alpha(P, T)$ (in the plug-in test of Section 3.1, Lemma 8 in Appendix C, and the test definitions in Appendices J.2 and L), claiming $\sup_{P \in D_0} P(\psi = 1) \le \alpha$, and assumes non-strict $t \le \inf_{P \in D_1} (E_P[T] - \sqrt{V_P[T]/\beta})$ in Lemma 8.
- **Discrepancy**:
  1. By right-continuity of $u \mapsto P(T > u)$, $q_\alpha(P, T)$ guarantees $P(T > q_\alpha(P, T)) \le \alpha$, whereas $P(T \ge q_\alpha(P, T))$ includes any point mass at $q_\alpha(P, T)$ and can equal $1 > \alpha$ on discrete binomial laws (such as `pluginStat` under $\pi_0 = \delta_0$).
  2. Once the test uses strict exceedance $I(T > t)$ to preserve Type I error control on discrete distributions, non-strict equality in Lemma 8 fails at the zero-variance boundary $V_P[T] = 0$, $t = E_P[T]$ (where $P(T \le t) = 1 > \beta$), whereas non-strict $\le$ remains valid whenever $V_P[T] > 0$ for all $P \in D_1$.
- **Counterexample**: [`erratum_weak_quantile_test_and_zero_variance`](Papers/arxiv_2504_13977/ErrataCounterexamples.lean) proves both: for every $n, t \ge 1$ and $\alpha \in (0, 1)$, under $P_0 = P_{\delta_0}^n$ the plug-in statistic $T = \hat{W}_1(X)$ satisfies $q_\alpha(P_0, T) = 0$ and $P_0(T \ge q_\alpha(P_0, T)) = 1 > \alpha$; and at $P_0 = P_1 = P_{\delta_0}^1$, non-strict separation $E[T] + \sqrt{V[T]/\alpha} \le E[T] - \sqrt{V[T]/\beta}$ holds with $0 \le 0$, yet $P_1(T \le q_\alpha(P_0, T)) = 1 > \beta$ for all $\alpha, \beta \in (0, 1)$.
- **Repaired formalization**: All quantile-based tests in [`TestingFramework.lean`](Papers/arxiv_2504_13977/TestingFramework.lean), [`GoodnessOfFit.lean`](Papers/arxiv_2504_13977/GoodnessOfFit.lean), and [`Applications.lean`](Papers/arxiv_2504_13977/Applications.lean) use strict exceedance `decide (T x > ...)`; `mean_difference_dominates_std` assumes strict `<` separation to cover zero-variance laws uniformly, and `mean_difference_dominates_std_of_pos_variance` proves the non-strict `≤` form whenever `∀ P ∈ D₁, 0 < variance T P`.

---

### 2. Additional Typographical and Proof-Step Repairs Applied Quietly

The following local typographical or proof-presentation issues in `TestingRandomEffects.tex` were also adjusted when formalizing the corresponding statements and proofs:

- **Marginal measure and expected fingerprint (Section 2)**: The summation index in the marginal measure display writes $j = 1$ instead of $j = 0$, and the expected fingerprint display prints $\binom{l}{v}$ for $\binom{l}{j}$ (`Model.lean`).
- **Chebyshev-to-Bernstein $\ell_1$–$\ell_2$ step (Proposition 3, Appendix B.3)**: The proof writes $\lVert a \rVert_1 \le \sqrt{k}\,\lVert a \rVert_2$ on the $(k + 1)$-dimensional vector $(a_0, \dots, a_k)$ (which has $\lVert a \rVert_1 \le \sqrt{k + 1}\,\lVert a \rVert_2$); however, the final bound $\lVert c \rVert_\infty \le \sqrt{k}(t + 1)e^{k^2/t}$ still holds for all $1 \le k < t$ because the binomial mode satisfies $B_{j,t}(j/t) \ge \sqrt{2}/(t + 1)$ for $0 < j < t$, absorbing the $\sqrt{(k+1)/k} \le \sqrt{2}$ factor (`prop_coeff_bound` in `ChebyshevBernstein.lean`).
- **Moment-matching support & absolute value (Section 3.3, Appendix E.2)**: The optimization display writes $E_{p \sim \pi_1}|p| - E_{p \sim \pi_0}|p|$ on $[1/2 - \delta, 1/2 + \delta]$ (where $|p| = p$ makes the difference vanish for $L \ge 1$), and the dual formulation drops $|X|$ in $E_{X \sim \pi_0}[X]$ and writes $l \le L$ for $1 \le l \le L$ (`DualityMomentMatching.lean`).
- **Plug-in variance step (Appendix E.1.2)**: The proof writes $\sqrt{\operatorname{Var}[T]} \le \sqrt{E[T^2]} \le E[T]$, reversing Jensen's inequality; `plugin_test` proves the same rate directly from the $L^2$ coupling and empirical $W_1$ variance bounds (`WassersteinTransport.lean`, `GoodnessOfFit.lean`).
- **Large-$t$ $\chi^2$ calculation (Appendix E.2)**: Computes $\chi^2(P_{\pi_1}, P_{\pi_0})$ rather than $\chi^2(P_{\pi_0}, P_{\pi_1})$ and omits the $1/2$ factor in $V \le \frac{1}{2}\sqrt{\chi^2}$ (`GoodnessOfFit.lean`).
- **Explicit constant in Lemma 12 & Lemma 13 (Appendix G.1)**: The proof of Lemma 12 writes $C^{1/2}$ instead of $C$ when squaring out Chebyshev's condition, leading to the $\beta^{-1/4} \vee \alpha^{-1/4}$ exponent, and Lemma 13 omits $\alpha$-dependence from $C / \beta^{1/2}$; `t1_homogeneity` and `t2_homogeneity` prove the existential rate statements `∃ C > 0` for fixed $(\alpha, \beta)$ (`HomogeneitySimpleUpper.lean`).
- **Corollary 1 (Section 4.1) & Lemma 16 (Appendix G.3)**: The single-draw $\chi^2$ threshold aligns $\chi^2(P_{\pi_1}, P_{\pi_0}) < \log(1 + 4 C_\alpha^2)/n$ with `chi2bound`, and Lemma 16 has coefficient $1$ rather than $1/4$ in front of $\binom{t}{m} a^m$ (`HomogeneitySimple.lean`).
- **Alternative variance of Cochran ratio (Appendix H.1.2)**: Bounding $\operatorname{Var}[R]$ by $(C_2 + C_1^2)\eta^{-2}\operatorname{Var}[\hat{V}]$ omits the denominator-variance contribution $E[\hat{V}]^2 \operatorname{Var}[\hat{\eta}^{-1}]$; `rates_truncated_test_ub` avoids variance of the ratio and derives the same upper rate by combining Markov's inequality on $\hat{\eta}$ (`eta_bounds`) with Chebyshev's inequality on $\hat{V}$ (`HomogeneityComposite.lean`).
- **Varying-$t_i$ U-statistic typos (Appendix L.2)**: The variance U-statistic display prints $\binom{Y_j}{2}$ for $\binom{X_j}{2}$ and $x_j$ for $X_j$ (`Applications.lean`).
