# Formalization of arXiv:2503.12775 — *A study of the Antlion Random Walk*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Akihiro Narimatsu and Tomoki Yamagami, *A study of the Antlion Random Walk* ([arXiv:2503.12775v3](https://arxiv.org/abs/2503.12775v3))
- **Source**: `00_paper_antlion.tex`
- **Root umbrella**: `Papers/arxiv-2503.12775.lean` (`Papers.arxiv_2503_12775`)
- **Reused foundations**:
  - `Mathlib.Probability.{CDF,ProductMeasure,Independence.InfinitePi}`, `Mathlib.Probability.Distributions.{Bernoulli,Gaussian.Real,Binomial}`, `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`, `Mathlib.Analysis.Real.Pi.Bounds`
  - `TauCeti.Probability.Moments.Variance` (`variance_weighted_coordinate_sum`), `TauCeti.Probability.Distributions.Binomial.Basic`, `TauCeti.Probability.Distributions.Gaussian.{Basic,Cdf,Moments,PolynomialMemLp}`, `TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf`
- **`PaperLib` modules added**: None (all required probability, moment, CDF, and measure-theoretic machinery is already present in `Mathlib` and `TauCeti`).
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements and omitted boundary conditions found in
`00_paper_antlion.tex` (*A study of the Antlion Random Walk*,
Akihiro Narimatsu and Tomoki Yamagami) are documented below:
(1) exact source location, (2) mathematical explanation of the counterexample, (3) compiling Lean 4
counterexample satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Missing $0 < p < 1$ hypothesis in Section 3.3 (Proposition 3.4 and Theorem 3.5)

1. **Source location**: `00_paper_antlion.tex`, Section 2.1 (line 160, fixing $p \in [0, 1]$), Section 3 preamble (line 316, imposing only $\alpha \in (0, 1)$), Section 3.3 Proposition 3.4 (lines 507–513), and Theorem 3.5 (lines 545–547).
2. **Counterexample explanation**: Because Section 2.1 allows $p \in [0, 1]$ and Section 3 only adds $\alpha \in (0, 1)$ without restricting $p$ to $(0, 1)$, the boundary values $p = 0$ and $p = 1$ remain admissible. At $p = 0$, every increment satisfies $\xi_s = 1$ almost surely, so $X_t \ge 0$ almost surely for every $t \ge 0$. Consequently, no negative number $x < 0$ is reachable: in particular, $-1 / (1 - \alpha)$ fails reachability (and hence is not a lower bound in the paper's sense of Proposition 3.4), and at $\alpha = 1 / 2$ the point $-1 \in [-2, 2]$ is unreachable, giving a counterexample to Theorem 3.5 for $\alpha \ge 1 / 2$. Symmetrically, at $p = 1$, $X_t \le 0$ almost surely and no positive point is reachable. Adding the non-degeneracy hypothesis $0 < p$ for the lower bound, $p < 1$ for the upper bound, and $0 < p < 1$ for both Proposition 3.4 and the dense-reachability half of Theorem 3.5 restores unconditional validity.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2503.12775/ReachabilityAndResidence.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.erratum_supinf_endpoint_p_zero`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.erratum_phase_p_zero`
4. **Sharp amended theorems** (`Papers/arxiv-2503.12775/ReachabilityAndResidence.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.arw_isArwUpperBound` and `Papers.arxiv_2503_12775.ProbabilityTheory.arw_upperBound_unique` (sharp $(p : \mathbb{R}) < 1$)
   - `Papers.arxiv_2503_12775.ProbabilityTheory.arw_isArwLowerBound` and `Papers.arxiv_2503_12775.ProbabilityTheory.arw_lowerBound_unique` (sharp $0 < (p : \mathbb{R})$)
   - `Papers.arxiv_2503_12775.ProbabilityTheory.prp_supinf`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.thm_phase_ge_half`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.thm_phase`

---

### 2. Dropped $(1 + \alpha)$ factor in the tail bound Eq. (3.26) (Theorem 3.7 proof) and Section 4 CvM lower limit

1. **Source location**: `00_paper_antlion.tex`, Section 3.5, proof of Theorem 3.7, display before Eq. (3.26) and Eq. (3.26) itself (lines 707–716), plus Section 4 exterior-of-support lower bound (lines 762–765).
2. **Counterexample explanation**: The standardized variable is explicitly defined on line 672 as
   $$A_t^{(\alpha)} := \sqrt{\frac{1 - \alpha^2}{1 - \alpha^{2t}}} X_t.$$
   In line 708, however, the proof drops the exponent $2$ on $\alpha$ in the numerator (losing the factor $1 + \alpha$ from $1 - \alpha^2 = (1 - \alpha)(1 + \alpha)$), writing $\sqrt{(1 - \alpha) / (1 - \alpha^{2t})} X_t$ instead and concluding Eq. (3.26):
   $$\mathbb{P}\!\left(A_t^{(\alpha)} < -\frac{1}{\sqrt{1 - \alpha}}\right) = 0.$$
   For $\alpha = 1 / 2$ and $t = 3$ on the canonical symmetric ARW ($p = 1 / 2$), the all-negative prefix $(\xi_1, \xi_2, \xi_3) = (-1, -1, -1)$ has probability $2^{-3} = 1 / 8 > 0$ and evaluates to
   $$X_3 = -\frac{7}{4}, \qquad A_3^{(1/2)} = \sqrt{\frac{16}{21}} \cdot \left(-\frac{7}{4}\right) = -\sqrt{\frac{7}{3}} < -\sqrt{2} = -\frac{1}{\sqrt{1 - 1/2}}.$$
   Thus $\mathbb{P}(A_3^{(1/2)} < -1 / \sqrt{1 - 1/2}) \ge 1 / 8 > 0$, providing a counterexample to Eq. (3.26) and showing that $(-\infty, -1 / \sqrt{1 - \alpha})$ is **not** exterior to the support of $A_t^{(\alpha)}$ (so the "exterior of the support" justification for the integration limit $-1 / \sqrt{1 - \alpha}$ in Section 4, lines 762–765, does not apply as written). Using the exact factor $1 - \alpha^2 = (1 - \alpha)(1 + \alpha)$ gives the sharp uniform envelope
   $$\left|A_t^{(\alpha)}\right| \le \sqrt{\frac{1 + \alpha}{1 - \alpha}}, \qquad \mathbb{P}\!\left(A_t^{(\alpha)} < -\sqrt{\frac{1 + \alpha}{1 - \alpha}}\right) = 0,$$
   which establishes Theorem 3.7 and yields the repaired strict exterior-of-support CvM lower bound with limit $-\sqrt{(1 + \alpha) / (1 - \alpha)}$. Nevertheless, the literal numerical inequality written in Section 4 (with upper integration limit $-1 / \sqrt{1 - \alpha}$) **is** unconditionally true for the symmetric ARW ($p = 1 / 2$) across all $\alpha \in (0, 1)$ and $t > 0$, proved via a direct support-gap lower bound for $\alpha < 1 / 2$, a truncated-quartic fourth-moment Cauchy–Schwarz comparison on $[3 / 10, 93 / 100]$, and an asymptotic tail comparison on $[93 / 100, 1)$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2503.12775/GaussianDeviation.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.erratum_susono_counterexample`
4. **Sharp amended theorems & literal Section 4 verification** (`Papers/arxiv-2503.12775/{Defs,GaussianDeviation,GaussianTail,QuarticComparison,CvmLowerBound}.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.IsAntlionRandomWalk.ae_abs_arwStandardized_le_time`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.IsAntlionRandomWalk.ae_abs_arwStandardized_le`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.not_tendsto_map_arwStandardized_gaussianReal` and `Papers.arxiv_2503_12775.ProbabilityTheory.thm_weakconv`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral` (repaired exterior-of-support theorem for all $p \in [0, 1]$)
   - `Papers.arxiv_2503_12775.ProbabilityTheory.arw_gap_cvmDist_ge` and `Papers.arxiv_2503_12775.ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral_symm` (unconditional literal $-1 / \sqrt{1 - \alpha}$ lower bound for $p = 1 / 2$)

---

### 3. Weak convergence alone does not imply CvM convergence $D(U_t, Z) \to 0$ (Section 3.5 post-Theorem 3.7 remark)

1. **Source location**: `00_paper_antlion.tex`, Section 3.5, lines 717–718: *"By the definition of weak convergence, note that if a random variable $U$ depending on time $t$ weakly converges to $Z$, then $D(U, Z)$ must converge to $0$."*
2. **Counterexample explanation**: Because the Cramér–von Mises distance $D(U_t, Z) = \int_{-\infty}^{\infty} (F_{U_t}(u) - \Phi(u))^2\,\mathrm{d}u$ integrates over all of $\mathbb{R}$ (not merely a bounded interval), weak convergence $U_t \Rightarrow Z$ (pointwise convergence of CDFs at continuity points) does not by itself control the $L^2(\mathbb{R})$ tails. Define the sequence of probability measures
   $$\mu_t = \left(1 - \frac{1}{t + 2}\right)\mathcal{N}(0, 1) + \frac{1}{t + 2}\delta_{-\exp(t + 2)} \qquad (t \in \mathbb{N}).$$
   Then $\mathrm{cdf}(\mu_t)(u) \to \Phi(u)$ everywhere, so $\mu_t \Rightarrow \mathcal{N}(0, 1)$, yet on $[-\exp(t + 2), 0]$ we have $\mathrm{cdf}(\mu_t)(u) - \Phi(u) \ge \frac{1}{2(t + 2)}$, giving
   $$D(\mu_t, \mathcal{N}(0, 1)) \ge \frac{e^{t+2}}{4(t+2)^2} \ge \frac{t + 2}{24} \ge \frac{1}{12} \qquad (\forall t \in \mathbb{N}),$$
   so $D(\mu_t, \mathcal{N}(0, 1))$ does not converge to $0$. Under the additional tail-control hypothesis that the first moments $\int_{\mathbb{R}} |x|\,\mathrm{d}\mu_t(x)$ are eventually uniformly bounded (which holds automatically for bounded-support processes such as $A_t^{(\alpha)}$), Markov's inequality yields an integrable $(1 + u^2)^{-1}$ envelope and $D(\mu_t, \nu) \to 0$ does follow.
3. **Compiling Lean counterexample** (`Papers/arxiv-2503.12775/GaussianDeviation.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.cvmCounterexampleMeasure`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.erratum_weakConv_not_tendsto_cvmDist_zero`
4. **Sharp amended theorem & ARW application** (`Papers/arxiv-2503.12775/GaussianDeviation.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd`
   - `Papers.arxiv_2503_12775.ProbabilityTheory.arwStandardized_not_tendsto_cvmDist_zero`

---

### 4. Collision time index ($t = 2$ instead of $t = 3$) in Section 4's golden-ratio path-uniqueness counterexample

1. **Source location**: `00_paper_antlion.tex`, Section 4, lines 726–730: *"A counterexample for the path uniqueness is given by $\alpha = (-1+\sqrt{5})/2$; then $(\xi_1, \xi_2, \xi_3) = (1, 1, -1)$ and $(-1, -1, 1)$ has the same arrival point at $t=2$ since this $\alpha$ is a root of a $\lambda$'s polynomial $\lambda^2 + \lambda - 1$."*
2. **Counterexample explanation**: At $t = 2$, $X_2 = \alpha \xi_1 + \xi_2$ depends only on $(\xi_1, \xi_2)$: the prefix $(1, 1)$ yields $\alpha + 1 > 0$ while $(-1, -1)$ yields $-\alpha - 1 < 0$, which are distinct. Because $\alpha^2 + \alpha - 1 = 0$, the exact collision at position $0$ occurs at time $t = 3$:
   $$X_3 = \alpha^2 \xi_1 + \alpha \xi_2 + \xi_3 = \begin{cases} \alpha^2 + \alpha - 1 = 0, & (\xi_1, \xi_2, \xi_3) = (1, 1, -1), \\ -(\alpha^2 + \alpha - 1) = 0, & (\xi_1, \xi_2, \xi_3) = (-1, -1, 1). \end{cases}$$
3. **Compiling Lean counterexample** (`Papers/arxiv-2503.12775/MomentsAndUniqueness.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.erratum_goldenRatio_collision_ne_at_two`
4. **Amended theorem** (`Papers/arxiv-2503.12775/MomentsAndUniqueness.lean`):
   - `Papers.arxiv_2503_12775.ProbabilityTheory.goldenRatio_pathUniqueness_counterexample` (proving $0 < \alpha < 1$, distinct paths collapsing to $0$ at $t = 3$, and strictly positive probability via both prefixes on the canonical walk).

---

### Notes on Proof-Level & Scope Clarifications (Statement Unchanged)

- **Section 3.4, Proof of Proposition 3.6 ($\xi_t = -1$ inequality sign, line 635)**: For $1/2 < \alpha < 1$ and $\alpha^t - 2\alpha + 1 > 0$, lines 632–636 write $X_t \ge \xi_t - \frac{\alpha - \alpha^t}{1 - \alpha}$ for both signs of $\xi_t$, producing the *lower* bound $(-1 + \alpha^t)/(1 - \alpha)$ when $\xi_t = -1$, which does not yield $X_t < 0$. Reversing the triangle bound for $\xi_s = -1$ gives the required *upper* bound $X_s \le -(\alpha^s - 2\alpha + 1)/(1 - \alpha) < 0$ for every $1 \le s \le t$ (since $\alpha^s \ge \alpha^t$). The proposition statement (`Papers.arxiv_2503_12775.ProbabilityTheory.prp_positive`, `Papers.arxiv_2503_12775.ProbabilityTheory.prp_positive_of_geom`, `Papers.arxiv_2503_12775.ProbabilityTheory.prp_positive_le_half`) holds in full without additional hypotheses, and `Papers.arxiv_2503_12775.ProbabilityTheory.prp_positive_gt_half_counterexample` shows the condition $\alpha^t - 2\alpha + 1 > 0$ is sharp at $\alpha = 3 / 4$, $p = 1 / 2$, $t = 3$.
- **Section 3.2, Scope of Proposition 3.2 (line 449)**: Proposition 3.2 states $\alpha \in \mathbb{Q}$ under Section 3's standing assumption $\alpha \in (0, 1)$ (line 316). `Papers.arxiv_2503_12775.ProbabilityTheory.prp_pathuniq` enforces $0 < (\alpha : \mathbb{R}) < 1$, while `Papers.arxiv_2503_12775.ProbabilityTheory.arwSignSum_injective_of_rat` proves injectivity across all $\alpha \in \mathbb{Q} \setminus \{0, 1, -1\}$ and `Papers.arxiv_2503_12775.ProbabilityTheory.arw_alpha_zero_two_collision` witnesses non-injectivity at $\alpha = 0$.

## Source & Attribution

- **Title**: *A study of the Antlion Random Walk*
- **Author(s)**: Akihiro Narimatsu, Tomoki Yamagami
- **Copyright**: Copyright © 2025 Akihiro Narimatsu, Tomoki Yamagami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12775v3 (`arXiv:2503.12775v3`); DOI: https://doi.org/10.1088/1742-5468/ae0560; Journal of Statistical Mechanics: Theory and Experiment, Vol. 2025, Art. No. 093407, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2503.12775v2` (CC BY 4.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **ARW Process, Canonical Product Realization & Core Infrastructure (`Defs.lean`)**:
   - Formalizes the Antlion Random Walk $X_0 = 0$, $X_t = \alpha X_{t-1} + \xi_t$ with i.i.d. generalized Rademacher steps $\xi_t \in \{-1, 1\}$ ($\mathbb{P}(\xi_t = -1) = p$, $\mathbb{P}(\xi_t = 1) = 1 - p$) via `IsAntlionRandomWalk` on an arbitrary measurable probability space $(\Omega, P)$.
   - Constructs a concrete non-vacuous infinite-product witness `canonArwWalk` on `(ℕ → ℝ, arwSeqMeasure p)` (`isAntlionRandomWalk_canonArwWalk`, `exists_antlionRandomWalk`) and a negative witness (`exists_not_isAntlionRandomWalk`), alongside the algebraic path-sum / sign-sum API (`arwPathSum`, `arwSignSum`, `arwSupport`), positive-side residence time (`arwPosResidenceTime`), standardized process (`arwStandardized`), reachability bounds (`IsArwReachable`, `IsArwUpperBound`, `IsArwLowerBound`), sharp envelope bounds (`ae_abs_arwStandardized_le`), and Cramér–von Mises distances (`measureCvmDist`, `approxCvmDist`, `asympCvmDist`).
2. **Small-Time Distributions, Expectation, Variance, Path Uniqueness & Golden Ratio (`MomentsAndUniqueness.lean`)**:
   - Proves exact atomic distributions at $t = 0, 1, 2$ (`arw_prob_zero`, `arw_prob_one`, `arw_two_atoms_distinct`, `arw_prob_two_distinct`), the $\alpha = 0$ collision (`arw_alpha_zero_two_collision`), and the $\alpha = 0$ i.i.d. step reduction (`arw_alpha_zero_eq_step`, `arw_alpha_zero_iIndepFun`, `arw_prob_two_alpha_zero`).
   - Proves square-integrability and closed-form expectation and variance for all $t \in \mathbb{N}$ (`prp_feature`, `prp_feature_integral`, `prp_feature_variance`, plus $\alpha = 1$ simple-RW limits `arw_integral_alpha_one`, `arw_variance_alpha_one`, subdiffusion monotonicity `arw_variance_subdiffusive`, and the $\alpha \to 1$ expansion `arw_variance_taylor_two`) using `TauCeti.Probability.variance_weighted_coordinate_sum`.
   - Proves coprime-divisor digit cancellation (`arwSignSum_injective_of_rat` for all $\alpha \in \mathbb{Q} \setminus \{0, 1, -1\}$), path uniqueness (`prp_pathuniq`, `prp_pathuniq_existsUnique`, `prp_pathuniq_ae`), exact support probability (`arw_prob_eq_of_support`), uniform distribution on the $2^t$ reachable positions when $p = 1 / 2$ (`cor_uniform`, `cor_uniform_real`, `ncard_arwSupport_of_rat`), and the Section 4 golden-ratio counterexample at $t = 3$ together with non-collision at $t = 2$ (`erratum_goldenRatio_collision_ne_at_two`, `goldenRatio_pathUniqueness_counterexample`).
3. **Reachability, Phase Transition at $\alpha = 1 / 2$ & Positive-Side Residence Time (`ReachabilityAndResidence.lean`)**:
   - Documents and witnesses the missing $0 < p < 1$ boundary condition at $p = 0$ (`erratum_supinf_endpoint_p_zero`, `erratum_phase_p_zero`) and establishes the unique reachability bounds $\sup X_t = 1 / (1 - \alpha)$ and $\inf X_t = -1 / (1 - \alpha)$ (`prp_supinf`).
   - Proves the reachability phase transition across $\alpha = 1 / 2$ (`thm_phase_lt_half`, `thm_phase_ge_half` via an inductive IFS contraction-covering construction, `thm_phase`).
   - Proves that the positive-side residence time $T_+(t)$ follows the binomial distribution $\mathrm{Bin}(t, 1 - p)$ whenever $0 < \alpha \le 1 / 2$ or $\alpha^t - 2\alpha + 1 > 0$ (`prp_positive_le_half`, `prp_positive_of_geom`, `prp_positive`) via `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli`, and shows sharpness of $\alpha^t - 2\alpha + 1 > 0$ at $\alpha = 3 / 4$, $p = 1 / 2$, $t = 3$ (`prp_positive_gt_half_counterexample`).
4. **Non-Gaussian Limit & Cramér–von Mises Tail Analysis (`GaussianDeviation.lean`)**:
   - Refutes the dropped-$(1 + \alpha)$ tail claim Eq. (3.26) at $\alpha = 1 / 2, t = 3$ (`erratum_susono_counterexample`) and proves non-weak-convergence of $A_t^{(\alpha)}$ to $\mathcal{N}(0, 1)$ for all $0 \le \alpha < 1$ (`not_tendsto_map_arwStandardized_gaussianReal`, `thm_weakconv`).
   - Proves explicit Riemann-sum error bounds (`abs_approxCvmDist_sub_setIntegral_le`), Riemann convergence (`tendsto_approxCvmDist_setIntegral`), $L^2(\mathbb{R})$ integrability of CDF differences under finite first moments (`integrable_cdf_sub_sq_of_integrable`), and truncated/iterated-limit convergence (`tendsto_setIntegral_Icc_cvmDist`, `tendsto_setIntegral_Icc_Ici_cvmDist`, `tendsto_setIntegral_Ici_cvmDist`).
   - Refutes the remark claiming weak convergence alone forces `measureCvmDist → 0` (`erratum_weakConv_not_tendsto_cvmDist_zero` via `cvmCounterexampleMeasure`), establishes the repaired convergence theorem under uniform first-moment control (`tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd`), proves `measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)` stays bounded away from $0$ (`arwStandardized_not_tendsto_cvmDist_zero`), and proves the repaired strict exterior-of-support lower bound with limit $-\sqrt{(1 + \alpha)/(1 - \alpha)}$ (`arwStandardized_cvmDist_gt_two_mul_integral`).
5. **Unconditional Section 4 Symmetric Cramér–von Mises Lower Bound (`GaussianTail.lean`, `QuarticComparison.lean`, `CvmLowerBound.lean`)**:
   - Establishes rational standard-normal Mills-ratio tail bounds, squared CDF tail integral estimates (`millsU`, `millsWStar`, `cdf_gaussianReal_neg_le_mul_millsU`, `two_mul_integral_cdf_gaussianReal_sq_le`), monotonicity of the quartic truncation factor (`quarticErrFactor`, `gaussianPDFReal_mul_quarticErrFactor_antitoneOn`), and central normal lower bounds (`cdf_gaussianReal_zero_one_sub_half_ge`) in `GaussianTail.lean`.
   - Proves the exact symmetric ARW fourth-moment recurrence (`arw_fourth_moment_eq`), standardized second and fourth moments (`arwStandardized_sq_integral_eq_one`, `arwStandardized_fourth_moment_le`), and truncated-quartic Cauchy–Schwarz Cramér–von Mises lower bound (`arwStandardized_cvmDist_ge_quartic_ratio`) in `QuarticComparison.lean`.
   - Combines a direct support-gap lower bound (`arw_gap_cvmDist_ge`), certified rational gap and quartic verification cells across $0 < \alpha \le 93 / 100$, and an asymptotic tail comparison on $[93 / 100, 1)$ to prove the literal Section 4 lower bound $2 \int_{-\infty}^{-1 / \sqrt{1 - \alpha}} \Phi(u)^2\,\mathrm{d}u < D(A_t^{(\alpha)}, Z)$ unconditionally for all symmetric ARWs (`(p : ℝ) = 1 / 2`, `0 < α < 1`, `t > 0`) in `arwStandardized_cvmDist_gt_two_mul_integral_symm` (`CvmLowerBound.lean`).

## Source-to-Lean Correspondence

| Paper Item (`00_paper_antlion.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Def. (Eqs. (2.1), (2.2), (2.6)) (lines 155–196) | `Defs.lean` | `IsAntlionRandomWalk`, `arwPathSum`, `arwSignSum`, `arwSupport`, `arwSeqMeasure`, `canonArwWalk`, `isAntlionRandomWalk_canonArwWalk`, `exists_antlionRandomWalk`, `IsAntlionRandomWalk.eq_arwPathSum` |
| Sec. 2.1, $t = 0, 1, 2$ probabilities, $\alpha = 0$ i.i.d. & collision (lines 171–190) | `MomentsAndUniqueness.lean` | `arw_prob_zero`, `arw_prob_one`, `arw_two_atoms_distinct`, `arw_prob_two_distinct`, `arw_alpha_zero_two_collision`, `arw_alpha_zero_eq_step`, `arw_alpha_zero_iIndepFun`, `arw_prob_two_alpha_zero` |
| Sec. 3.1, Proposition 3.1, subdiffusion & $\alpha \to 1$ (lines 320–355) | `MomentsAndUniqueness.lean` | `arw_integral_eq_sum`, `arw_variance_eq_sum`, `prp_feature_integral`, `prp_feature_variance`, `prp_feature`, `arw_integral_alpha_one`, `arw_variance_alpha_one`, `arw_variance_subdiffusive`, `arw_variance_taylor_two` |
| Sec. 3.2, Proposition 3.2, Corollary 3.3 (lines 449–488) | `MomentsAndUniqueness.lean` | `arwSignSum_injective_of_rat`, `prp_pathuniq_ae`, `prp_pathuniq_existsUnique`, `prp_pathuniq`, `arw_prob_eq_of_support`, `cor_uniform`, `cor_uniform_real`, `ncard_arwSupport_of_rat` |
| Sec. 3.3, Reachability definition (Eq. (3.12)), Proposition 3.4, Theorem 3.5 (lines 496–604) | `Defs.lean`, `ReachabilityAndResidence.lean` | `IsArwReachable`, `IsArwUpperBound`, `IsArwLowerBound`, `erratum_supinf_endpoint_p_zero`, `erratum_phase_p_zero`, `arw_isArwUpperBound`, `arw_isArwLowerBound`, `prp_supinf`, `thm_phase_lt_half`, `thm_phase_ge_half`, `thm_phase` |
| Sec. 3.4, $T_+(t)$ & Proposition 3.6 (lines 608–639) | `Defs.lean`, `ReachabilityAndResidence.lean` | `arwPosResidenceTime`, `prp_positive_of_geom`, `prp_positive_le_half`, `prp_positive`, `prp_positive_gt_half_counterexample` |
| Sec. 3.5, $A_t^{(\alpha)}$, asymptotic CvM (Eq. (3.25)), Theorem 3.7, left-tail bound Eq. (3.26), weak-conv remark (lines 672–718) | `Defs.lean`, `GaussianDeviation.lean` | `arwStandardized`, `IsAntlionRandomWalk.ae_abs_arwStandardized_le`, `IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`, `measureCvmDist`, `approxCvmDist`, `asympCvmDist`, `erratum_susono_counterexample`, `thm_weakconv`, `abs_approxCvmDist_sub_setIntegral_le`, `tendsto_approxCvmDist_setIntegral`, `tendsto_setIntegral_Icc_cvmDist`, `tendsto_setIntegral_Icc_Ici_cvmDist`, `tendsto_setIntegral_Ici_cvmDist`, `erratum_weakConv_not_tendsto_cvmDist_zero`, `tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd`, `arwStandardized_not_tendsto_cvmDist_zero` |
| Sec. 4, Golden-ratio collision ($t = 2$ vs $t = 3$), exterior & symmetric CvM lower bounds (lines 724–766) | `MomentsAndUniqueness.lean`, `GaussianDeviation.lean`, `GaussianTail.lean`, `QuarticComparison.lean`, `CvmLowerBound.lean` | `erratum_goldenRatio_collision_ne_at_two`, `goldenRatio_pathUniqueness_counterexample`, `arwStandardized_cvmDist_gt_two_mul_integral`, `arw_fourth_moment_eq`, `arwStandardized_fourth_moment_le`, `arwStandardized_cvmDist_ge_quartic_ratio`, `arw_gap_cvmDist_ge`, `arwStandardized_cvmDist_gt_two_mul_integral_symm` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2503.12775/Defs.lean` | 979 |
| `Papers/arxiv-2503.12775/MomentsAndUniqueness.lean` | 1,092 |
| `Papers/arxiv-2503.12775/ReachabilityAndResidence.lean` | 708 |
| `Papers/arxiv-2503.12775/GaussianDeviation.lean` | 1,237 |
| `Papers/arxiv-2503.12775/GaussianTail.lean` | 462 |
| `Papers/arxiv-2503.12775/QuarticComparison.lean` | 843 |
| `Papers/arxiv-2503.12775/CvmLowerBound.lean` | 996 |
| `Papers/arxiv-2503.12775.lean` | 136 |
| **Total (`Papers/arxiv-2503.12775*`)** | **6,453** |
