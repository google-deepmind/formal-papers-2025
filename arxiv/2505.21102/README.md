# Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of `arXiv:2505.21102v1` (`arXiv:2505.21102v1`).

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing Leighton P. Barnes, Alex Dytso, and H. Vincent Poor, *"Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss"*, `arXiv:2505.21102v1` (`arXiv:2505.21102v1`, 2025-05-27). None of these points affect the validity of the paper's main existence results (Theorem 1 and Corollary 1), which hold verbatim under their stated hypotheses.

---

### 1. Posterior Rate Factor in the Gamma Conditional Median Formula

- **Source location (`arXiv:2505.21102v1`)**: Section I, eq. (7) (`\label{eq:Conditional_median_poisson}`, `arxiv.tex` line 320), with prior density given in eq. (4) (`arxiv.tex` line 306).
- **Note**: For a $\mathrm{Gamma}(\theta, \alpha)$ prior with density $f_X(x) = \frac{\alpha^\theta}{\Gamma(\theta)} x^{\theta - 1} \mathrm{e}^{-\alpha x}$ ($x \ge 0$), eq. (7) writes
  $$\mathsf{med}(X \mid Y = y) = \frac{1}{\alpha} \gamma^{-1}\!\left(\frac{1}{2}, \theta + y\right),$$
  where $\gamma^{-1}(\cdot, \theta + y)$ denotes the inverse of the regularized lower incomplete gamma function (the unit-rate $\mathrm{Gamma}(\theta + y, 1)$ quantile). Multiplying the prior density $x^{\theta - 1} \mathrm{e}^{-\alpha x}$ by the Poisson likelihood $x^y \mathrm{e}^{-x} / y!$ updates the exponential rate parameter from $\alpha$ to $\alpha + 1$, so the posterior law $P_{X \mid Y = y}$ is $\mathrm{Gamma}(\theta + y, \alpha + 1)$ and the scale factor in front of $\gamma^{-1}\!\left(\frac{1}{2}, \theta + y\right)$ is $\frac{1}{\alpha + 1}$ rather than $\frac{1}{\alpha}$. (Indeed, the numerical plot in Fig. 1, `median_posson_gamma_error.tex` line 34, evaluates $\mathsf{med}(X \mid Y = 0) - \mathbb{E}[X \mid Y = 0]$ at $a = b = \frac{1}{2}$, i.e., $\theta = \alpha = 1$, to $-0.1534264\ldots = \frac{\ln 2}{2} - \frac{1}{2}$, matching the denominator $\alpha + 1 = 2$.)
- **Lean counterexample**: `Papers.arxiv_2505_21102.poissonCondMedian_gammaMeasure_one_one_zero_ne` (`Papers/arxiv_2505_21102/ChannelMedian.lean`) verifies on `ProbabilityTheory.gammaMeasure 1 1` at $y = 0$ that `poissonCondMedian (gammaMeasure 1 1) 0 = Real.log 2 / 2`, which is distinct from `(1 : ℝ)⁻¹ * TauCeti.inverseRegularizedGamma (1 + 0) (1 / 2) = Real.log 2`.
- **Amended Lean statement**: `Papers.arxiv_2505_21102.poissonCondMedian_gammaMeasure` (`Papers/arxiv_2505_21102/ChannelMedian.lean`) proves
  `poissonCondMedian (ProbabilityTheory.gammaMeasure θ α) y = TauCeti.inverseRegularizedGamma (θ + y) (1 / 2) / (α + 1)`
  for all $\theta > 0$, $\alpha > 0$, and $y \in \mathbb{N}$.

---

### 2. Left-Continuity Quantile Plateau Condition in Lemma 1

- **Source location (`arXiv:2505.21102v1`)**: Section III-A, Lemma 1 (`\label{lem:Moment_Version}`, eqs. (15)–(17), `arxiv.tex` lines 406–418), with Footnote 1 (`arxiv.tex` line 287) defining $\mathsf{med}(X \mid Y = y) = F_{X \mid Y = y}^{-1}(1 / 2)$ as the left-inverse quantile $\inf \{x \in \mathbb{R} : F_{X \mid Y = y}(x) \ge 1 / 2\}$.
- **Note**: Under $\mathrm{d}P_X(w) \propto \mathrm{e}^w \, \mathrm{d}P_W(w)$, the split-moment identity $\mathbb{E}[W^y 1_{W \le f(y)}] = \mathbb{E}[W^y 1_{W > f(y)}]$ is equivalent to $F_{X \mid Y = y}(f(y)) = \frac{1}{2}$. This guarantees $\mathsf{med}(X \mid Y = y) \le f(y)$, but if $P_W$ assigns zero mass to a non-empty half-open interval $(x, f(y)]$ with $x < f(y)$, then $F_{X \mid Y = y}$ has a flat plateau at height $\frac{1}{2}$ on $[x, f(y)]$, so its left-inverse quantile equals the left endpoint of that plateau rather than $f(y)$. Equality $\mathsf{med}(X \mid Y = y) = f(y)$ holds if and only if $P_W((x, f(y)]) > 0$ for every $x < f(y)$—a condition automatically satisfied whenever $P_W(\{f(y)\}) > 0$, as in the discrete support measures constructed for Theorem 1 (`IsSplitMomentProbVec.interior_lower_bound`).
- **Lean counterexamples**:
  - `Papers.arxiv_2505_21102.poissonCondMedian_expTiltMeasure_twoPoint_zero_ne` (`Papers/arxiv_2505_21102/ChannelMedian.lean`): for $P_W = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$ at $y = 0$, the moment-splitting identity holds at $m = 2$, while `poissonCondMedian (expTiltMeasure P_W) 0 = 1 ≠ 2`.
  - `Papers.arxiv_2505_21102.exists_strictMono_moment_eq_and_poissonCondMedian_ne` (`Papers/arxiv_2505_21102/MainResults.lean`): taking the discrete split-moment distribution $P_W$ associated with the affine sequence $y \mapsto \frac{1}{4} y + 1$ and defining the strictly increasing positive sequence $\tilde{f}(0) = \frac{9}{8}$, $\tilde{f}(y) = \frac{1}{4} y + 1$ ($y \ge 1$), the moment-splitting identity holds simultaneously for **all** $y \in \mathbb{N}$ with $\mathrm{e}^W$ integrable under $P_W$, yet `poissonCondMedian (expTiltMeasure P_W) 0 = 1 ≠ 9 / 8 = ftilde 0`.
- **Amended Lean statements**: `Papers.arxiv_2505_21102.cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff`, `poissonCondMedian_expTiltMeasure_le_of_moment_eq`, `poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq`, `poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero`, and `poissonCondMedian_expTiltMeasure_eq_of_lt_of_le` (`Papers/arxiv_2505_21102/ChannelMedian.lean`).

---

### 3. Split-Moment Range When the Cutoff $c_0$ Is Finite in Theorem 2

- **Source location (`arXiv:2505.21102v1`)**: Section III-A, Theorem 2 (`\label{thm:moment_theorem}`, eqs. (22)–(23), `arxiv.tex` lines 446–454).
- **Note**: Theorem 2 allows $f : \mathbb{N}_0 \to \mathbb{R}_+$ to be increasing up to a cutoff $c_0$ (which may be finite or $\infty$) and constant thereafter, and states that there exists a discrete probability distribution $P_W$ supported on $\mathcal{W} = \{f(i - 1) : i \in \mathbb{N}\}$ satisfying $\mathbb{E}[W^y 1_{W \le f(y)}] = \mathbb{E}[W^y 1_{W > f(y)}]$ for every $y \in \mathbb{N}_0$. When $c_0 < \infty$, $f(y) = f(c_0)$ for all $y \ge c_0$, so $\mathcal{W} = \{f(0), \dots, f(c_0)\} \subseteq (-\infty, f(c_0)]$. Hence for any probability measure $P_W$ supported on $\mathcal{W}$ and any $y \ge c_0$, $\mathbb{E}[W^y 1_{W > f(y)}] = 0$ whereas $\mathbb{E}[W^y 1_{W \le f(y)}] = \mathbb{E}[W^y] \ge f(0)^y > 0$. Exact split-moment equality holds for all $y < c_0$, while for $y \ge c_0$ the truncated distribution satisfies the strict deficit $\mathbb{E}[W^y 1_{W \le x}] < \mathbb{E}[W^y 1_{W > x}]$ for all $0 \le x < f(c_0)$ together with $\mathbb{E}[W^y 1_{W > f(c_0)}] = 0$, which still induces $\mathsf{med}(X \mid Y = y) = f(c_0) = f(y)$ in Theorem 1 (`exists_prior_poissonCondMedian_eq`).
- **Lean counterexample**: `Papers.arxiv_2505_21102.not_exists_moment_measure_all_nat_of_finite` (`Papers/arxiv_2505_21102/SubsequenceLimit.lean`) shows for $c_0 = 1$, $f(0) = 1$, $f(y + 1) = 2$ that all hypotheses of Theorem 2 hold, while no probability measure supported on $\mathcal{W} = \{1, 2\}$ satisfies the split-moment equality for all $y \in \mathbb{N}$.
- **Amended Lean statements**: `Papers.arxiv_2505_21102.exists_moment_measure_of_strictMono` (exact split-moment equality for all $y \in \mathbb{N}$ when $c_0 = \infty$) and `Papers.arxiv_2505_21102.exists_moment_measure` (general $c_0 \in \mathbb{N}_0 \cup \{\infty\}$ giving split-moment equality for $y < c_0$ and strict upper-saturation crossing for $y \ge c_0$).

---

### 4. Floored Versus Unfloored Exponent in the Concentration Bound of Lemma 3

- **Source location (`arXiv:2505.21102v1`)**: Section III-B, Lemma 3 (`\label{lem:tail_bound}`, eq. (36), `arxiv.tex` line 536 vs. eq. (41), line 546).
- **Note**: For the truncated split-moment random variable $W$, $\kappa \ge 1$, and $i / \kappa \le M + 1$, eq. (36) displays the tail bound
  $$P[W \ge w_{i + 1}] \le \left(\frac{f(\lfloor i / \kappa \rfloor)}{f(i)}\right)^{i / \kappa},$$
  whereas the final line of its proof (eq. (41), line 546) derives the floored exponent $\left(\frac{f(\lfloor i / \kappa \rfloor)}{f(i)}\right)^{\lfloor i / \kappa \rfloor}$. Because $0 < \frac{f(\lfloor i / \kappa \rfloor)}{f(i)} \le 1$ and $\lfloor i / \kappa \rfloor \le i / \kappa$, replacing $\lfloor i / \kappa \rfloor$ by $i / \kappa$ decreases the right-hand side when $i / \kappa \notin \mathbb{Z}$ and can violate the inequality. Crucially, both Theorem 2 and Theorem 1 remain valid under their stated unfloored $i / \kappa$ hypotheses: in Theorem 2, applying eq. (22) at order $y + 1$ absorbs the single-step ratio $f(i) / f(\lfloor i / \kappa \rfloor) \le f(i) / f(0)$, and in Theorem 1, `summable_floor_exp_of_summable_rpow_exp` proves that summability with exponent $i / \kappa$ implies summability with exponent $\lfloor i / \kappa \rfloor$.
- **Lean counterexample**: `Papers.arxiv_2505_21102.exists_truncatedMomentMeasure_real_Ici_gt_rpow` (`Papers/arxiv_2505_21102/TruncatedSystem.lean`) evaluates the affine estimator $f(y) = \frac{1}{5} y + \frac{1}{1000}$ ($c_0 = \infty$) at $M = 2$, $\kappa = 2$, $i = 1$ ($i / \kappa = 1 / 2 \le M + 1$), where $P[W \ge f(1)] = \frac{1}{2} > (1 / 201)^{1 / 2} = \left(\frac{f(\lfloor 1 / 2 \rfloor)}{f(1)}\right)^{1 / 2}$.
- **Amended Lean statements**: `Papers.arxiv_2505_21102.truncatedMomentMeasure_real_Ici_le_pow_floor` (sharp floored-exponent bound) and `Papers.arxiv_2505_21102.truncatedMomentMeasure_real_Ici_le_mul_rpow` (compensated real-exponent bound multiplying by $f(i) / f(\lfloor i / \kappa \rfloor)$).

## Source & Attribution

- **Title**: *Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss*
- **Author(s)**: Leighton P. Barnes, Alex Dytso, H. Vincent Poor
- **Copyright**: Copyright © 2025 Leighton P. Barnes, Alex Dytso, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21102 (`arXiv:2505.21102v1` / `arXiv:2505.21102v1`, submitted 2025-05-27); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every theorem, lemma, corollary, motivating structural fact, and finite-truncation construction in `arXiv:2505.21102v1` is formalized under standard Lean axioms on genuine measure-theoretic and decision-theoretic carriers (`Measure ℝ`, `ProbabilityTheory.Kernel`, `ProbabilityTheory.posterior`, `MeasureTheory.Measure.quantile`, `ProbabilityTheory.IsBayesEstimator`, `ProbabilityTheory.gammaMeasure`, `MeasureTheory.tvDist`, and `Matrix`):

- **Bayesian $L^1$ optimality and the Poisson channel (Section I, Section II remarks)**:
  - The Poisson noise channel `poissonChannel : Kernel ℝ ℕ` with point masses $\mathrm{e}^{-x} x^y / y!$ ($x \ge 0$, $0^0 = 1$), posterior law `poissonCondLaw`, and left-continuous conditional median `poissonCondMedian P_X y = (poissonCondLaw P_X y).quantile (1 / 2)`.
  - Optimality of `poissonCondMedian` under $L^1$ loss (`isArgminEstimator_poissonCondMedian`, `isBayesEstimator_poissonCondMedian`, `integral_abs_poissonCondMedian_sub_le`), bounded-support preservation (`poissonCondMedian_mem_Icc_of_ae_mem`), and monotonicity in the observation count (`monotone_poissonCondMedian`).
  - Gamma conjugate-prior analysis: posterior update $\mathrm{Gamma}(\theta + y, \alpha + 1)$ (`poissonCondLaw_gammaMeasure`), affine conditional mean $a y + b$ (`integral_poissonCondLaw_gammaMeasure_affine`), closed-form conditional median (`poissonCondMedian_gammaMeasure`), sharp Chen–Rubin error bounds in $(-a / 3, 0)$ matching Fig. 1 (`sub_lt_poissonCondMedian_gammaMeasure_and_lt`), and proof that no Gamma prior induces an affine conditional median (`not_exists_affine_poissonCondMedian_gammaMeasure`).
- **Exponential tilting and split-moment systems (Section III-A, Section III-B, Section IV)**:
  - Normalized exponential tilt `expTiltMeasure` and exact split-moment characterizations of the posterior median (`cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff`, `poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq`, `poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero`, `poissonCondMedian_expTiltMeasure_eq_of_lt_of_le`).
  - Inductive existence, strict positivity, interior lower bounds, and matrix-inverse uniqueness $\mathbf{p}_M = \mathbf{A}_M^{-1} \mathbf{e}_0$ for finite split-moment probability vectors (`exists_isSplitMomentProbVec`, `IsSplitMomentProbVec.interior_lower_bound`, `isUnit_splitMomentMatrix`, `existsUnique_isSplitMomentProbVec`, `splitMomentProbVec`).
  - Truncated discrete moment measure `truncatedMomentMeasure`, split-moment identities (`exists_truncated_moment_measure`, `integral_truncatedMomentMeasure_Iic_eq_Ioi`), and concentration bounds (`truncatedMomentMeasure_real_Ici_le_pow_floor`, `truncatedMomentMeasure_real_Ici_le_mul_rpow`).
- **Subsequence total variation limit and main existence results (Section II, Section III-C, Section III-D, Section IV)**:
  - Moment-tail infimum regularity functional `tailMomentInf` (`ℝ≥0∞`-valued so divergent series evaluate to `∞`), subsequence extraction in total variation (`exists_subseq_moment_measure`), and full discrete split-moment existence (`exists_moment_measure_of_strictMono`, `exists_moment_measure`).
  - Analytic summability bridge `summable_floor_exp_of_summable_rpow_exp` showing that the paper's unfloored exponential tail condition implies the floored-exponent tail bound without extra hypotheses.
  - Main prescribed-median existence theorem `exists_prior_poissonCondMedian_eq` (for all $c_0 \in \mathbb{N}_0 \cup \{\infty\}$), affine-median existence `exists_prior_poissonCondMedian_affine` for $0 < a < \mathrm{e}^{-1}$ and $b > 0$ (distinct from all Gamma distributions), finite-level truncated prior `truncatedPriorMeasure` with exact saturation $\mathsf{med}(X \mid Y = y) = f(\min(y, M))$ (`poissonCondMedian_truncatedPriorMeasure`) and total variation subsequence convergence (`exists_subseq_truncatedPriorMeasure_tendsto_tvDist`), and concrete instantiation at $a = b = 3 / 10$ (`exists_prior_poissonCondMedian_three_tenths`).

> **Note on Figure 3 indexing**: Equations (64)–(66) in Section IV index an $(M + 1)$-point truncated support $\{f(0), \dots, f(M)\}$, whose conditional median equals $f(\min(y, M))$ and saturates at $f(M)$ (`poissonCondMedian_truncatedPriorMeasure`). In Figure 3 (`CondMedPoiss.tex`, $a = b = 0.3$), the legend labels $M = 2, 4, 8$ plot the $2$-, $4$-, and $8$-point systems (corresponding to parameter $M - 1 = 1, 3, 7$ in eqs. (64)–(66)), plateauing at $0.6 = f(1)$, $1.2 = f(3)$, and $2.4 = f(7)$.

## Module Mapping

| Paper Section (`arXiv:2505.21102v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I (eqs. (1)–(5), (7), Fig. 1), Section II remarks, Section III-A (Lemma 1) | `Papers/arxiv_2505_21102/ChannelMedian.lean` | `poissonChannel`, `poissonCondLaw`, `poissonCondMedian`, `isBayesEstimator_poissonCondMedian`, `monotone_poissonCondMedian`, `poissonCondMedian_gammaMeasure`, `not_exists_affine_poissonCondMedian_gammaMeasure`, `expTiltMeasure`, `poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq` |
| Section III-B (Lemma 2, Theorem 3, Lemma 3), Section IV (eqs. (64)–(65)) | `Papers/arxiv_2505_21102/TruncatedSystem.lean` | `IsSplitMomentProbVec`, `exists_isSplitMomentProbVec`, `IsSplitMomentProbVec.interior_lower_bound`, `splitMomentMatrix`, `isUnit_splitMomentMatrix`, `splitMomentProbVec`, `IsIncreasingUpTo`, `truncatedMomentMeasure`, `exists_truncated_moment_measure`, `truncatedMomentMeasure_real_Ici_le_pow_floor` |
| Section III-A (Theorem 2), Section III-C | `Papers/arxiv_2505_21102/SubsequenceLimit.lean` | `tailMomentInf`, `tailMomentInf_eq_zero_iff_exists_summable`, `tvDist_sum_dirac_le_tsum_abs`, `exists_subseq_moment_measure`, `exists_moment_measure_of_strictMono`, `exists_moment_measure` |
| Section II (Theorem 1, Corollary 1), Section III-D, Section IV (eq. (66), Figs. 2–3) | `Papers/arxiv_2505_21102/MainResults.lean` | `summable_floor_exp_of_summable_rpow_exp`, `truncatedPriorMeasure`, `poissonCondMedian_truncatedPriorMeasure`, `exists_subseq_truncatedPriorMeasure_tendsto_tvDist`, `exists_prior_poissonCondMedian_eq`, `exists_prior_poissonCondMedian_affine`, `exists_prior_poissonCondMedian_three_tenths` |
| Umbrella export | `Papers/arxiv_2505_21102.lean` | Re-exports all four modules under `namespace Papers.arxiv_2505_21102` |

See `## Formalization Notes` for statement refinements and counterexamples recorded during formalization.
