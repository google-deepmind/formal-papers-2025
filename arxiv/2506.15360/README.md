# Stochastic Diagonal Estimation Based on Matrix Quadratic Form Oracles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haishan Ye and Xiangyu Chang, *"Stochastic Diagonal Estimation Based on
Matrix Quadratic Form Oracles"* (`arXiv:2506.15360v1`, June 18, 2025).

## Scope and Formalization Summary

All mathematical definitions, algorithms, lemmas, propositions, and sample-complexity theorems in
Sections 1–3 and Appendices A–E of `arXiv:2506.15360v1` are formalized in `Papers/arxiv_2506_15360/`
strictly inside `namespace Papers.arxiv_2506_15360`, and proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 of the preprint reports empirical
experiments on synthetic and sparse matrices rather than mathematical theorems.

Two formalization notes in `arXiv:2506.15360v1` were identified during formalization and are
documented with mechanized counterexamples and amended theorems in
`## Formalization Notes`:
1. **Proposition `\label{prop:uAu}`** (`diag_zero.tex`, Section 1.3
   and Appendix B): the Hessian Lipschitz constant $\gamma$ was omitted from the probabilistic error
   bound $\frac{\gamma \alpha (2d + 3 \log(1/\delta))^3}{3}$.
2. **Lemma `\label{eq:main1}`** (`diag_zero.tex`, Section 3.1 and
   Appendix E): expanding $\sum_{p=1}^d 2(\mathrm{tr}(A) + 4 A_{p,p})^2$ yields
   $(2d + 16)(\mathrm{tr}(A))^2 + 32\sum_{p=1}^d A_{p,p}^2$ rather than
   $(4d + 16)(\mathrm{tr}(A))^2 + 32\sum_{p=1}^d A_{p,p}^2$. Since $2d + 16 \le 4d + 16$,
   Theorem `\label{thm:main1}` remains valid both as stated in Eq. `\eqref{eq:N1}` and with the
   tighter $(2d + 16)$ factor.

## Module Map

| Module | Source Correspondence (`diag_zero.tex`) | Key Lean Declarations (`Papers.arxiv_2506_15360`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_15360.lean` | Root module export | Re-exports all five sub-modules |
| `Papers/arxiv_2506_15360/GaussianMoments.lean` | Appendix A | `IsStdGaussianVec`, `integral_sub_integral_sq`, `integral_pow_two_mul_gaussianReal`, `integral_pow_eight_gaussianReal`, `IsStdGaussianVec.integral_prod_pow`, `hoeffding_sum_le` |
| `Papers/arxiv_2506_15360/ZerothOrder.lean` | Section 1.3 & Appendix B (`Proposition \ref{prop:uAu}`) | `quadFormApprox`, `fderiv_two_self_eq_central_diff_sub`, `abs_central_diff_error_le`, `stdGaussianVec_norm_le_prob`, `prop_uAu_prob_bound`, `prop_uAu_unscaled_counterexample_concrete` |
| `Papers/arxiv_2506_15360/QuadraticMoments.lean` | Section 2.1 & Appendix C (`\label{eq:uAu}`–`\label{lem:3a}`) | `quadForm`, `integral_half_quadForm_mul_coord_sq_sub`, `integral_quadForm_mul_coord_pow_sq_decomp`, `integral_quadForm_sq`, `integral_quadForm_mul_coord_sq_n1`, `integral_quadForm_mul_coord_sq_n2` |
| `Papers/arxiv_2506_15360/QuadraticVariance.lean` | Section 3.1 & Appendices D–E | `frobNormSq`, `rowColSymNormSq`, `singleCoordVar`, `integral_estimator_centered_sq_decomp`, `integral_estimator_centered_sq`, `sum_integral_estimator_centered_sq`, `sum_integral_estimator_centered_sq_one_by_one_counterexample` |
| `Papers/arxiv_2506_15360/DiagonalEstimator.lean` | Section 2 & Section 3.2 | `algSAEstimator`, `medianReal`, `algSA1Estimator`, `integral_algSAEstimator`, `integral_algSAEstimator_sub_sq`, `thm_main_elementwise_sample_complexity`, `thm_main1_normwise_sample_complexity_sharp`, `thm_main1_normwise_sample_complexity`, `thm_main2_high_prob_sample_complexity` |

## Formalization Notes

The notes below record two mathematical discrepancies identified in Haishan Ye and Xiangyu Chang,
*"Stochastic Diagonal Estimation Based on Matrix Quadratic Form Oracles"* (`arXiv:2506.15360v1`,
source file `diag_zero.tex`), together with their mechanized
counterexamples and amended formulations in `namespace Papers.arxiv_2506_15360`.

---

### 1. Omitted Hessian Lipschitz Constant $\gamma$ in Proposition `\label{prop:uAu}`

- **Compiled location**: `diag_zero.tex`, Section 1.3 (Proposition
  `\ref{prop:uAu}`) and Appendix B (proof of Proposition `\ref{prop:uAu}`).
- **Issue**: Assuming $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$ with $\gamma$-Lipschitz Hessian
  $\nabla^2 f$, Nesterov's cubic Taylor bound gives
  $$|\Delta(x, \pm \alpha u)| \le \frac{\gamma \alpha^3 \|u\|^3}{6}, \qquad
  \left|\frac{\Delta(x, \alpha u) + \Delta(x, -\alpha u)}{\alpha^2}\right| \le
  \frac{\gamma \alpha \|u\|^3}{3}.$$
  In Appendix B, the factor $\gamma$ was dropped when specializing the cubic bound to
  $\Delta(x, \pm \alpha u)$, leaving $\frac{\alpha (2d + 3\log(1/\delta))^3}{3}$ independent of
  the scaling of $f$.
- **Counterexample**: Consider $d = 1$ and $f(x) = 1000\,|x_0|^3$, whose Hessian is
  $\gamma$-Lipschitz with $\gamma = 6000$. At $x = 0$, $\alpha = 1$, and $\delta = 1/10$, we have
  $\nabla^2 f(0) = 0$ and
  $$\left|\frac{f(\alpha u) + f(-\alpha u) - 2 f(0)}{\alpha^2} - u^\top \nabla^2 f(0) u\right|
  = 2000 |u_0|^3,$$
  whereas $\frac{1 \cdot (2 \cdot 1 + 3 \log 10)^3}{3} < 236$. For $u_0 \sim \mathcal{N}(0, 1)$,
  $2000 |u_0|^3 \le 236$ requires $|u_0| \le (236/2000)^{1/3} < 0.5$, which holds with probability
  strictly less than $1 - \delta = 0.9$ (formalized in
  `Papers.arxiv_2506_15360.prop_uAu_unscaled_counterexample` and
  `Papers.arxiv_2506_15360.prop_uAu_unscaled_counterexample_concrete` in
  `Papers/arxiv_2506_15360/ZerothOrder.lean`).
- **Formalization**: Restoring the factor $\gamma$ yields the valid deterministic bound
  $\frac{\gamma \alpha \|u\|^3}{3}$ (`abs_central_diff_error_le`) and probabilistic bound
  $$\mathbb{P}\!\left\{\left|\frac{\Delta(x, \alpha u) + \Delta(x, -\alpha u)}{\alpha^2}\right|
  \le \frac{\gamma \alpha (2d + 3\log(1/\delta))^3}{3}\right\} \ge 1 - \delta$$
  (`prop_uAu_prob_bound` in `Papers/arxiv_2506_15360/ZerothOrder.lean`).

---

### 2. Trace-Squared Coefficient $(4d + 16)$ vs. $(2d + 16)$ in Lemma `\label{eq:main1}`

- **Compiled location**: `diag_zero.tex`, Section 3.1 (Lemma
  `\ref{eq:main1}`) and Appendix E (proof of Lemma `\ref{eq:main1}`).
- **Issue**: Summing the single-coordinate variance formula `\eqref{eq:main}` over
  $p = 1, \dots, d$ expands
  $$\sum_{p=1}^d 2\big(\mathrm{tr}(A) + 4 A_{p,p}\big)^2
  = 2d\,(\mathrm{tr}(A))^2 + 16\,\mathrm{tr}(A)\sum_{p=1}^d A_{p,p} + 32\sum_{p=1}^d A_{p,p}^2
  = (2d + 16)(\mathrm{tr}(A))^2 + 32\sum_{p=1}^d A_{p,p}^2.$$
  In Appendix E, the first term was written as $4d\,(\mathrm{tr}(A))^2$ instead of
  $2d\,(\mathrm{tr}(A))^2$, giving $(4d + 16)(\mathrm{tr}(A))^2$ in Eq. `\eqref{eq:main1}`.
- **Counterexample**: For $d = 1$ and $A = [1] \in \mathbb{R}^{1 \times 1}$, the exact sum of
  coordinate variances is $74$, whereas evaluating the right-hand side of Eq. `\eqref{eq:main1}`
  with $(4d + 16)$ gives $76$ (formalized in
  `Papers.arxiv_2506_15360.sum_integral_estimator_centered_sq_one_by_one_counterexample` in
  `Papers/arxiv_2506_15360/QuadraticVariance.lean`).
- **Formalization**: The exact sum of coordinate variances is
  $$\sum_{p=1}^d \mathbb{E}\!\left[\big(u^\top A u \cdot u_p^2 - u^\top A u - 2 A_{p,p}\big)^2\right]
  = (2d + 16)(\mathrm{tr}(A))^2 + d\|A + A^\top\|_F^2
  + 8\sum_{p=1}^d \|A_{p,:}^\top + A_{:,p}\|_2^2 + 20\sum_{i=1}^d A_{i,i}^2$$
  (`sum_singleCoordVar` and `sum_integral_estimator_centered_sq` in
  `Papers/arxiv_2506_15360/QuadraticVariance.lean`). Because $(2d + 16)(\mathrm{tr}(A))^2 \le
  (4d + 16)(\mathrm{tr}(A))^2$ (`sum_singleCoordVar_le`), the norm-wise sample-complexity bound in
  Theorem `\label{thm:main1}` holds both with the paper's $(4d + 16)$ numerator
  (`thm_main1_normwise_sample_complexity`) and with the tighter $(2d + 16)$ numerator
  (`thm_main1_normwise_sample_complexity_sharp` in
  `Papers/arxiv_2506_15360/DiagonalEstimator.lean`).

## Source & Attribution

- **Title**: *Stochastic Diagonal Estimation Based on Matrix Quadratic Form Oracles*
- **Author(s)**: Haishan Ye, Xiangyu Chang
- **Copyright**: Copyright © 2025 Haishan Ye, Xiangyu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15360 (`arXiv:2506.15360v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
