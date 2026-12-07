# Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized Linear Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yixiao Wang, Zishan Shao, Ting Jiang, and Aditya Devarakonda,
*Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized Linear Models*
(`arXiv:2510.19999v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Yixiao Wang, Zishan Shao, Ting Jiang, and Aditya Devarakonda, *Enhanced Cyclic Coordinate Descent
Methods for Elastic Net Penalized Linear Models* (`arXiv:2510.19999v1`, submitted October 22,
2025; updated October 24, 2025). All line, equation, and algorithm references below refer to the
compiled LaTeX source of `arXiv:2510.19999v1` (where equations are numbered `(1)`–`(59)` and
algorithms `1`–`6` sequentially across the paper).

---

### 1. Matrix Update Equation in Appendix A.1, Equations (19)–(20)

- **Source location**: `arXiv:2510.19999v1`, Appendix A.1 (*Update Rule for Block Coordinate
  Descent (BCD)*, `text/appendix_theory.tex`, lines 109–126, Equations (18)–(20)).
- **Note**:
  In Appendix A.1, Equations (16)–(17) (`text/appendix_theory.tex`, lines 73–99) define the block
  log-likelihood gradient $\nabla_{(block)}$ and diagonal block log-likelihood Hessian
  $$H_{(block)} = -\sum_{i=1}^{n} \frac{F''(\theta_i)}{d(\tau)} \operatorname{diag}\bigl(x_{i,j_1}^2, \dots, x_{i,j_s}^2\bigr),$$
  which is negative semidefinite when $F'' \geq 0$ and $d(\tau) > 0$. Setting the subgradient of
  the scaled block surrogate $\mathcal{L}(\boldsymbol{\beta}_{(block)})$ (Equation (15), lines 37–57)
  in Equation (18) (lines 109–115) to zero gives
  $$\mathbf{0} \in -\frac{1}{n}\Bigl[\nabla_{(block)} + H_{(block)}\bigl(\boldsymbol{\beta}_{(block)}^{(t+1)} - \boldsymbol{\beta}_{(block)}^{(t)}\bigr)\Bigr] + \lambda(1-\alpha)\boldsymbol{\beta}_{(block)}^{(t+1)} + \lambda\alpha\,\partial\bigl\lVert\boldsymbol{\beta}_{(block)}^{(t+1)}\bigr\rVert_1.$$
  Rearranging for $\boldsymbol{\beta}_{(block)}^{(t+1)}$ yields
  $$\Bigl(-\frac{1}{n}H_{(block)} + \lambda(1-\alpha)I_{(block)}\Bigr)\boldsymbol{\beta}_{(block)}^{(t+1)} = \frac{1}{n}\Bigl[\nabla_{(block)} - H_{(block)}\boldsymbol{\beta}_{(block)}^{(t)}\Bigr] - \lambda\alpha\,\boldsymbol{\gamma},$$
  where $\boldsymbol{\gamma} \in [-1, 1]^s$ is a componentwise $\ell_1$-subgradient of
  $\boldsymbol{\beta}_{(block)}^{(t+1)}$.

  In `text/appendix_theory.tex`, lines 122–126 (Equations (19)–(20)), the displayed matrix update writes
  $$\boldsymbol{\beta}_{(block)}^{(t+1)} = \Bigl(H_{(block)} + \lambda(1-\alpha)I_{(block)}\Bigr)^{-1} \cdot \Bigl(\frac{1}{n}\Bigl[\nabla_{(block)} - H_{(block)}\boldsymbol{\beta}_{(block)}^{(t)}\Bigr] + \lambda\alpha \cdot \operatorname{sign}\bigl(\boldsymbol{\beta}_{(block)}^{(t+1)}\bigr)\Bigr),$$
  which omits the $-\frac{1}{n}$ scaling factor on $H_{(block)}$ inside the inverted matrix and
  uses $+\lambda\alpha \cdot \operatorname{sign}(\boldsymbol{\beta}_{(block)}^{(t+1)})$ instead of
  $-\lambda\alpha \cdot \operatorname{sign}(\boldsymbol{\beta}_{(block)}^{(t+1)})$. The subsequent
  coordinate-wise Equation (21) (`text/appendix_theory.tex`, lines 130–140) uses the consistent
  denominator $-\frac{1}{n}h_j + \lambda(1-\alpha)$ and soft-thresholding sign.
- **Lean counterexamples**:
  In [`BCDInstability.lean`](Papers/arxiv_2510_19999/BCDInstability.lean),
  we construct the standardized $4 \times 2$ Hadamard-type design matrix `bcdErratumX` (with
  centered columns `bcdErratumX_col_centered` and squared column norms $n = 4$,
  `bcdErratumX_col_sq_norm`) under `gaussianGLM 1` ($d(\tau) = 1$, $F'' \equiv 1$, so
  $H_{(block)} = -4 I_2$):
  1. `bcd_matrix_eq_singular_counterexample`: With $\lambda = 8$, $\alpha = 1/2$, $\boldsymbol{\beta}^{(0)} = \mathbf{0}$,
     the matrix $H_{(block)} + \lambda(1-\alpha)I_2 = -4 I_2 + 4 I_2 = \mathbf{0}$ in Equations
     (19)–(20) is identically zero and non-invertible (`¬ IsUnit badMat`), whereas the true
     coordinate denominators equal $-\frac{1}{4}(-4) + 4 = 5 > 0$ and the repaired matrix
     $-\frac{1}{4}H_{(block)} + \lambda(1-\alpha)I_2 = 5 I_2$ is invertible.
  2. `bcd_matrix_eq_wrong_sign_counterexample`: With $\lambda = 2$, $\alpha = 1/2$, $\boldsymbol{\beta}^{(0)} = \mathbf{0}$,
     and $\mathbf{y} = (4, 4, 0, 0)^\top$, the unique block surrogate minimizer is
     $\mathbf{u} = (1/2, 0)^\top$ with subgradient $\mathbf{s} = (1, 0)^\top$. Although
     $H_{(block)} + \lambda(1-\alpha)I_2 = -3 I_2$ is invertible in this regime, the right-hand
     side of Equations (19)–(20) evaluates to $(-1, 0)^\top \neq \mathbf{u}$ (and even with the
     repaired inverse $(2 I_2)^{-1}$, keeping $+\lambda\alpha\mathbf{s}$ evaluates to
     $(3/2, 0)^\top \neq \mathbf{u}$), whereas the repaired expression
     $(2 I_2)^{-1}\bigl(\frac{1}{4}(\nabla_{(block)} - H_{(block)}\boldsymbol{\beta}^{(0)}) - \lambda\alpha\mathbf{s}\bigr)$
     recovers $\mathbf{u} = (1/2, 0)^\top$.
- **Amended statements**:
  `bcd_matrix_subgrad_iff_eq_bcdBlockUpdate` and `bcd_matrix_inv_eq_bcdBlockUpdate` in
  [`BCDInstability.lean`](Papers/arxiv_2510_19999/BCDInstability.lean)
  establish the exact equivalence between the simultaneous BCD update `bcdBlockUpdate` and the
  repaired matrix subgradient equation (and explicit matrix inverse when all diagonal denominators
  are positive).

---

### 2. Intermediate Fraction Inequality and Algebraic Factors in Appendix A.3 (Proof of Theorem 1)

- **Source location**: `arXiv:2510.19999v1`, Appendix A.3 (*Proof of Theorem 1*,
  `text/appendix_theory.tex`, lines 283–288 and lines 392–410,
  Equations (31)–(35) and (50)–(51)).
- **Note**:
  1. *Intermediate fraction step (Equation (34), line 286)*: To bound $\lvert \phi_j/\psi_j - \tilde{\phi}_j/\tilde{\psi}_j \rvert$
     for positive denominators $\psi_j, \tilde{\psi}_j \geq \psi_{\min} > 0$, Equation (34) writes
     $$\left|\frac{\phi_j}{\psi_j} - \frac{\tilde{\phi}_j}{\tilde{\psi}_j}\right| \leq \frac{\lvert\tilde{\phi}_j\rvert \cdot \lvert\tilde{\psi}_j - \psi_j\rvert + \lvert\phi_j - \tilde{\phi}_j\rvert \cdot \psi_j}{\psi_j \cdot \tilde{\psi}_j}.$$
     By the algebraic identity
     $$\frac{\phi_j}{\psi_j} - \frac{\tilde{\phi}_j}{\tilde{\psi}_j} = \frac{\tilde{\phi}_j(\tilde{\psi}_j - \psi_j) + \tilde{\psi}_j(\phi_j - \tilde{\phi}_j)}{\psi_j \cdot \tilde{\psi}_j},$$
     the second numerator term should carry $\lvert\tilde{\psi}_j\rvert$ (or $\tilde{\psi}_j > 0$)
     rather than $\psi_j$; replacing $\tilde{\psi}_j$ with $\psi_j$ fails when $\tilde{\psi}_j > \psi_j$.
  2. *Algebraic factoring in Equations (31)–(32) and (50)–(51) (lines 263–270 and 392–410)*:
     Substituting Equations (46)–(49) (`text/appendix_theory.tex`, lines 354–377) into the
     corrected fraction bound gives
     $$\frac{1}{\psi_{\min}^2}\left[\left(\frac{R}{\sqrt{n}\,d(\tau)} + \lambda(1-\alpha)B\right)\frac{M_3}{d(\tau)}\ell\theta_{\max}L_\infty + \left(\frac{M_2}{d(\tau)} + \lambda(1-\alpha)\right)\frac{M_3}{2\,d(\tau)}\ell^2\theta_{\max}^2 L_\infty\right].$$
     Factoring out $\frac{M_3 \cdot \ell \cdot \theta_{\max} \cdot L_\infty}{\psi_{\min}^2 \cdot d(\tau)}$
     yields $\frac{1}{2}\bigl(\frac{M_2}{d(\tau)} + \lambda(1-\alpha)\bigr)\ell\theta_{\max}$ as the
     quadratic term, whereas Equations (50)–(51) (and Equations (31)–(32)) include extra factors
     of $\sqrt{n}$ and $L_\infty$ inside the bracket. Because the paper's standing
     column-standardization assumption $\sum_{i=1}^n X_{i,j}^2 = n$ (`text/methodology.tex`, line 91)
     and $\lvert X_{i,j}\rvert \leq L_\infty$ imply $n \leq n L_\infty^2$, we have $L_\infty \geq 1$
     and $\sqrt{n}\,L_\infty \geq 1$ for all $n \geq 1$. Consequently, **the literal Equations
     (31)–(32) inequality stated in Theorem 1 remains mathematically true for all $n \geq 1$**,
     with the sharp bound tightening its third term by a factor of $\sqrt{n}\,L_\infty$.
- **Lean counterexample**:
  `fraction_diff_naive_bound_false` in
  [`TaylorErrorBound.lean`](Papers/arxiv_2510_19999/TaylorErrorBound.lean)
  proves that at $\phi = 1, \psi = 1, \tilde{\phi} = 0, \tilde{\psi} = 2$ (satisfying $\psi, \tilde{\psi} > 0$),
  $$\frac{\lvert\tilde{\phi}\rvert \cdot \lvert\tilde{\psi} - \psi\rvert + \lvert\phi - \tilde{\phi}\rvert \cdot \psi}{\psi \cdot \tilde{\psi}} = \frac{1}{2} < 1 = \left|\frac{\phi}{\psi} - \frac{\tilde{\phi}}{\tilde{\psi}}\right|.$$
- **Amended statements**:
  In [`TaylorErrorBound.lean`](Papers/arxiv_2510_19999/TaylorErrorBound.lean):
  - `abs_div_sub_div_le_of_pos_bounds` proves the corrected ratio-difference bound with
    $\lvert\tilde{\psi}\rvert$ in the numerator.
  - `taylor_update_error_bound_sharp` proves the sharp Taylor-approximate update error bound
    without the redundant $\sqrt{n}$ and inner $L_\infty$ factors.
  - `taylor_update_error_bound` and `taylor_update_error_bound_linear_quad` prove that the literal
    Equations (31)–(32) and main-text Equation (14) statements of Theorem 1 hold for all $n \geq 1$
    under column standardization.

## Source & Attribution

- **Title**: *Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized Linear Models*
- **Author(s)**: Yixiao Wang, Zishan Shao, Ting Jiang, Aditya Devarakonda
- **Copyright**: Copyright © 2025 Yixiao Wang, Zishan Shao, Ting Jiang, Aditya Devarakonda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19999 (`arXiv:2510.19999v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

- **Formalized Source Version**: `arXiv:2510.19999v1` (submitted October 22, 2025; updated October 24, 2025).
- **Included Mathematical Content**:
  - Canonical-form exponential-family Generalized Linear Models (GLMs), cumulant differentiability/convexity conditions, link bijections, and all four `Table 1` families (`Gaussian`, `Bernoulli`, `Poisson`, `Gamma`) (`Section 3.1`, `Table 1`).
  - Scaled elastic-net penalized GLM objective, coordinate gradients and Hessians, scalar soft-thresholding variational optimality, deviance and null deviance nonnegativity, global convexity, and Karush–Kuhn–Tucker (KKT) optimality (`Sections 3.1–3.3`, `Appendix B.1`).
  - Simultaneous Block Coordinate Descent (BCD) block surrogate, matrix subgradient characterization, and a concrete $2 \times 2$ period-2 oscillation and non-convergence witness (`Section 4.1`, `Appendix A.1`).
  - Enhanced Cyclic Coordinate Descent (ECCD) vector/Taylor-expansion recurrence, matrix-form representation, exact matrix-to-vector equivalence, $s = 1$ reduction to classical cyclic coordinate descent, and Gaussian exactness (`Section 4.2`, `Appendices A.2 & B.2`).
  - Taylor-approximate coordinate update error bounds (`Theorem 1`, `Appendix A.3`), concrete Bernoulli logistic and Gaussian specializations, sequential strong-rule active-set screening with KKT re-entry verification (`Section 3.3`, `Algorithm 6`), and deviance-based block convergence checks (`Appendix B.1`, `Algorithm 3`).
  - Continuous AM-GM and discrete integer per-epoch time complexity bounds (`Theorem 2`, `Appendix A.4`), working-memory space complexity bounds (`Theorem 3`, `Appendix A.5`), and active-set block capping $s \leftarrow \min(s, \lfloor\sqrt{\lvert\mathcal{A}\rvert}\rfloor)$ (`Appendix D`).
- **Outside Mathematical Scope**: Empirical C++/Eigen wall-clock runtime measurements, R/`glmnet`/`skglm`/`BigLasso` benchmark tables, and hardware profiling experiments (`Section 6` and `Appendices C–D`) are computational evaluations rather than formal mathematical claims and are not formalized.

---

## Module & Source Correspondence

Top-level umbrella module: `Papers/arxiv-2510.19999.lean`.

| Module | Source Reference (`arXiv:2510.19999v1`) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`GLMFamily.lean`](Papers/arxiv_2510_19999/GLMFamily.lean) | Section 3.1, Eqs. (1)–(2); Table 1; Appendix A.3 | `expFamilyDensity`, `CanonicalGLM`, `expFamilyCanonicalDensity`, differentiability/convexity/link predicates (`IsTwiceDiff`, `IsThriceDiff`, `HasBoundedDerivs`, `IsStrictlyConvex`, `HasLink`), and full instantiations `gaussianGLM`, `bernoulliGLM` (`logitLink`), `poissonGLM`, `gammaGLM` / `gammaTableGLM` (`invNegLink`). |
| [`ElasticNetCD.lean`](Papers/arxiv_2510_19999/ElasticNetCD.lean) | Sections 3.1–3.3, Eqs. (2)–(7); Section 4.2, Eq. (13); Appendix B.1, Eqs. (54)–(59), Algorithm 2 | `linearPredictor`, `glmLogLik`, `elasticNetPenalty`, `elasticNetObj`, `coordGrad`, `coordHess`, `quadL1_min_iff_eq_softThreshold`, `cdCoordUpdate`, `cdCoordSurrogate_min_iff_eq_cdCoordUpdate`, `glmDeviance`, `glmNullDeviance`, `glmDeviance_nonneg`, `glmNullDeviance_nonneg`, `convexOn_univ_elasticNetObj`, `IsElasticNetKKT`, `isMinOn_elasticNetObj_of_isElasticNetKKT`, `isElasticNetKKT_zero_of_ge_lambdaMax`, `isElasticNetKKT_iff_forall_eq_cdCoordUpdate`. |
| [`BCDInstability.lean`](Papers/arxiv_2510_19999/BCDInstability.lean) | Section 4.1; Appendix A.1, Eqs. (15)–(21) | `bcdBlockSurrogate`, `bcdBlockUpdate`, `bcdBlockSurrogate_min_iff_eq_bcdBlockUpdate`, $2 \times 2$ period-2 oscillation witness `bcd_instability_witness`, matrix subgradient characterization `bcd_matrix_subgrad_iff_eq_bcdBlockUpdate` and `bcd_matrix_inv_eq_bcdBlockUpdate`, and Appendix A.1 Eqs. (19)–(20) counterexamples `bcd_matrix_eq_singular_counterexample` and `bcd_matrix_eq_wrong_sign_counterexample`. |
| [`ECCDAlgorithm.lean`](Papers/arxiv_2510_19999/ECCDAlgorithm.lean) | Section 4.2, Eqs. (9)–(13), Algorithm 1; Appendix A.2, Eqs. (22)–(30); Appendix B.2, Algorithm 4 | `blockCoord`, `blockIterate`, `taylorMeanApprox`, `eccdNum`, `eccdDen`, `eccdInterimStep`, `eccdCoordUpdate`, `interceptNewtonUpdate`, `eccdBlockRec`, `eccdBlockDeltas`, `eccdBlockVector`, matrix form `selectionMatrix`, `eccdMatA`, `eccdMatB`, `eccdMatCoordUpdate`, equivalence `eccdMatCoordUpdate_eq_eccdCoordUpdate`, $s=1$ reduction `eccdBlockVector_one_eq_cd`, and Gaussian exactness `eccdBlockVector_gaussian_eq_foldl_cd`. |
| [`TaylorErrorBound.lean`](Papers/arxiv_2510_19999/TaylorErrorBound.lean) | Section 5, Theorem 1, Eq. (14); Appendix A.3, Eqs. (31)–(51); Section 3.3, Eq. (8); Appendix B.1, Algorithm 3; Appendix B.2, Algorithm 6 | `eccdTrueNum`, `eccdTrueDen`, `eccdTrueInterimStep`, `meanFn_taylor_remainder_abs_le`, `abs_div_sub_div_le_of_pos_bounds`, `fraction_diff_naive_bound_false`, `taylor_update_error_bound_sharp`, `taylor_update_error_bound`, `taylor_update_error_bound_linear_quad`, `taylor_update_error_bound_bernoulli`, `taylor_update_error_bound_gaussian`, `bernoulli_taylor_bound_witness`, `strongRuleDiscards`, `strongRule_safe_of_grad_lip`, `isElasticNetKKT_activeSet_iff`, and `devianceBlockConverged`. |
| [`ComplexityAnalysis.lean`](Papers/arxiv_2510_19999/ComplexityAnalysis.lean) | Section 5, Theorems 2–3; Appendices A.4–A.5 (Eqs. (52)–(53)); Appendix D | `epochWorkReal`, AM-GM optimality `epochWorkReal_ge_two_mul_sqrt` and `epochWorkReal_eq_min_iff`, speedup ratio `epochWorkReal_speedup_ratio`, discrete model `numBlocks`, `epochOpsNat`, `optBlockNat`, `epochOpsNat_isBigO_sqrt`, working space `eccdWorkingSpace`, `eccdWorkingSpace_bounds`, `eccdWorkingSpace_isTheta`, and active-set block capping `cappedBlockSize` and `eccdWorkingSpace_capped_le_nine_mul`. |

---
