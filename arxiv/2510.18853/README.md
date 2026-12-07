# Flexible Inner-Product-Free Krylov Methods for Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of
Malena Sabaté Landman, *"Flexible inner-product free Krylov methods for inverse problems"*
(`arXiv:2510.18853v1`).

### 1. Section 4, Corollary 2 (lines 382–387): Unscaled Threshold for Partially Sketched Tikhonov Objective

- **Statement in `arXiv:2510.18853v1`**: For the sketched hybrid Tikhonov problem
  `\eqref{eq:H_sketched_projection_hybrid}`,
  $\widehat{q}_k(Z_k y) = \|S_1(A Z_k y - b)\|_2^2 + \lambda \|y\|_2^2$ with $\lambda \ge 0$
  (which coincides with $\widehat{q}_k(x) = \|S_1(Ax - b)\|_2^2 + \lambda \|x\|_2^2$ when
  $Z_k$ has orthonormal columns), Corollary 2 states that
  $t(x_k) = \|Ax_k - b\|_2^2 + \lambda \|x_k\|_2^2$ decreases whenever
  $$
  \frac{\widehat{q}_k(x_{k-1}) - \widehat{q}_k(x_k)}{\widehat{q}_k(x_k)} \ge \kappa(S_1)^2 - 1
  $$
  (and similarly with $\kappa(S_1 Q)^2 - 1$ on $\operatorname{range}([A Z_k, b])$).
- **Note**: In $\widehat{q}_k(x)$, the sketching matrix $S_1$ multiplies only the residual
  $Ax - b$, while the regularization term $\lambda \|x\|_2^2$ enters with unsketched weight $1$.
  Consequently, the two-sided sandwich between $\widehat{q}_k(x)$ and $t(x)$ has lower constant
  $\min(\sigma_{\min}^+(S_1 Q)^2, 1)$ and upper constant $\max(\|S_1 Q\|_2^2, 1)$ rather than
  $\sigma_{\min}^+(S_1 Q)^2$ and $\|S_1 Q\|_2^2$. When $S_1 = \alpha I$ with $\alpha \ne 1$ (so
  $\kappa^+(S_1)^2 - 1 = 0$), $\widehat{q}_k(x)$ can strictly decrease while $t(x)$ strictly
  increases.
- **Counterexamples (`Papers/arxiv_2510_18853/Counterexamples.lean`)**:
  - `counterexample_cor2_unscaled_sketch` ($m = n = s = 2$, $A = I_2$, $L = I_2$,
    $S_1 = 2 I_2$, $\lambda = 4$, $b = (5, 0)$, $x_0 = 0$) and
    `counterexample_cor2_unscaled_sketch_unit_lam` ($A = \frac{1}{2} I_2$, $L = I_2$,
    $S_1 = 2 I_2$, $\lambda = 1$, $b = (5, 0)$, $x_0 = 0$): both construct 1-step `flexHessRun`
    bases with orthonormal columns (`Z_1.IsUnitaryCols`), satisfy $\kappa^+(S_1)^2 - 1 = 0$
    (with $\operatorname{range}([A Z_1, b]) = \mathbb{R}^2$ in the former) and
    $(\widehat{q}_k(x_0) - \widehat{q}_k(x_1)) / \widehat{q}_k(x_1) = 9/41 > 0$, while
    $t(x_0) = 25 < 109/4 = t(x_1)$.
- **Amended Statements (`Papers/arxiv_2510_18853/Monotonicity.lean`)**:
  `sketched_hybrid_tikhonov_monotone_subspace` and `sketched_hybrid_tikhonov_monotone` replace
  $\kappa(S_1 Q)^2 - 1$ with
  $$
  \frac{\max(\|S_1 Q\|_2^2, 1)}{\min(\sigma_{\min}^+(S_1 Q)^2, 1)} - 1.
  $$

### 2. Section 4, Proposition 3 (`\label{prop3}`, lines 392–419): Pseudoinverse Factor and Majorant Shift $c_k$

- **Statement in `arXiv:2510.18853v1`**: Given the pivoted LU factorization
  $L_k^{\mathrm{LU}} U_k^{\mathrm{LU}} = W_k L Z_k$ ($L_k^{\mathrm{LU}} \in \mathbb{R}^{d \times k}$,
  $U_k^{\mathrm{LU}} \in \mathbb{R}^{k \times k}$) and quadratic tangent majorant
  $q_k(x) = \|Ax - b\|_2^2 + \lambda \|W_k L x\|_2^2 + c_k$ of $f(x)$ at $x_{k-1}$, Proposition 3
  writes the surrogate in its proof (line 406) as
  $\widehat{q}_k(x) = \|U_{k+1}^\dagger(Ax - b)\|_2^2 + \lambda \|(U_k^{\mathrm{LU}})^\dagger W_k L x\|_2^2 + c_k$
  (while line 394 refers to the projected problem `\eqref{eq:IRW_H_projection_approx}`
  minimizing the unshifted $\widehat{q}_k^0$) and states that $f(x_k) \le f(x_{k-1})$ whenever
  $(\widehat{q}_k(x_{k-1}) - \widehat{q}_k(x_k)) / \widehat{q}_k(x_k) \ge \kappa(C)^2 - 1$ for
  $C = \operatorname{diag}(U_{k+1}^\dagger, (U_k^{\mathrm{LU}})^\dagger)$.
- **Discrepancies**:
  1. **Left vs. upper LU factor**: The vector $W_k L x = W_k L Z_k y = L_k^{\mathrm{LU}} U_k^{\mathrm{LU}} y$
     lies in $\mathbb{R}^d$, whereas $U_k^{\mathrm{LU}} \in \mathbb{R}^{k \times k}$ acts on
     $\mathbb{R}^k$. Even when $d = k$, $(U_k^{\mathrm{LU}})^\dagger (W_k L Z_k y) = (U_k^{\mathrm{LU}})^\dagger L_k^{\mathrm{LU}} U_k^{\mathrm{LU}} y \ne U_k^{\mathrm{LU}} y$
     whenever $L_k^{\mathrm{LU}}$ is non-orthogonal, so $(U_k^{\mathrm{LU}})^\dagger$ does not
     recover $U_k^{\mathrm{LU}} y$; the left factor $(L_k^{\mathrm{LU}})^\dagger$ satisfies
     $(L_k^{\mathrm{LU}})^\dagger (W_k L Z_k y) = U_k^{\mathrm{LU}} y$. (Additionally, line 261
     refers to $U_k^{\mathrm{LU}}$ as lower triangular, whereas in $L_k^{\mathrm{LU}} U_k^{\mathrm{LU}}$
     it is the upper triangular factor.)
  2. **Majorant shift $c_k > 0$**: Line 406 explicitly includes $+ c_k$ inside $\widehat{q}_k(x)$,
     but lines 410–411 assert $\widehat{q}_k(x) \le k_1 q_k(x)$ and $k_2 q_k(x) \le \widehat{q}_k(x)$
     without scaling $c_k$ by $k_1$ or $k_2$. For standard quadratic tangent majorants (such as
     smoothed $\ell_p$ regularization with $0 < p < 2$ and $\tau > 0$, where $c_k > 0$),
     $\widehat{q}_k(x) \le k_1 q_k(x)$ fails whenever $k_1 < 1$ (since $1 \cdot c_k > k_1 \cdot c_k$),
     and $k_2 q_k(x) \le \widehat{q}_k(x)$ fails whenever $k_2 > 1$. Conversely, the projected
     problem `\eqref{eq:IRW_H_projection_approx}` minimizes the unshifted surrogate
     $\widehat{q}_k^0(x) = \|U_{k+1}^\dagger (Ax - b)\|_2^2 + \lambda \|(L_k^{\mathrm{LU}})^\dagger W_k L x\|_2^2$,
     which satisfies the two-sided $C$-sandwich against $q_k^0 = q_k - c_k$, whereas retaining
     $+ c_k > 0$ in the denominator of $\widehat{q}_k$ shrinks the relative decrease.
- **Counterexamples (`Papers/arxiv_2510_18853/Counterexamples.lean`)**:
  - `counterexample_prop3_upper_factor_pinv`: concrete smoothed $\ell_1$ problem ($p = 1$,
    $\tau = 1$, $d = n = 2$, $A = L = I_2$, $b = (12, 0)$, $x_0 = 0$, $\lambda = 119/25$) where
    at $k = 1$ ($L_{\mathrm{lu},1} \in \mathbb{R}^{2 \times 1}$, $U_{\mathrm{lu},1} = [[1]] \in \mathbb{R}^{1 \times 1}$),
    the $(U_{\mathrm{lu},1})^\dagger$-based threshold is $0$ and the relative decrease holds at
    $y_1 = (3/4)$, yet both `variationalObj` and `irwFunctional` strictly increase
    ($f(x_0) < f(x_1)$), and at $k = 2$ ($d = k = 2$), $(L_{\mathrm{lu},2})^\dagger W_k L Z_2 y = U_{\mathrm{lu},2} y$
    holds identically while $(U_{\mathrm{lu},2})^\dagger W_k L Z_2 (1, 0) \ne U_{\mathrm{lu},2} (1, 0)$.
  - `counterexample_prop3_positive_majorant_shift`: smoothed $\ell_1$ majorant ($p = 1$,
    $\tau = 1$, $\lambda = 1$, $L = I_2$, $x_0 = 0$, $c_k = 4 > 0$) showing: (1) in a $4 \times 2$
    IRW-FLSLU step with $k_1 = \max(\|U^\dagger\|_2^2, \|L_{\mathrm{lu}}^\dagger\|_2^2) = 16/25 < 1$,
    $\widehat{q}_k(x_0) = 20 > k_1 q_k(x_0)$ (violating line 410, whereas adjoining $1$ in
    $\max(k_1, 1)$ restores $\widehat{q}_k \le \max(k_1, 1)\, q_k$), and (2) in a $2 \times 2$
    IRW-FCMRH step, the unshifted surrogate $\widehat{q}_k^0$ satisfies the $\kappa^+(C')^2 - 1 = 9/16$
    bound ($16/25 \ge 9/16$, giving $f(x_1') < f(x_0)$), while keeping $c_k = 4$ depresses the ratio
    to $400/789 < 9/16$.
- **Amended Statements (`Papers/arxiv_2510_18853/Monotonicity.lean`)**:
  `irw_variational_monotone_of_factorization`, `irw_fcmrh_variational_monotone`, and
  `irw_flslu_variational_monotone` use $C = \operatorname{diag}(U_{k+1}^\dagger, (L_k^{\mathrm{LU}})^\dagger)$
  with the unshifted surrogate $\widehat{q}_k^0$, and `irw_variational_monotone_shifted` covers
  the shifted surrogate $\widehat{q}_k^0 + c_k$ ($c_k \ge 0$) with threshold
  $\max(k_1, 1) / \min(k_2, 1) - 1$.

### 3. Section 4, Corollary 3 (lines 421–429): Coupled Subspace Dimension and Constant Shift $c_k$

- **Statement in `arXiv:2510.18853v1`**: For $C = \operatorname{diag}(S_1, S_2)$ with
  $S_1 \in \mathbb{R}^{s_1 \times m}$ and $S_2 \in \mathbb{R}^{s_2 \times d}$, Corollary 3 refers
  to the sketched surrogate `\eqref{eq:H_sketched_projection_IRW}`,
  $\widehat{q}_k^0(x) = \|S_1(Ax - b)\|_2^2 + \lambda \|S_2 W_k L x\|_2^2$, invokes a direct
  adaptation of Proposition 3's proof (which included $+ c_k$), and states monotonicity of $f$
  under the threshold $\kappa(C)^2 - 1$ or $\kappa(C Q)^2 - 1$ for an orthonormal basis $Q$ of
  $\operatorname{range}([[(A Z_k)^T; (W_k L Z_k)^T]^T, [b^T; 0^T]^T]) \subseteq \mathbb{R}^{m + d}$.
- **Discrepancies**:
  1. As in Proposition 3, keeping an unsketched constant shift $c_k > 0$ inside
     $\widehat{q}_k = \widehat{q}_k^0 + c_k$ breaks the two-sided $C$-sandwich against $q_k$
     (specifically violating $\sigma_{\min}^+(C)^2 q_k(x) \le \widehat{q}_k(x)$ whenever
     $\sigma_{\min}^+(C)^2 > 1$); using the unshifted functional $\widehat{q}_k^0$ of
     `\eqref{eq:H_sketched_projection_IRW}` against $q_k^0 = q_k - c_k$ yields the exact
     two-sided $C$-sandwich.
  2. The second block of $(Ax - b, \sqrt{\lambda}\, W_k L x) \in \mathbb{R}^{m + d}$ carries
     the factor $\sqrt{\lambda}$; omitting $\sqrt{\lambda}$ on $W_k L Z_k$ in line 425 yields
     the wrong subspace of $\mathbb{R}^{m + d}$ whenever $\lambda \ne 1$, so the corrected
     restriction uses an orthonormal basis $Q \in \mathbb{R}^{(m + d) \times r}$ of
     $$
     \operatorname{range}\begin{bmatrix} A Z_k & b \\ \sqrt{\lambda}\, W_k L Z_k & 0 \end{bmatrix}.
     $$
- **Counterexample (`Papers/arxiv_2510_18853/Counterexamples.lean`)**:
  - `counterexample_cor3_unshifted_constant` constructs a smoothed $\ell_1$ problem ($p = 1$,
    $\tau = 1$, $A = L = I_2$, $b = (20, 0)$, $x_0 = 0$, $\lambda = 907/25$, $c_k = 3628/25 > 0$)
    showing: (1) for $S_1 = S_2 = 2 I_2$ ($C = \operatorname{diag}(S_1, S_2)$ with
    $\kappa^+(C) = 1$ and $\sigma_{\min}^+(C)^2 = 4$),
    $\neg(\sigma_{\min}^+(C)^2 q_k(x) \le \widehat{q}_k(x))$ for every $x$, whereas
    $\widehat{q}_k^0$ satisfies $\sigma_{\min}^+(C)^2 q_k^0(x) \le \widehat{q}_k^0(x) \le \|C\|_2^2 q_k^0(x)$;
    and (2) for $S_1' = \operatorname{diag}(21, 31)$, $S_2' = 5 I_2$,
    $C' = \operatorname{diag}(S_1', S_2')$, and 1-step `flexHessRun` ($Z_1 = [1, 2]^T$), an
    orthonormal basis $Q_{\mathrm{paper}} \in \mathbb{R}^{4 \times 2}$ of the unscaled range
    `range([[A Z_1, b]; [W_k L Z_1, 0]])` gives $\kappa^+(C' Q_{\mathrm{paper}}) = 1$
    ($\kappa^+(C' Q_{\mathrm{paper}})^2 - 1 = 0$) and strict decrease of $\widehat{q}_k^{0\prime}$
    at $x_1 = Z_1(1) = (1, 2)$, yet $f(x_0) < f(x_1)$.
- **Amended Statements (`Papers/arxiv_2510_18853/Monotonicity.lean`)**:
  `sketched_irw_variational_monotone_subspace` and `sketched_irw_variational_monotone` state the
  descent bound for the unshifted functional $\widehat{q}_k^0$ on $Q \in \mathbb{R}^{(m + d) \times r}$
  with $\sqrt{\lambda}$-weighted coupled vectors $(Ax - b, \sqrt{\lambda}\, W_k L x)$.

### 4. Section 5.3, Equation `\eqref{Asolve}` (line 478): $\lambda$ vs. $\lambda^2$ Regularization Parameter

- **Statement in `arXiv:2510.18853v1`**: Equation `\eqref{Asolve}` writes
  $\mathbf{y}_k(\lambda) = \arg\min \{\|\mathbf{A}_k \mathbf{y} - \mathbf{b}_k\|_2^2 + \lambda \|\mathbf{L}_k \mathbf{y}\|_2^2\} = (\mathbf{A}_k^T \mathbf{A}_k + \lambda^2 \mathbf{L}_k^T \mathbf{L}_k)^{-1} \mathbf{A}_k^T \mathbf{b}_k$.
- **Note**: The normal-equation inverse uses $\lambda^2$ while the objective uses $\lambda$, which
  differ whenever $\lambda \notin \{0, 1\}$ and $\mathbf{L}_k \mathbf{y} \ne \mathbf{0}$.
- **Counterexample & Amended Statements (`Papers/arxiv_2510_18853/VariationalMajorant.lean`)**:
  `counterexample_asolve_lam_sq` exhibits $A_k = L_k = I_1$, $b_k = (1)$, $\lambda = 2$, where
  `y_lit = (A_kᵀ A_k + λ² L_kᵀ L_k)⁻¹ A_kᵀ b_k = (1/5)` fails to minimize `genTikhonovObjective`
  ($18/25 > 2/3$ achieved at `y_min = (1/3)`). `genTikhonovObjective`, `genTikhonovMatrix` (aliasing
  `Matrix.genTikhonovRegMatrix`), and `isLeast_genTikhonovObjective_iff_normal_eq` formalize the
  consistent single-parameter formulation with $\mu \ge 0$.

## Source & Attribution

- **Title**: *Flexible inner-product free Krylov methods for inverse problems*
- **Author(s)**: Malena Sabaté Landman
- **Copyright**: Copyright © 2025 Malena Sabaté Landman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18853 (`arXiv:2510.18853v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algorithms, and theorems of Sections 1–5 of
`arXiv:2510.18853v1` in Lean 4 (`v4.36.0`), verified with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Preliminaries**: Generalized condition number $\kappa^+(M) = \|M\|_2 / \sigma_{\min}^+(M)$,
  Moore–Penrose pseudoinverse singular values and two-sided norm bounds on $\operatorname{range}(U)$,
  block-diagonal singular-value characterization, and isometric subspace restrictions.
- **Section 2 (Variational & Tikhonov Formulations)**: Variational regularization objectives
  $f(x) = \|Ax - b\|_2^2 + \lambda R(Lx)$, quadratic tangent majorants
  $q_k(x) = \|Ax - b\|_2^2 + \lambda \|W_k L x\|_2^2 + c_k$, standard and general-form
  Tikhonov subproblems, $A$-weighted pseudoinverses, and Schur oblique projectors.
- **Section 3 (Flexible Hessenberg Processes)**:
  - **Algorithm 1**: Flexible Hessenberg process (`flexHessRun`) with partial pivoting, invariant
    relation $A Z_k = V_{k+1} H_k$, pivoted unit lower trapezoidal structure of $V_{k+1}$, nested
    bases $Z_j \subseteq Z_k$, and lucky breakdown characterization.
  - **Algorithm 2**: Flexible generalized Hessenberg process (`flexGenHessRun`) for rectangular
    systems $A \in \mathbb{R}^{m \times n}$, invariant relations $A Z_k = U_{k+1} H_k$ and
    $A^T U_{k+1} = V_{k+1} T_{k+1}$, and non-degenerate rectangular witnesses.
- **Section 4 (Objective Monotonicity & Discrepancy Analysis)**:
  - **Lemma 1** (`monotone_of_two_sided_bound`, `monotone_of_isLeast_subspace_two_sided_bound`):
    relative-decrease monotonicity under a two-sided surrogate sandwich.
  - **Proposition 1 & Corollary 1** (`residual_monotone_of_factorization`, `fcmrh_residual_monotone`,
    `flslu_residual_monotone`, `sketched_residual_monotone_subspace`, `sketched_residual_monotone`):
    residual norm monotonicity for FCMRH, FLSLU, and sketched S&S-FCMRH / S&S-FLSLU.
  - **Proposition 2** (`hybrid_tikhonov_monotone_of_factorization`, `hfcmrh_tikhonov_monotone`,
    `hflslu_tikhonov_monotone`): Tikhonov objective monotonicity for H-FCMRH and H-FLSLU.
  - **Corollary 2, Proposition 3, and Corollary 3** (amended bounds in `Monotonicity.lean` and
    counterexamples to the unguarded statements in `Counterexamples.lean`; see `## Formalization Notes`).
- **Section 5 (Numerical Considerations)**: Smoothed $\ell_p$ regularization weights ($0 < p \le 2$)
  and verified quadratic tangent majorant (`isQuadTangentMajorant_lpSmoothReg`), 1D discrete
  gradient matrix (`diffMat1D`), projected generalized Tikhonov optimality (`counterexample_asolve_lam_sq`
  and uniform-$\mu$ repair), and WGCV numerator identities (`wgcv_numerator_eq`).

Section 6 of `arXiv:2510.18853v1` consists of numerical experiments and simulated low-precision
MATLAB benchmarks, and Section 7 summarizes conclusions and future work; those empirical benchmarks
are outside the scope of this formalization.

## Module Inventory

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Preliminaries ($\kappa(M)$, SVD, sketching) | `Papers/arxiv_2510_18853/SpectralConditioning.lean` | `posCondNumber`, `posCondNumber_pinv`, `posCondNumber_fromBlocks_zero_sq`, `sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols` |
| Section 2 (IRW, Tikhonov, WGCV) | `Papers/arxiv_2510_18853/VariationalMajorant.lean` | `variationalObj`, `irwMajorantQuad`, `IsQuadTangentMajorant`, `isQuadTangentMajorant_lpSmoothReg`, `aWeightedPinv`, `schurObliqueProj`, `genTikhonovObjective`, `counterexample_asolve_lam_sq`, `wgcv_numerator_eq` |
| Section 3, Algorithm 1 (FCMRH) | `Papers/arxiv_2510_18853/FlexibleHessenberg.lean` | `IsUnitLowerTrap`, `pivotArgmax`, `flexHessStep`, `flexHessRun`, `flexHessRun_spec`, `flexHessRun_lucky_breakdown` |
| Section 3, Algorithm 2 (FLSLU) | `Papers/arxiv_2510_18853/FlexibleGeneralizedHessenberg.lean` | `FlexGenHessState`, `flexGenHessStep`, `flexGenHessRun`, `flexGenHessRun_spec`, `exists_flexGenHessRun_witness_fin_three_two` |
| Section 4 (Lemma 1, Props. 1–3, Cors. 1–3) | `Papers/arxiv_2510_18853/Monotonicity.lean` | `monotone_of_two_sided_bound`, `fcmrh_residual_monotone`, `flslu_residual_monotone`, `sketched_residual_monotone`, `hfcmrh_tikhonov_monotone`, `sketched_hybrid_tikhonov_monotone`, `irw_fcmrh_variational_monotone`, `irw_flslu_variational_monotone`, `sketched_irw_variational_monotone`, `exists_irw_fcmrh_descent_witness_fin_two` |
| Section 4 (Discrepancy Counterexamples) | `Papers/arxiv_2510_18853/Counterexamples.lean` | `counterexample_cor2_unscaled_sketch`, `counterexample_cor2_unscaled_sketch_unit_lam`, `counterexample_prop3_upper_factor_pinv`, `counterexample_prop3_positive_majorant_shift`, `counterexample_cor3_unshifted_constant` |
| Root re-export | `Papers/arxiv_2510_18853.lean` | Re-exports all six modules in `namespace Papers.arxiv_2510_18853` |
