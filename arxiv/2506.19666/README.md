# Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Eva Mikušová and Iveta Hnětynková, *"Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"* (`arXiv:2506.19666v1`).

## Formalization Notes

The notes below record two statement discrepancies in Section 4.1 identified while formalizing Eva Mikušová and Iveta Hnětynková, *"Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"* (`arXiv:2506.19666v1`, `arxivSubmission.tex`).

### 1. Preconditioner Index in Section 4.1 Orthogonality Remark (Line 496)

- **Source location**: `arxivSubmission.tex`, Section 4.1 ("Comparison to FLSQR"), line 496 (`arXiv:2506.19666v1`).
- **Source statement**:
  > *"Recall that $\tilde{v}_2$ is orthogonal to $\tilde{v}_1$, whereas $v_2$ is $M_2^{-1}$-orthogonal to $v_1$. Therefore, the condition $\beta_2 v_1 = \tilde{t}_{1,2} \tilde{v}_1$ is satisfied when $v_2$ is both orthogonal and $M_1^{-1}$-orthogonal to $v_1$."*
- **Note**: In 1-based paper indexing ($v_1, v_2$ corresponding to `ffgkV ... 0`, `ffgkV ... 1` in 0-based Lean indexing, and $M_1, M_2$ corresponding to `M 0`, `M 1`), Theorem 1 (Eq. (11)) guarantees $v_{k+1} \perp_{M_i^{-1}} v_i$ for $1 \le i \le k$. Setting $k = 1$ yields that $v_2$ is **$M_1^{-1}$-orthogonal** to $v_1$ ($\langle v_2, M_1^{-1} v_1 \rangle = 0$), which is the identity used in the immediately following sentence (*"when $v_2$ is both orthogonal and $M_1^{-1}$-orthogonal to $v_1$"*). For varying positive-definite preconditioners $M_1 \neq M_2$, $v_2$ need not be $M_2^{-1}$-orthogonal to $v_1$.
- **Formalization & Counterexample**:
  - The intended $M_1^{-1}$-orthogonality ($v_2 \perp_{M_1^{-1}} v_1$) and its consequence for $\beta_2 v_1 = \tilde{t}_{1,2} \tilde{v}_1$ when $M_1 = c I$ are proved in `Papers/arxiv_2506_19666/FastFlexibleGKOrthogonality.lean` (`ffgk_orthogonality_v_precond`) and `Papers/arxiv_2506_19666/ComparisonFLSQR.lean` (`ffgk_orthog_v_one_zero_of_smul_one`, `ffgkZ_span_two_eq_fgkZ_span_two_of_smul_one`).
  - A concrete counterexample to $M_2^{-1}$-orthogonality between $v_2$ and $v_1$ is formalized in `Papers/arxiv_2506_19666/ComparisonWitnesses.lean` (`Papers.arxiv_2506_19666.exists_ffgk_v_one_not_orthog_M1_inv_v_zero`): on $A \in \mathbb{R}^{3 \times 3}$, $b = e_1$, $x_0 = 0$, $M_1 = I$, and $M_2 = \mathrm{diag}(1, \tfrac{1}{2}, \tfrac{1}{4})$ (satisfying all positive-definiteness and non-breakdown hypotheses), we have $\langle v_2, M_1^{-1} v_1 \rangle = 0$ whereas $\langle v_2, M_2^{-1} v_1 \rangle = -\frac{4300}{81 \alpha_2 \beta_2} \neq 0$.

### 2. Two-Condition Necessity for Two-Step Search-Subspace Equality in Section 4.1 (Line 499)

- **Source location**: `arxivSubmission.tex`, Section 4.1 ("Comparison to FLSQR"), lines 494–499 (`arXiv:2506.19666v1`).
- **Source statement**:
  > *"Comparing the two formulas, we see that $\mathrm{span}\{z_1, z_2\} = \mathrm{span}\{\tilde{z}_1, \tilde{z}_2\}$ if $\beta_2 v_1 = \tilde{t}_{1,2} \tilde{v}_1$ or if $M_2^{-1} v_1 \in \mathrm{span}\{M_1^{-1} v_1\} = \mathrm{span}\{z_1\}$. ... If neither of the two conditions above is satisfied, then $\mathrm{span}\{z_1, z_2\} \neq \mathrm{span}\{\tilde{z}_1, \tilde{z}_2\}$ and FLSQR and FaFLSQR can generate different approximations."*
- **Note**: From Eq. (22), $\alpha_2 z_2 = M_2^{-1} A^T u_2 - \beta_2 M_2^{-1} v_1$ and $\tilde{t}_{2,2} \tilde{z}_2 = M_2^{-1} A^T u_2 - \tilde{t}_{1,2} M_2^{-1} \tilde{v}_1$, so $\tilde{t}_{2,2} \tilde{z}_2$ differs from $\alpha_2 z_2$ by a nonzero scalar multiple of $M_2^{-1} v_1$ whenever $\beta_2 v_1 \neq \tilde{t}_{1,2} \tilde{v}_1$. However, $\mathrm{span}\{z_1, z_2\} = \mathrm{span}\{\tilde{z}_1, \tilde{z}_2\}$ requires $M_2^{-1} v_1 \in \mathrm{span}\{z_1, z_2\}$ rather than $M_2^{-1} v_1 \in \mathrm{span}\{z_1\}$. Whenever $M_2^{-1} A^T u_2 \in \mathrm{span}\{z_1, M_2^{-1} v_1\}$ (with $z_1, z_2$ linearly independent), both $z_2$ and $\tilde{z}_2$ lie in the 2-dimensional plane $\mathrm{span}\{z_1, M_2^{-1} v_1\}$, so $\mathrm{span}\{z_1, z_2\} = \mathrm{span}\{\tilde{z}_1, \tilde{z}_2\}$ holds even when both $\beta_2 v_1 = \tilde{t}_{1,2} \tilde{v}_1$ and $M_2^{-1} v_1 \in \mathrm{span}\{z_1\}$ fail.
- **Formalization & Counterexample**:
  - A concrete counterexample on an invertible $3 \times 3$ matrix $A = \begin{pmatrix} 3 & 4 & 0 \\ 7 & 0 & 4 \\ 0 & 14/5 & -3 \end{pmatrix}$ ($\det A = 252/5$), $b = e_1$, $x_0 = 0$, $M_1 = \mathrm{diag}(1, 2/5, 1)$, and $M_2 = I_3$ satisfying 2-step non-breakdown for FFGK, FGK, and FCGLS is formalized in `Papers/arxiv_2506_19666/ComparisonSpanCounterexample.lean` (`Papers.arxiv_2506_19666.exists_fgk_ffgk_span_two_eq_without_cond`): neither $\beta_2 v_1 = \tilde{t}_{1,2} \tilde{v}_1$ nor $M_2^{-1} v_1 \in \mathrm{span}\{z_1\}$ holds, yet $\mathrm{span}\{z_1, z_2\} = \mathrm{span}\{\tilde{z}_1, \tilde{z}_2\} = \mathbb{R} \times \mathbb{R} \times \{0\}$ and the 2-step FaFLSQR and FLSQR iterates coincide.
  - The sharp necessary-and-sufficient 3-way criterion (`ffgkZ_span_two_eq_fgkZ_span_two_iff`) and the repaired separation theorems under $M_2^{-1} A^T u_2 \notin \mathrm{span}\{z_1, M_2^{-1} v_1\}$ (`ffgkZ_span_two_ne_fgkZ_span_two_of_not_cond` and `faflsqrIterate_two_ne_flsqrIterate_two_of_not_cond`) are proved in `Papers/arxiv_2506_19666/ComparisonFLSQR.lean` and `Papers/arxiv_2506_19666/EquivalenceFCGLS.lean`.

## Source & Attribution

- **Title**: *Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization*
- **Author(s)**: Eva Mikušová, Iveta Hnětynková
- **Copyright**: Copyright © 2025 Eva Mikušová, Iveta Hnětynková (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19666 (`arXiv:2506.19666v1`, 2025-06-24; arXiv `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, algorithms, lemmas, propositions, theorems, and exact-arithmetic remarks across Sections 1–5 (including the exact-arithmetic Modified FCGLS and collinearity identities in Section 5.1) and the Appendix of `arxivSubmission.tex` (`arXiv:2506.19666v1`) are formalized on `EuclideanSpace ℝ (Fin m)` / `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin m) (Fin n) ℝ`, using 0-based indexing (`k = 0, 1, ...` corresponding to 1-based paper iteration indices `1, 2, ...`).
- **Scope boundaries**: Empirical wall-clock timing comparisons in Section 4.3 and floating-point rounding experiments / image deblurring and tomography benchmarks in Section 5 are computational experiments outside the formal scope (while Section 5.1's exact-arithmetic identities are formalized, and Section 6 contains prose conclusions). The structural comparison examples in Section 4.1 are formalized via explicit $\mathbb{R}^{3 \times 3}$ witnesses in [`ComparisonWitnesses.lean`](Papers/arxiv_2506_19666/ComparisonWitnesses.lean) and [`ComparisonSpanCounterexample.lean`](Papers/arxiv_2506_19666/ComparisonSpanCounterexample.lean).

## Module Overview

All modules export into `namespace Papers.arxiv_2506_19666` and are re-exported by the umbrella module [`Papers/arxiv_2506_19666.lean`](Papers/arxiv_2506_19666/):

1. [`FlexibleGK.lean`](Papers/arxiv_2506_19666/FlexibleGK.lean) (Section 2, Algorithm 1):
   Equivalence between $\|b - A x\|_2^2$ and $(A^T A)$-energy-norm minimization (Eq. (2)), Flexible Golub–Kahan (FGK) recursive sequences (`fgkU`, `fgkV`, `fgkZ`, `fgkNCoeff`, `fgkTCoeff`, `fgkBetaZero`), matrix assemblers (`fgkUMat`, `fgkVMat`, `fgkZMat`, `fgkNMat`, `fgkTMat`), and `FGKNoBreakdown`.
2. [`FlexibleGKOptimality.lean`](Papers/arxiv_2506_19666/FlexibleGKOptimality.lean) (Section 2, Eqs. (3)–(4)):
   Upper-triangular/Hessenberg structural properties, column orthonormality of $\tilde{U}_k$ and $\tilde{V}_k$, matrix factorizations $A \tilde{Z}_k = \tilde{U}_{k+1} \tilde{N}_{k+}$ and $A^T \tilde{U}_k = \tilde{V}_k \tilde{T}_k$, and FLSQR subspace least-squares optimality (`flsqrIterate_isLeast_norm_residual`, `flsqrIterate_unique_minimizer`).
3. [`FlexibleCGLS.lean`](Papers/arxiv_2506_19666/FlexibleCGLS.lean) (Section 2 & Section 5.1, Algorithm 2):
   Flexible CGLS (FCGLS) recursive sequences (`fcglsX`, `fcglsR`, `fcglsS`, `fcglsSHat`, `fcglsP`, `fcglsQ`, `fcglsGamma`, `fcglsTheta`), `FCGLSNoBreakdown`, exact-arithmetic Modified FCGLS identity $q_k = A p_k$, residual identity $r_k = b - A \hat{x}_k$, and search-subspace equality $\mathrm{span}\{p_0, \dots, p_{k-1}\} = \mathrm{span}\{\hat{s}_0, \dots, \hat{s}_{k-1}\}$.
4. [`FlexibleCGLSOrthogonality.lean`](Papers/arxiv_2506_19666/FlexibleCGLSOrthogonality.lean) (Section 2, Section 4.2 & Appendix, Lemma 1, Eqs. (5), (23), (27)):
   Mutual orthogonality of $q_k$, $(A^T A)$-conjugacy of $p_k$, residual orthogonality $r_k \perp q_i$ (Lemma 1), positivity of $\gamma_k$, step identity $\langle s_{k+1}, \hat{s}_i \rangle = 0$ and one-sided $M_i^{-1}$-orthogonality of normal residuals $s_k$ (Eq. (27)), FLSQR-type subspace optimality of FCGLS iterates (Eq. (5)), and the span recurrence (Eq. (23)).
5. [`FastFlexibleGK.lean`](Papers/arxiv_2506_19666/FastFlexibleGK.lean) (Section 3.1, Algorithm 3, Eqs. (9)–(10)):
   Fast Flexible Golub–Kahan (FFGK) recursive sequences (`ffgkU`, `ffgkV`, `ffgkZ`, `ffgkNCoeff`, `ffgkAlpha`, `ffgkBeta`), matrix assemblers (`ffgkUMat`, `ffgkVMat`, `ffgkZMat`, `ffgkNMat`, `ffgkLMat`), `FFGKNoBreakdown`, column orthonormality of $U_k$, and matrix factorizations $A Z_k = U_{k+1} N_{k+}$ and $A^T U_k = V_k L_k^T$.
6. [`FastFlexibleGKOrthogonality.lean`](Papers/arxiv_2506_19666/FastFlexibleGKOrthogonality.lean) (Sections 3.1–3.2, Theorem 1, Eqs. (11)–(13)):
   Base-step identity $\langle v_k, z_{k-1} \rangle = 0$ (Eq. (12)), one-sided $M_i^{-1}$-orthogonality $v_k \perp_{M_i^{-1}} v_i$ ($i < k$), upper triangularity and unit determinant of $V_k^T Z_k$, linear independence of $\{v_0, \dots, v_{k-1}\}$ and $\{z_0, \dots, z_{k-1}\}$, and injectivity of $N_{k+}$.
7. [`FastFlexibleGKConstPrecond.lean`](Papers/arxiv_2506_19666/FastFlexibleGKConstPrecond.lean) (Section 3 & Section 3.1 Remark, Eqs. (6)–(8)):
   Constant-preconditioner reduction ($M_j = M_0$): $V_k^T Z_k = I_k$, weighted column orthonormality (`Matrix.IsWeightedOrthonormalCols`), collapse of $N_{k+}$ to lower bidiagonal $\breve{L}_{k+}$ and short 3-term $u$-recurrence $\beta_{j+1} u_{j+1} = A z_j - \alpha_j u_j$, preconditioned Krylov subspace bases $\mathcal{K}_k(A M_0^{-1} A^T, b - A x_0)$ and $\mathcal{K}_k(M_0^{-1} A^T A, M_0^{-1} A^T(b - A x_0))$, and standard Golub–Kahan specialization ($M_j = I$, `Matrix.IsGolubKahanBidiag`).
8. [`FastFlexibleLSQR.lean`](Papers/arxiv_2506_19666/FastFlexibleLSQR.lean) (Section 3.3, Eqs. (14)–(15)):
   Projected residual identity $\|b - A(x_0 + Z_k y)\|_2 = \|N_{k+} y - \beta_0 e_0\|_2$, pseudoinverse projected solution `faflsqrCoeff`, direct iterate `faflsqrIterate`, and existence and uniqueness of the FaFLSQR residual-norm minimizer over $x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$.
9. [`FastFlexibleLSQRQR.lean`](Papers/arxiv_2506_19666/FastFlexibleLSQRQR.lean) (Section 3.3, Eq. (16)):
   Constructive incremental Givens QR factorization $Q_k [N_{k+}, \beta_0 e_0] = [G_k, f_k; 0, \Phi_{k+1}]$ via `Matrix.givensMatrix`, unitarity of $Q_k$, upper triangularity and prefix invariance of $G_k$ and $f_k$, Pythagorean identity $\|N_{k+} y - \beta_0 e_0\|_2^2 = \|G_k y - f_k\|_2^2 + \Phi_{k+1}^2$, invertibility of $G_k$, and $\|b - A x_k\|_2 = |\Phi_{k+1}|$.
10. [`FastFlexibleLSQRUpdate.lean`](Papers/arxiv_2506_19666/FastFlexibleLSQRUpdate.lean) (Section 3.3, Eq. (17), Algorithm 4):
    Direction matrix $D_k = Z_k G_k^{-1}$ (`faflsqrDMat`), update vectors $d_k$ (`faflsqrD`), short-term triangular update recurrence $d_k = g_{k,k}^{-1}(z_k - \sum_{i < k} g_{i,k} d_i)$ (Eq. (17)), and algebraic equivalence between the iterative FaFLSQR update (`faflsqrIterUpdate`, Algorithm 4) and the direct solution `faflsqrIterate`.
11. [`HybridFaFLSQR.lean`](Papers/arxiv_2506_19666/HybridFaFLSQR.lean) (Section 3.4, Eq. (18)):
    Standard Hybrid FaFLSQR Tikhonov objective (`hybridFaflsqrObjective`), closed-form solution via `Matrix.tikhonovMatrix`, unique global optimality on projected coordinates across all regularization parameters $\lambda \in \mathbb{R}$ under `FFGKNoBreakdown` (and unconditionally for $\lambda \neq 0$), coefficient norm contraction, and zero-regularization limit $\lambda \to 0$.
12. [`GeneralizedHybridFaFLSQR.lean`](Papers/arxiv_2506_19666/GeneralizedHybridFaFLSQR.lean) (Section 3.4, Eq. (19)):
    Generalized Hybrid FaFLSQR Tikhonov objective (`genHybridFaflsqrObjective`) with general regularization matrix $J$, stacked least-squares reformulation `[N_{k+}; λ J]`, positive definiteness of $N_{k+}^T N_{k+} + \lambda^2 J^T J$ under trivial-intersection or `FFGKNoBreakdown`, unique global optimality on projected coordinates and full-space iterates across all $\lambda \in \mathbb{R}$ under `FFGKNoBreakdown`, and specialization $J = I$.
13. [`ComparisonFLSQR.lean`](Papers/arxiv_2506_19666/ComparisonFLSQR.lean) (Section 4.1, Eqs. (20)–(22), Table 1):
    Step-0 and step-1 alignment between FFGK and FGK ($\tilde{u}_0 = u_0$, $\mathrm{span}\{\tilde{z}_0\} = \mathrm{span}\{z_0\}$, $\tilde{u}_1 = u_1$, 1-step iterate equality `faflsqrIterate_one_eq_flsqrIterate_one`), sufficient and exact necessary-and-sufficient two-step subspace coincidence criteria (`ffgkZ_span_two_eq_fgkZ_span_two_of_cond`, `ffgkZ_span_two_eq_fgkZ_span_two_iff`), repaired separation theorem (`ffgkZ_span_two_ne_fgkZ_span_two_of_not_cond`), and scalar-identity criterion $M_0 = c I$.
14. [`EquivalenceFCGLS.lean`](Papers/arxiv_2506_19666/EquivalenceFCGLS.lean) (Section 4.2 & Section 5.1, Theorem 3, Eq. (23)):
    Span recurrence (Eq. (23)) for FFGK, non-breakdown transfer (`FFGKNoBreakdown → FCGLSNoBreakdown`), explicit alternating-sign proportionality scalars $\eta_k$ (`ffgkFcglsEta`) relating $v_k = \eta_k s_k$ and $z_k = \eta_k \hat{s}_k$, exact iterate equivalence `fcglsX = faflsqrIterate = faflsqrIterUpdate`, collinearity of FaFLSQR update vectors $d_k$ and FCGLS search directions $p_k$ (Section 5.1), and two-step iterate coincidence/separation criteria with FLSQR.
15. [`ComparisonWitnesses.lean`](Papers/arxiv_2506_19666/ComparisonWitnesses.lean) (Section 4.1):
    Concrete $\mathbb{R}^{3 \times 3}$ witnesses satisfying all non-breakdown and positive-definiteness assumptions: separation of 2-step subspaces and iterates for varying preconditioners (`exists_fgk_ffgk_span_two_ne_and_iterate_ne`), coincidence when $M_0 = I \neq M_1$ (`exists_fgk_ffgk_span_two_eq_with_varying_precond`), and a counterexample (`exists_ffgk_v_one_not_orthog_M1_inv_v_zero`) documenting the Section 4.1 line-496 index slip.
16. [`ComparisonSpanCounterexample.lean`](Papers/arxiv_2506_19666/ComparisonSpanCounterexample.lean) (Section 4.1, line 499):
    Invertible $\mathbb{R}^{3 \times 3}$ counterexample (`exists_fgk_ffgk_span_two_eq_without_cond`) showing that 2-step search subspaces and iterates can coincide even when both conditions in Section 4.1 line 494–495 fail.
