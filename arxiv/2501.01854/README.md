# Formalization of *On extending the class of convex functions* (`arXiv:2501.01854`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes document minor typographical and boundary discrepancies encountered in the compiled LaTeX source `conference_101719.tex` (`arXiv:2501.01854`) during formalization:

1. **Implicit symmetry and M-matrix equivalence in Theorem 1 (`conference_101719.tex`, lines 91, 120–126, 130, 146)**:
   - In the proof of Theorem 1, the Hessian of $f(p) = p^\top W \log(p)$ is written as $D_{1/p} (D_p W + W D_p - D_{W p}) D_{1/p}$, which agrees with the exact Hessian $D_{1/p} (D_p W + W^\top D_p - D_{W^\top p}) D_{1/p}$ when $W$ is symmetric (as noted in the Conclusion, line 333, and standard when calling $W$ positive definite). For a non-symmetric row diagonally dominant M-matrix such as $W = \begin{bmatrix} 1 & -0.9 \\ -1.9 & 2 \end{bmatrix}$, the displayed middle factor $D_p W + W D_p - D_{W p}$ is not symmetric and differs from $D_p W + W^\top D_p - D_{W^\top p}$, although $p^\top W \log(p)$ itself remains convex on $\mathbb{R}_+^n$ (`convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant`, witnessed on $\mathbb{R}_+^2$ by `convexOn_weightedLog_nonsymm_witness`).
   - Line 146 summarizes the Z-matrix and row diagonal-dominance conditions as *"or equivalently $W$ is an M-matrix"*; a Z-matrix with nonnegative row sums is indeed an M-matrix, whereas general M-matrices need not be row diagonally dominant. Theorem 1 is formalized both for symmetric row diagonally dominant M-matrices (`convexOn_weightedLog`) and in the general row diagonally dominant M-matrix setting (`convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant`).

2. **Typographical variable swap in Corollary 2 (`conference_101719.tex`, lines 155–162)**:
   - Lines 155–162 write $p^\top W \log(p) = q^\top W^{-1} \log(q)$ with $q = W p$ and conclude convexity on $\mathcal{R}^+$ (instead of $p^\top \log(W p) = q^\top W^{-1} \log(q)$ on $\mathcal{R}_+^n$). Corollary 2 (`convexOn_weightedArgLog`) formalizes the intended identity `weightedArgLog (A⁻¹) p = weightedLog A (A⁻¹ *ᵥ p)` on `Optimization.positiveOrthant ι`.

3. **Omitted global factor of $2$ in the Hessian of Theorem 3 (`conference_101719.tex`, lines 187 and 191)**:
   - For $f(p) = p^\top W p^2$ with symmetric $W$, the true Hessian is $\nabla^2 f(p) = 2(W D_p + D_p W + D_{W p})$, whereas lines 187 and 191 omit the overall factor of $2$ (writing $W D(p) + D(p) W + D(W p)$ and diagonal block $3u$ rather than $6u$ at $p = e_1$). Scaling by $2 > 0$ leaves positive semidefiniteness and the condition $W_{i,i} \ge \frac{1}{3} \sum_{j \neq i} W_{i,j}$ unchanged (`cubicFormHessian`, `convexOn_cubicForm_nonnegOrthant`).

4. **Notation and odd-degree SOS-convexity domain in Theorem 5 (`conference_101719.tex`, lines 268, 281, 296)**:
   - Line 281 writes $D_{W_0 p^{k-2}}$ as shorthand for the diagonal matrix $D_{p^{k-2}} D_{W_0 p^k}$ (with diagonal entries $p_i^{k-2} \sum_{j \neq i} W_{i,j} p_j^k$; see `powerFormHessian_eq_tilted_add_offDiag`).
   - Lines 268 and 296 state that for odd $k$, $(p^k)^\top W p^k$ is *"convex and SOS-convex over $R_+^n$"*. For odd $k \ge 3$, $y^\top \nabla^2 f(p) y$ can take negative values outside $\mathbb{R}_{\ge 0}^n$ (e.g., for $k = 3$ and $W = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ at $p = (-1, 10)$, proved in `not_isSOSConvex_powerPoly_three_witness`), so the polynomial is not globally SOS-convex on $\mathbb{R}^n$, whereas under the positive-orthant parameterization $p_i = z_i^2$ the quadratic form $y^\top \nabla^2 f(z^2) y$ is an explicit sum of squares (`isSumSq_powerOddHessianSquareSubPoly`).

5. **Minor diagonal factor in the $2 \times 2$ minor of Theorem 6 (`conference_101719.tex`, lines 315 and 327)**:
   - In the $(2, 2)$ entry of the $2 \times 2$ principal minor (line 315), $2 W_{j,j} + 2 W_{1,j} \log(M)$ is printed as $W_{j,j} + 2 W_{1,j} \log(M)$ (captured in `det_weightedExpMiddleMinor2x2_logShift`), and line 327 writes $\sum_{i=0}^n p_i e^{p_i}$ omitting the diagonal weights $W_{i,i} \ge 0$ (`weightedExp_eq_sum_diag`). Neither affects the asymptotic negativity of the determinant for large $M$ or the sufficiency argument (`convexOn_weightedExp_iff`).

## Source & Attribution

- **Title**: *On extending the class of convex functions*
- **Author(s)**: Shravan Mohan
- **Copyright**: Copyright © 2025 Shravan Mohan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01854v1 (`arXiv:2501.01854v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all main theorems, corollaries, and illustrative examples from the compiled LaTeX source `conference_101719.tex` (`arXiv:2501.01854`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms, stated over finite index types `ι` using canonical `Mathlib` and `PaperLib` carriers (`ConvexOn`, `Optimization.positiveOrthant`, `Optimization.IsPosynomialFun`, `Optimization.SumOfSquares.IsSOSConvex`, `Matrix.PosSemidef`, `Matrix.IsMMatrix`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsRowDiagDominant`, and `Matrix.IsEntrywiseNonneg`).

## Module Structure & Main Results

All Lean declarations reside in `namespace Papers.arxiv_2501_01854` and are exported via `Papers/arxiv-2501.01854.lean`:

1. **`Papers/arxiv-2501.01854/HessianConvexity.lean`** (Section 2 & Section 3 bivariate example):
   - `convexOn_of_line_deriv2_nonneg`, `convexOn_univ_of_line_deriv2_nonneg`, and `not_convexOn_of_line_deriv2_neg`: directional second-derivative criteria for convexity and non-convexity on convex domains.
   - `convexOn_of_hessianQuadForm_nonneg` and `not_convexOn_of_hessianQuadForm_neg`: matrix-valued Hessian quadratic-form criteria.
   - `posSemidef_diagonal_mul_mul_diagonal_iff`: Sylvester congruence invariance of positive semidefiniteness under positive diagonal scaling.
   - `convexOn_comp_mulVec_of_mapsTo` and `convexOn_comp_affine_of_mapsTo`: preservation of convexity under linear and affine maps.
   - `bivariateQuadQuartic`, `det_bivariateQuadQuarticHessian`, and `not_convexOn_bivariateQuadQuartic_positiveOrthant`: Section 3 example $f(x, y) = x^2 y^2$, whose Hessian has determinant $-12 x^2 y^2$ and is non-convex on the positive orthant.

2. **`Papers/arxiv-2501.01854/WeightedEntropy.lean`** (Section 3, Theorem 1 & Corollary 2):
   - `weightedLog`, `weightedLog_one`, `weightedLogHessian`, and `weightedLogHessian_eq_diagonal_mul_weightedLogMiddle`: the weighted entropy-like function $p^\top W \log(p)$, its specialization at $W = I$ to negative Shannon entropy, and its congruence-factored Hessian.
   - `convexOn_weightedLog` and `convexOn_weightedLog_of_posDef` (**Theorem 1**): convexity of $p^\top W \log(p)$ on `Optimization.positiveOrthant ι` for any symmetric row diagonally dominant (positive definite) M-matrix $W$, together with converse necessity (`isZMatrix_and_isRowDiagDominant_of_weightedLogMiddle_posSemidef`) and separation witnesses (`convexOn_weightedLog_nonsymm_witness`, `not_convexOn_weightedLog_nonMMatrix_witness`).
   - `weightedArgLog`, `convexOn_weightedArgLog`, and `convexOn_weightedArgLog_of_posDef` (**Corollary 2**): convexity of $p^\top \log(W p)$ on `Optimization.positiveOrthant ι` when $W = A^{-1}$ is the inverse of a symmetric nonsingular diagonally dominant M-matrix $A$.

3. **`Papers/arxiv-2501.01854/HomogeneousPosynomials.lean`** (Section 3, Theorems 3, 4 & 5):
   - `cubicForm`, `isPosynomialFun_cubicForm`, `convexOn_cubicForm_nonnegOrthant`, `convexOn_cubicForm`, `convexOn_cubicForm_comp_affine`, and `not_isSOSConvex_cubicPoly_one` (**Theorem 3**): orthant convexity of the cubic posynomial $p^\top W p^2$ for entrywise nonnegative symmetric $W$ satisfying $W_{i,i} \ge \frac{1}{3} \sum_{j \neq i} W_{i,j}$, non-homogeneous degree-3 affine compositions, and failure of global SOS-convexity.
   - `quarticForm`, `quarticPoly`, `isSOSConvex_quarticPoly`, and `convexOn_quarticForm` (**Theorem 4**): global SOS-convexity and global convexity of $(p^2)^\top W p^2$ when $W$ is entrywise nonnegative symmetric and $\tilde{W}$ (with diagonal $\frac{3}{2} W_{i,i}$) is positive semidefinite.
   - `powerForm`, `powerPoly`, `diagTiltFactor`, `isSOSConvex_powerPoly_even`, `convexOn_powerForm_even`, `convexOn_powerForm_odd_nonnegOrthant`, `isSumSq_powerOddHessianSquareSubPoly`, and `not_isSOSConvex_powerPoly_three_witness` (**Theorem 5**): global SOS-convexity and global convexity of $(p^k)^\top W p^k$ for even $k \ge 2$, orthant convexity and square-substituted SOS certificate ($p_i = z_i^2$) for odd $k \ge 1$, and a $k = 3$ witness showing odd-degree forms need not be globally SOS-convex on $\mathbb{R}^n$.

4. **`Papers/arxiv-2501.01854/WeightedExponential.lean`** (Section 3, Theorem 6):
   - `weightedExp`, `weightedExp_eq_sum_diag`, `weightedExpHessian_eq_diagonal_mul_middle`, `convexOn_weightedExp_of_isDiag`, `isDiag_of_convexOn_weightedExp`, and `convexOn_weightedExp_iff` (**Theorem 6**): characterization that for symmetric entrywise nonnegative $W$, $p^\top W e^p$ is convex on `Optimization.positiveOrthant ι` if and only if $W$ is diagonal.
