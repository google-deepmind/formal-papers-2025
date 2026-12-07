# Formalization of `arXiv:2502.04698v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Rigorous Perturbation Bounds for the `QX` Decomposition for Centrosymmetric Matrices*
- **Authors**: Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim
- **Source**: `arXiv:2502.04698v1` (`paper_2.tex`, DOI `10.1080/03081087.2025.2464652`, CC BY 4.0)
- **Modules**: `Papers.arxiv_2502_04698.*` (`Papers/arxiv_2502_04698/*.lean`)

## Overview & Scope

This package formalizes all definitions, lemmas, theorems, corollaries, and analytical remarks of `arXiv:2502.04698v1` (`paper_2.tex`) inside `namespace Papers.arxiv_2502_04698` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries & Condition Number Framework)**: matrix Frobenius/spectral norms and Kronecker identities `(1.3)`, `(1.13)`–`(1.17)`; centrosymmetric, column-perplectic, and double-cone (`X`-type) matrices; full and thin `QX` factorizations `(1.1)`–`(1.2)`; double-cone truncation/vectorization operators `upx`, `utx`, `lowx`, `xvec` and `(1.4)`–`(1.8)`; Lemma 1.1 (`(1.9)`–`(1.12)` and repaired `(1.12)`); Weaver–Steele orthogonal block-diagonalization and existence/uniqueness of full, weak, and strict `QX` factorizations; mixed and componentwise condition numbers (Definition 1.2) and Fréchet derivative formulas (Lemma 1.3).
- **Section 2 (Rigorous Norm-wise & Component-wise Perturbation Bounds)**:
  - **Section 2.1**: Theorem 2.1 (equations `(2.1)`–`(2.15)`) via the refined matrix-equation method, and Remarks 2.2–2.3 (equations `(2.16)`–`(2.18)`).
  - **Section 2.2**: Theorem 2.4 (equations `(2.19)`–`(2.22)`) via the modified matrix-vector equation, Lyapunov majorant function, and Banach fixed-point theorem, together with Remarks 2.5–2.7 (equations `(2.33)`–`(2.36)` and sharpness over Theorem 2.1).
  - **Section 2.3**: Component-wise perturbation model `(2.38)`, Theorem 2.8 (equations `(2.39)`–`(2.49)`), Theorem 2.9 (equations `(2.50)`–`(2.55)` with non-strict `≤ 1/4` threshold), and Remarks 2.10–2.12 (equations `(2.56)`–`(2.59)` with non-strict `≤ 1/2` simplified threshold).
- **Section 3 (Mixed and Component-wise Condition Numbers)**: Implicit-function Fréchet differentiability of the `QX` factor maps `(3.1)` along the centrosymmetric subspace, Theorem 3.1 (equations `(3.2)`–`(3.3)` for `0 < n`), unstructured dominance inequalities, and Corollary 3.2 (equations `(3.4)`–`(3.7)`).
- **Section 4 (Numerical Experiments)**: Concrete finite-dimensional benchmark witnesses (`Fin 2`, `Fin 4`) and a parametric `(5, 4)` centrosymmetric matrix family illustrating the ill-conditioning phenomenon of Example 4.3 (`Table 5`, `ex43Matrix`, `isQXFactorization_ex43Matrix`, `kappa2_ex43Matrix`, `tendsto_kappa2_ex43Matrix`, `qxMixedCondX_ex43Matrix_le`). The floating-point MATLAB R2023a tables (`Tables 1–7`) are empirical illustrations rather than formal theorems.
- **Formalization notes**: Thirteen local typographical, domain-guard, or square-matrix-assumption discrepancies in `arXiv:2502.04698v1` are documented in `## Formalization Notes` with verified counterexamples and adjusted formulations.

## Module Index & Source Correspondence

| Module | Source Reference (`paper_2.tex`) | Key Declarations (`Papers.arxiv_2502_04698.*`) |
| --- | --- | --- |
| `Basic.lean` | Sec. 1 (`(1.1)`–`(1.3)`, `(1.13)`–`(1.17)`) | `frobNorm`, `spectralNorm`, `kappa2`, `skeelCond`, `revIdent`, `IsCentrosymmetric`, `IsPerplecticCols`, `IsDoubleCone`, `IsXMatrix`, `IsQXFactorization`, `IsFullQXFactorization`, `CentroPosDiag` |
| `ConditionNumbersBase.lean` | Sec. 1, Def. 1.2, Lem. 1.3 | `entrywiseDiv`, `compDist`, `compRelBall`, `mixedCondNumber`, `componentwiseCondNumber`, `involutionMixedCondNumber`, `involutionComponentwiseCondNumber`, `involutionMixedCondNumber_eq_of_hasFDerivWithinAt`, `involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt` |
| `DoubleCone.lean` | Sec. 1 (`(1.4)`–`(1.8)`), Lem. 1.1 (`(1.9)`–`(1.12)`) | `upx`, `utx`, `lowx`, `xvec`, `xvecRightInv`, `xvecMatrix`, `upxMatrix`, `frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_inv_mul_upx_transpose_mul_le`, `erratum_lem1_lowx_counterexample`, `qxGX`, `qxHX`, `qxGQ`, `qxPsi` |
| `WeaverBlocks.lean` | Sec. 1 (`(1.1)`–`(1.2)`) | `weaverMatrix`, `weaverBlock1`, `weaverBlock2`, `fromWeaverBlocks` |
| `QXFactorization.lean` | Sec. 1 (`(1.1)`–`(1.2)`), Sec. 2.1 | `exists_isFullQXFactorization`, `exists_isQXFactorization_of_rank_eq`, `isQXFactorization_unique`, `IsQXFactorization.pinv_eq`, `existsUnique_perturbation_isQXFactorization` |
| `ModifiedMatrixVector.lean` | Sec. 2.2, Thm. 2.4 (`(2.19)`–`(2.32)`), Rem. 2.6 (`(2.36)`), Rem. 2.7 | `lyapunovRoot`, `existsUnique_qx_perturbation_modified`, `existsUnique_qx_perturbation_modified_of_thm21`, `modified_cond_of_simplified_cond`, `spectralNorm_qxGX_le`, `modified_bound_lt_refined_bound_of_ne_zero` |
| `RefinedMatrixEquation.lean` | Sec. 2.1, Thm. 2.1 (`(2.1)`–`(2.15)`) | `qx_perturbed_sylvester_eq`, `qx_perturbed_upx_eq`, `frobNorm_deltaX_mul_inv_le`, `frobNorm_deltaX_le`, `frobNorm_deltaQ_le`, `refined_perturbation_thm21`, `refined_perturbation_thm21_of_sq` |
| `RefinedMatrixEquationRemarks.lean` | Sec. 2.1 Rem. 2.2–2.3 (`(2.16)`–`(2.18)`), Sec. 2.2 Rem. 2.5 (`(2.33)`–`(2.35)`) | `frobNorm_deltaX_div_spectralNorm_le_remark216`, `frobNorm_deltaX_div_spectralNorm_le_remark217`, `remark218_first_order_const_comparison`, `vec_deltaQ_eq_remark235`, `qxGQPaper_sub_qxGQ`, `frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le`, `erratum_thm21_square_assumption_counterexample`, `erratum_remark216_frob_denom_counterexample`, `erratum_remark217_discriminant_counterexample` |
| `ComponentwisePerturbation.lean` | Sec. 2.3 (`(2.38)`), Thm. 2.8 (`(2.39)`–`(2.49)`) | `IsComponentwisePerturbation`, `frobNorm_deltaX_mul_inv_centroPosDiag_le`, `existsUnique_qx_perturbation_componentwise`, `existsUnique_qx_perturbation_componentwise_square` |
| `ComponentwiseStrongPerturbation.lean` | Sec. 2.3, Thm. 2.9 (`(2.50)`–`(2.55)`), Rem. 2.10–2.12 (`(2.56)`–`(2.59)`) | `compMajorantA`, `compMajorantB`, `compMajorantC`, `existsUnique_qx_perturbation_componentwise_modified`, `componentwise_modified_cond_of_simplified_cond`, `frobNorm_deltaX_le_first_order_of_componentwise_modified`, `existsUnique_qx_perturbation_componentwise_refined`, `erratum_thm23_cond239_counterexample`, `erratum_thm23_bound240_counterexample`, `erratum_thm23_rect_bound241_242_counterexample`, `erratum_remark256_unabs_counterexample` |
| `QXConditionNumbers.lean` | Sec. 3, `(3.1)`, Thm. 3.1 (`(3.2)`–`(3.3)`) | `qxMapX`, `qxMapQ`, `hasFDerivWithinAt_qxMapX`, `hasFDerivWithinAt_qxMapQ`, `qxMixedCondX_eq`, `qxCompCondX_eq`, `qxMixedCondQ_eq`, `qxCompCondQ_eq`, `qxMixedCondX_le_unstructured`, `qxCompCondX_le_unstructured`, `qxMixedCondQ_le_unstructured`, `qxCompCondQ_le_unstructured` |
| `QXConditionNumbersBounds.lean` | Sec. 3, Cor. 3.2 (`(3.4)`–`(3.7)`), Sec. 4 Ex. 4.3 (`Table 5`) | `qxMixedCondX_le_upper`, `qxCompCondX_le_upper`, `qxMixedCondQ_le_upper`, `qxCompCondQ_le_upper`, `erratum_thm32_mQ_vecQ_counterexample`, `erratum_thm31_unprojected_counterexample`, `erratum_cor33_cX_product_counterexample`, `erratum_cor33_rect_dim_counterexample`, `ex43Matrix`, `isQXFactorization_ex43Matrix`, `kappa2_ex43Matrix`, `tendsto_kappa2_ex43Matrix`, `qxMixedCondX_ex43Matrix_le` |

## Formalization Notes

All references below are to the compiled LaTeX source `paper_2.tex` (`arXiv:2502.04698v1`, DOI `10.1080/03081087.2025.2464652`). Every discrepancy listed below is a local typographical, domain-guard, or square-matrix-assumption oversight that admits a concrete finite-dimensional counterexample together with an adjusted formulation verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 1.1, Equation `(1.12)` (`paper_2.tex:224`)

- **Compiled statement**: For $D_n \in \mathbb{D}_n$ and centrosymmetric $A \in \mathbb{R}^{n \times n}$,
  $$\|D_n \mathrm{lowx}(A) - D_n^{-1} \mathrm{lowx}(A^T) D_n\|_F \le \sqrt{2}\,\varsigma_{D_n}\|A\|_F.$$
- **Note**: The first term omits the right factor $D_n^{-1}$ (breaking scaling homogeneity in $D_n$) and writes $\mathrm{lowx}(A^T)$ instead of $\mathrm{upx}(A^T) = \mathrm{lowx}(A)^T$. Taking the scalar matrix $D_4 = 10 I_4 \in \mathbb{D}_4$ gives $\varsigma_{D_4} = 1$, while $D_4 \mathrm{lowx}(A)$ scales by $10$ and $D_4^{-1} \mathrm{lowx}(A^T) D_4 = \mathrm{lowx}(A^T)$ does not cancel it, so the left-hand side exceeds $\sqrt{2}\,\varsigma_{D_4}\|A\|_F$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_lem1_lowx_counterexample` (`DoubleCone.lean`) exhibits a $4 \times 4$ centrosymmetric matrix $A$ with $D_4 = 10 I_4 \in \mathbb{D}_4$ violating the unscaled inequality.
- **Formalization**: `Papers.arxiv_2502_04698.frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_inv_mul_upx_transpose_mul_le` (and `Papers.arxiv_2502_04698.frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le` in `DoubleCone.lean`) proves the similarity-scaled bound
  $$\|D_n \mathrm{lowx}(A) D_n^{-1} - D_n^{-1} \mathrm{upx}(A^T) D_n\|_F \le \sqrt{2}\,\varsigma_{D_n}\|A\|_F.$$

---

### 2. Theorem 2.1, Condition `(2.4)` and Bound `(2.8)` for Rectangular $m > n$ (`paper_2.tex:307–309`, `353–355`, `417`)

- **Compiled statement**: Theorem 2.1 assumes $A = QX \in \mathbb{R}^{m \times n}$ has a thin $QX$ factorization, $\Delta A \in \mathbb{R}^{m \times n}$ is centrosymmetric with $\|\Delta A A^\dagger\|_2 < 1$, and imposes `(2.4)`: $\|Q^T \Delta A X^{-1}\|_F \le \sqrt{3/2} - 1$.
- **Note**: When $m = n$, $Q$ is orthogonal ($Q Q^T = I_n$), so $\|Q^T \Delta A X^{-1}\|_F = \|\Delta A X^{-1}\|_F$ and line `417` ($\|\Delta Q\|_F = \|Q^T Q \Delta Q\|_F$) holds. When $m > n$, however, a centrosymmetric perturbation $\Delta A$ supported in $\ker(Q^T)$ satisfies $A^\dagger \Delta A = 0$ and $Q^T \Delta A X^{-1} = 0$, while $\|\Delta A A^\dagger\|_2 < 1$ and $\|\Delta A X^{-1}\|_F$ can exceed $\sqrt{3/2} - 1$—causing the quadratic discriminant $1 - 4\|Q^T\Delta A X^{-1}\|_F - 2\|\Delta A X^{-1}\|_F^2$ in `(2.8)` to become negative and $\|\Delta X X^{-1}\|_F > 1/\sqrt{2}$. Under the rectangular condition $\|\Delta A X^{-1}\|_F \le \sqrt{3/2} - 1$, the exact printed $Q$-factor bound `(2.3)` holds verbatim for all $m \ge n$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm21_square_assumption_counterexample` (`RefinedMatrixEquationRemarks.lean`) constructs an $8 \times 4$ centrosymmetric factorization with $\|\Delta A A^\dagger\|_2 = 19/20 < 1$ and $\|Q^T \Delta A X^{-1}\|_F = 0$, yet $\|\Delta X X^{-1}\|_F > 1/\sqrt{2}$.
- **Formalization**: `Papers.arxiv_2502_04698.refined_perturbation_thm21` (`RefinedMatrixEquation.lean`) proves `(2.1)`–`(2.3)` and `(2.8)` verbatim for general $m \ge n$ under the amended hypothesis $\|\Delta A X^{-1}\|_F \le \sqrt{3/2} - 1$, and `Papers.arxiv_2502_04698.refined_perturbation_thm21_of_sq` proves that `(2.4)` is equivalent to this hypothesis when $m = n$.

---

### 3. Remark 2.2, Equation `(2.16)`, Frobenius Denominator Typo (`paper_2.tex:425`)

- **Compiled statement**: Equation `(2.16)` writes $\frac{\|Q^T \Delta A\|_F}{\|A\|_F} + \kappa_2(A)\frac{\|\Delta A\|_F^2}{\|A\|_2^2}$ in the numerator of the upper bound for $\|\Delta X\|_F / \|X\|_2$.
- **Note**: Because $\|A\|_F \ge \|A\|_2$ (with strict inequality whenever $\mathrm{rank}(A) \ge 2$), dividing $\|Q^T \Delta A\|_F$ by $\|A\|_F$ instead of $\|A\|_2$ underestimates the first-order relative error.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_remark216_frob_denom_counterexample` (`RefinedMatrixEquationRemarks.lean`) takes $A = Q = X = I_4$ ($\|A\|_F = 2$, $\|A\|_2 = 1$) and $\Delta A = \frac{1}{100} I_4$, for which printed `(2.16)` is strictly smaller than $\|\Delta X\|_F / \|X\|_2 = \frac{1}{50}$.
- **Formalization**: `Papers.arxiv_2502_04698.frobNorm_deltaX_div_spectralNorm_le_remark216` (`RefinedMatrixEquationRemarks.lean`) proves `(2.16)` with $\|A\|_2$ in place of $\|A\|_F$.

---

### 4. Remark 2.2, Equation `(2.17)`, Rectangular Discriminant Positivity (`paper_2.tex:426`)

- **Compiled statement**: Equation `(2.17)` writes $\sqrt{1 - 4\kappa_2(A)\frac{\|\Delta A\|_F}{\|A\|_2} - 2\kappa_2^2(A)\frac{\|\Delta A\|_F^2}{\|A\|_2^2}}$ under the hypotheses of Theorem 2.1.
- **Note**: For rectangular $m > n$, condition `(2.4)` ($\|Q^T \Delta A X^{-1}\|_F \le \sqrt{3/2} - 1$) and $\|\Delta A A^\dagger\|_2 < 1$ do not bound $\|\Delta A\|_F$, so the quantity under the square root can be strictly negative.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_remark217_discriminant_counterexample` (`RefinedMatrixEquationRemarks.lean`) exhibits a $4 \times 2$ centrosymmetric instance satisfying both $\|\Delta A A^\dagger\|_2 = \frac{1}{2} < 1$ and `(2.4)` ($\|Q^T \Delta A X^{-1}\|_F = 0$) where $1 - 4\kappa_2(A)\frac{\|\Delta A\|_F}{\|A\|_2} - 2\kappa_2^2(A)\frac{\|\Delta A\|_F^2}{\|A\|_2^2} = -2\sqrt{2} < 0$.
- **Formalization**: `Papers.arxiv_2502_04698.frobNorm_deltaX_div_spectralNorm_le_remark217` (`RefinedMatrixEquationRemarks.lean`) establishes `(2.17)` under $\kappa_2(A)\frac{\|\Delta A\|_F}{\|A\|_2} \le \sqrt{3/2} - 1$, and `frobNorm_deltaX_div_spectralNorm_le_remark217_of_sq` specializes $\kappa_2(A)$ to `A.l2CondNumber` when $m = n$ under the same condition `A.l2CondNumber * (frobNorm ΔA / spectralNorm A) ≤ √(3/2) - 1` (noting that `(2.4)` alone does not imply this condition even for $m = n$ when $\kappa_2(A) > 1$).

---

### 5. Remark 2.5, Equation `(2.35)`, Identity Matrix Dimension, $G_Q$ Typo, and $Q$-Factor Bound (`paper_2.tex:547`, `556`, `560–561`)

- **Compiled statement**: Equation `(2.35)` writes $\mathrm{vec}(\Delta Q) = (X^{-T} \otimes I_n)\mathrm{vec}(\Delta A) - (X^{-T} \otimes L)\mathrm{vec}(\Delta X) - (X^{-T} \otimes I_n)\mathrm{vec}(\Delta Q\,\Delta X)$ for $Q, \Delta Q \in \mathbb{R}^{m \times n}$, and line `556` writes the leading term of $G_Q$ as $(X^T \otimes I_m)$.
- **Note**: Because $\Delta Q$ and $\Delta Q\,\Delta X$ have size $m \times n$, the Kronecker factor on the left of $\mathrm{vec}$ must be $I_m$ rather than $I_n$ (and $L$ denotes $Q$). Likewise, the leading term of $G_Q$ at `paper_2.tex:556` has a typographical slip $(X^T \otimes I_m)$ in place of $(X^{-T} \otimes I_m)$. In addition, dividing by $1 - \|X^{-1}\|_2 \|\Delta X\|_F$ to obtain the $Q$-factor bound at `paper_2.tex:560` requires $\|X^{-1}\|_2 \|\Delta X\|_F < 1$ (for example, $\|X^{-1}\|_2 \|\Delta X\|_F \le 1/\sqrt{2}$).
- **Formalization**: `Papers.arxiv_2502_04698.vec_deltaQ_eq_remark235`, `Papers.arxiv_2502_04698.qxGQPaper_sub_qxGQ`, and `Papers.arxiv_2502_04698.frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le` (`RefinedMatrixEquationRemarks.lean`) formalize the dimensionally consistent identity `(2.35)` with $I_m$, record the $(X^T \otimes I_m)$ vs $(X^{-T} \otimes I_m)$ discrepancy in $G_Q$, and establish the rigorous $Q$-factor perturbation bound.

---

### 6. Theorem 2.8, Equation `(2.39)` as Hypothesis Rather Than Conclusion (`paper_2.tex:606–609`)

- **Compiled statement**: Theorem 2.8 states that if the hypotheses of Theorem 2.1 and `(2.38)` ($|\Delta A| \le \varepsilon K |A|$) hold, then `(2.39)` ($\|\,|Q^T|\,|K|\,|X^{-1}|\,\|_F\,\mathrm{cond}(X)\,\varepsilon < \frac{1}{\sqrt{6}+2}$) is satisfied.
- **Note**: Inequality `(2.39)` is the smallness hypothesis required to ensure that the quadratic discriminant $\gamma$ in `(2.44)` is nonnegative; it does not follow from $\|\Delta A A^\dagger\|_2 < 1$ and `(2.38)`. In addition, `(2.39)` prints $\|\,|Q^T|\,|K|\,|X^{-1}|\,\|_F$ (which is dimensionally non-conformable when $m \neq n$) in place of $\|\,|Q^T|\,K\,|Q|\,\|_F$ (matching `(2.41)`–`(2.42)` and `(2.49)` when $m = n$, or $\|K\,|Q|\|_F$ for general $m \ge n$), and $\frac{1}{\sqrt{6}+2} = \sqrt{3/2} - 1$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm23_cond239_counterexample` (`ComponentwiseStrongPerturbation.lean`) takes $A = X = 10^{-3} I_4$, $Q = K = I_4$, $\varepsilon = 1/10$, and $\Delta A = \varepsilon A$, where $\|\Delta A A^\dagger\|_2 = 1/10 < 1$ and `(2.38)` hold while the left-hand side of `(2.39)` equals $200 > \frac{1}{\sqrt{6}+2}$.
- **Formalization**: `Papers.arxiv_2502_04698.existsUnique_qx_perturbation_componentwise` and `Papers.arxiv_2502_04698.existsUnique_qx_perturbation_componentwise_square` (`ComponentwisePerturbation.lean`) place the smallness condition ($\|K\,|Q|\|_F\,\mathrm{cond}(X)\,\varepsilon \le \sqrt{3/2}-1$ and $\|\,|Q^T|\,K\,|Q|\,\|_F\,\mathrm{cond}(X)\,\varepsilon \le \sqrt{3/2}-1$, respectively) in hypothesis position.

---

### 7. Theorem 2.8, Missing Factor $\|D_n^{-1} X\|_2$ in Equation `(2.40)` (`paper_2.tex:612`)

- **Compiled statement**: Equation `(2.40)` writes the denominator $\sqrt{2}-1$ bound for $\|\Delta X\|_F$ with $\inf_{D_n \in \mathbb{D}_n} \|\,|X|\,X^{-1} D_n\,\|_2 (\dots)$ omitting $\|D_n^{-1} X\|_2$.
- **Note**: Without $\|D_n^{-1} X\|_2$ inside the infimum over $D_n \in \mathbb{D}_n$, taking $D_n = c I_n$ with $c \to 0^+$ drives the right-hand side of `(2.40)` to $0$ even when $\|\Delta X\|_F > 0$. Furthermore, `(2.40)` prints $|X|\,X^{-1} D_n$ rather than $|X|\,|X^{-1}|\,D_n$ as in `(2.41)` and the proof's entrywise bound.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm23_bound240_counterexample` (`ComponentwiseStrongPerturbation.lean`) sets $A = Q = X = K = I_4$ and $\Delta A = \frac{1}{100} I_4$, showing the infimum in `(2.40)` equals $0$ while $\|\Delta X\|_F = \frac{1}{50}$.
- **Formalization**: `Papers.arxiv_2502_04698.frobNorm_deltaX_mul_inv_centroPosDiag_le`, `Papers.arxiv_2502_04698.existsUnique_qx_perturbation_componentwise`, and `Papers.arxiv_2502_04698.existsUnique_qx_perturbation_componentwise_square` (`ComponentwisePerturbation.lean`) include $\|D_n^{-1} X\|_2$ and $\|\,|X|\,|X^{-1}|\,D_n\,\|_2$ inside the infimum and expose repaired `(2.40)` in their public conclusions.

---

### 8. Theorem 2.8, Rectangular Bounds `(2.41)`–`(2.42)` (`paper_2.tex:614–619`)

- **Compiled statement**: Equations `(2.41)` and `(2.42)` bound $\|\Delta X\|_F$ and $\|\Delta Q\|_F$ in terms of $\|\,|Q^T|\,K\,|Q|\,\|_F$.
- **Note**: When $m > n$, $|Q^T| K |Q|$ projects onto the active support of $Q$; if $K$ is supported on rows in $\ker(Q^T)$, then $|Q^T| K |Q| = 0$ even when $\Delta A \neq 0$, $\Delta X \neq 0$, and $\Delta Q \neq 0$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm23_rect_bound241_242_counterexample` (`ComponentwiseStrongPerturbation.lean`) constructs a $4 \times 2$ counterexample with $\|\,|Q^T|\,K\,|Q|\,\|_F = 0$ while $\|\Delta X\|_F > 0$ and $\|\Delta Q\|_F > 0$.
- **Formalization**: `Papers.arxiv_2502_04698.existsUnique_qx_perturbation_componentwise` (`ComponentwisePerturbation.lean`) replaces $\|\,|Q^T|\,K\,|Q|\,\|_F$ by $\|K |Q|\|_F$ for general $m \ge n$ (which agrees with `(2.41)`–`(2.42)` up to submultiplicativity when $m = n$).

---

### 9. Remark 2.10, Equation `(2.56)`, Missing Entrywise Absolute Values (`paper_2.tex:752–754`)

- **Compiled statement**: Equation `(2.56)` simplifies `(2.51)` using $\|H_X\|_2$ and $\|G_X (X^T \otimes I_m)\|_2$ without entrywise absolute values.
- **Note**: Because `(2.51)` uses $\hat{c} = \|\,|H_X|\,\|_2$ and $\hat{a} = \|\,|G_X|(|X^T| \otimes I_m)\,\|_2 \|K|Q|\|_F$, cancellation in signed matrix products can make the un-absoluted expression in `(2.56)` strictly less than $1/2$ while $\hat{c}(\hat{a}\varepsilon + \hat{b}\varepsilon^2) > 1/4$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_remark256_unabs_counterexample` (`ComponentwiseStrongPerturbation.lean`) gives a $2 \times 2$ counterexample with $X = \begin{bmatrix} 1 & -99/100 \\ -99/100 & 1 \end{bmatrix}$ and $\varepsilon = 1/6000$.
- **Formalization**: `Papers.arxiv_2502_04698.componentwise_modified_cond_of_simplified_cond` (`ComponentwiseStrongPerturbation.lean`) proves the implication to `(2.51)` using entrywise absolute values under the non-strict condition `≤ 1/2`.

---

### 10. Theorem 3.1, Equation `(3.3)` Numerator `vec(|Q|)` vs `vec(|A|)` (`paper_2.tex:802`)

- **Compiled statement**: Equation `(3.3)` prints $m_Q = \frac{\|\,|G_Q|\,\mathrm{vec}(|Q|)\,\|_\infty}{\|Q\|_{\max}}$.
- **Note**: By Lemma 1.3, the mixed condition number of $\varphi_2 : \mathrm{vec}(A) \mapsto \mathrm{vec}(Q)$ evaluates the Jacobian at the input $\mathrm{vec}(|A|)$, not $\mathrm{vec}(|Q|)$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm32_mQ_vecQ_counterexample` (`QXConditionNumbersBounds.lean`) exhibits a $3 \times 3$ factorization with $A = 200 Q$ where the printed formula is $< 1/5$ while $m_Q \ge 1/4$.
- **Formalization**: `Papers.arxiv_2502_04698.qxMixedCondQ_eq` and `Papers.arxiv_2502_04698.qxMixedCondQ_le_unstructured` (`QXConditionNumbers.lean`) give the exact structured formula and unstructured upper bound with `vec(|A|)`.

---

### 11. Corollary 3.2, Equation `(3.5)` Matrix Sum vs Product (`paper_2.tex:810`)

- **Compiled statement**: Equation `(3.5)` writes $c_X^{\mathrm{upp}}(A) = \frac{\|\mathrm{upx}((|X^{-T}||A^T||Q|)(|Q^T||A||X^{-1}|))|X|\|_{\max}}{\|X\|_{\max}}$.
- **Note**: Comparing with `(3.4)` (`paper_2.tex:809`), the two terms inside `upx` must be added (`+`), not multiplied, and componentwise condition numbers divide entrywise by `xvec(|X|)` rather than dividing by the scalar $\|X\|_{\max}$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_cor33_cX_product_counterexample` (`QXConditionNumbersBounds.lean`) shows that for $A = Q = X = I_2$, the printed expression equals $1/2$ whereas $c_X(I_2) \ge 1$.
- **Formalization**: `Papers.arxiv_2502_04698.qxCompCondX_le_upper` (`QXConditionNumbersBounds.lean`) proves the valid componentwise upper bound.

---

### 12. Corollary 3.2, Equations `(3.6)`–`(3.7)` Matrix Order $|X^{-1}||A|$ vs $|A||X^{-1}|$ (`paper_2.tex:811–815`)

- **Compiled statement**: Equations `(3.6)` and `(3.7)` contain the product $|X^{-1}|\,|A|$.
- **Note**: For $A \in \mathbb{R}^{m \times n}$ and $X \in \mathbb{R}^{n \times n}$, $|X^{-1}|$ has shape $n \times n$ while $|A|$ has shape $m \times n$, so $|X^{-1}||A|$ is undefined whenever $m \neq n$; from `(2.35)`, the correct product is $|A|\,|X^{-1}| \in \mathbb{R}^{m \times n}$.
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_cor33_rect_dim_counterexample` (`QXConditionNumbersBounds.lean`) records the $(m, n) = (4, 2)$ dimension mismatch and verifies the repaired product.
- **Formalization**: `Papers.arxiv_2502_04698.qxMixedCondQ_le_upper` and `Papers.arxiv_2502_04698.qxCompCondQ_le_upper` (`QXConditionNumbersBounds.lean`) prove `(3.6)` and `(3.7)` with $|A|\,|X^{-1}|$.

---

### 13. Theorem 3.1, Centrosymmetric Subspace Projection and `0 < n` Non-Degeneracy Guard (`paper_2.tex:798–804`)

- **Compiled statement**: Theorem 3.1 states exact equalities in `(3.2)`–`(3.3)` for the structured mixed and componentwise condition numbers $m_X, c_X, m_Q, c_Q$ in terms of the unprojected Jacobians $|G_X|$ and $|G_Q|$ without an explicit `n > 0` hypothesis.
- **Note**: Restricting perturbations $\Delta A$ to the centrosymmetric subspace $\mathrm{ran}(P_{\mathrm{centro}})$ replaces the linear operator $J$ by $J P_{\mathrm{centro}}$, whose entrywise absolute value $|J P_{\mathrm{centro}}|$ is in general strictly smaller than $|J|$ because $|J P_{\mathrm{centro}}| \le |J|\,|P_{\mathrm{centro}}|$ and averaging $\frac{1}{2}(J_{:, c} + J_{:, \sigma(c)})$ cancels opposite-signed entries before taking absolute values; hence unprojected $|G_X|, |G_Q|$ yield upper bounds (`≤`) rather than equalities (`=`). In addition, Definition 1.2 assumes $x \neq 0$ and $F(x) \neq 0$, which for a thin $QX$ factorization holds iff $0 < n$ (at $n = 0$ all factors vanish identically).
- **Counterexample**: `Papers.arxiv_2502_04698.erratum_thm31_unprojected_counterexample` (`QXConditionNumbersBounds.lean`) exhibits $A = Q X$ on $\mathbb{R}^{2 \times 2}$ with $Q = I_2$ and $X = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$ where the exact structured condition numbers are $m_X = 1$, $c_X = 1$, and $m_Q = 0$, whereas the unprojected formulas satisfy `1 < ‖|G_X| vec(|A|)‖_∞ / ‖X‖_max`, `1 < ‖entrywiseDiv (|G_X| vec(|A|)) (xvec(|X|))‖_∞`, and `0 < ‖|G_Q| vec(|A|)‖_∞ / ‖Q‖_max`.
- **Formalization**: `Papers.arxiv_2502_04698.qxMixedCondX_eq`, `qxCompCondX_eq`, `qxMixedCondQ_eq`, and `qxCompCondQ_eq` (`QXConditionNumbers.lean`) assume `hn : 0 < n` and state the exact equalities using `involutionProjMatrix (centroInvolution m n)`, while `qxMixedCondX_le_unstructured`, `qxCompCondX_le_unstructured`, `qxMixedCondQ_le_unstructured`, and `qxCompCondQ_le_unstructured` establish the unstructured upper bounds.

## Source & Attribution

- **Title**: *Rigorous Perturbation Bounds for the QX Decomposition for Centrosymmetric Matrices*
- **Author(s)**: Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim
- **Copyright**: Copyright © 2025 Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04698 (`arXiv:2502.04698`); DOI: https://doi.org/10.1080/03081087.2025.2464652; Published (math.NA, DOI 10.1080/03081087.2025.2464652)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
