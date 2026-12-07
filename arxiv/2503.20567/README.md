# On computing the zeros of a class of Sobolev orthogonal polynomials (`arXiv:2503.20567v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, identities, matrix reductions, structure-preserving QR invariants, boundary spectral regimes, and conditioning bounds in Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren, *"On computing the zeros of a class of Sobolev orthogonal polynomials"* (`arXiv:2503.20567v1`).

## Formalization Notes

All line numbers and labels below refer strictly to the active compiled LaTeX source before `\end{document}` in `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, submitted 2025-03-26).

### 1. Sobolev orthogonality integrand (rank-one vs. diagonal sum)

- **Source location**: `Sobolev_hypergeometric_A.tex`, lines 277–280 (`arXiv:2503.20567v1`).
- **Compiled display**:
  $$\int_0^\infty \sum_{i=0}^\kappa \left(\frac{\kappa!}{i!}\binom{\kappa}{i} x^i\right)^2 \mathfrak{L}_n^{(i)}(x)\mathfrak{L}_m^{(i)}(x) e^{-x} x^\alpha\, dx = \frac{\kappa!^2 \Gamma(\alpha + n + 1)}{\binom{n+\alpha}{n}^2 n!}\delta_{m,n}.$$
- **Note**: Because $(\mathrm{d}/\mathrm{d}x)^\kappa (x^\kappa \mathfrak{L}_n(x)) = \sum_{i=0}^\kappa \frac{\kappa!}{i!} \binom{\kappa}{i} x^i \mathfrak{L}_n^{(i)}(x) = \kappa! \binom{n+\alpha}{n}^{-1} L_n^{(\alpha)}(x)$, the orthogonality of the generalized Laguerre polynomials $L_n^{(\alpha)}$ on $(0, \infty)$ against $e^{-x} x^\alpha$ yields the product of the two sums—a rank-one Sobolev bilinear form including cross terms $i \neq j$—rather than the diagonal sum over $i = j$ alone. Both agree for $\kappa = 0$, whereas for $\kappa \ge 1$ the diagonal sum disagrees both off the diagonal ($m \neq n$) and on the diagonal ($m = n$).
- **Lean counterexamples** (`Papers/arxiv_2503_20567/SobolevOrthogonality.lean`):
  - `Papers.arxiv_2503_20567.sobolevLiteralIntegrand_offDiag_counterexample`: for $\alpha = 0, \kappa = 1, n = 0, m = 1$, the literal diagonal integral on $(0, \infty)$ equals $1 / 2 \neq 0$.
  - `Papers.arxiv_2503_20567.sobolevLiteralIntegrand_diag_counterexample`: for $\alpha = 1, \kappa = 1, n = 1, m = 1$, the literal diagonal integral on $(0, \infty)$ equals $3 / 4$, whereas the right-hand side evaluates to $1 / 2$.
- **Amended statement** (`Papers/arxiv_2503_20567/SobolevOrthogonality.lean`):
  `Papers.arxiv_2503_20567.integral_sobolevWeightDerivEval_mul` formalizes the rank-one form with `Papers.arxiv_2503_20567.sobolevWeightDerivEval` ($\int_0^\infty (\sum_i \dots \mathfrak{L}_n^{(i)}(x)) (\sum_j \dots \mathfrak{L}_m^{(j)}(x)) e^{-x} x^\alpha\, dx$), proving the exact orthogonality identity for all $\alpha > -1$ and $\kappa, m, n \in \mathbb{N}$.

### 2. Rank-one comrade symmetrization signs, matrix display, and spike scaling

- **Source location**: `Sobolev_hypergeometric_A.tex`, Eq. (7) (lines 721–783) and Eq. (8) / unnumbered display (lines 794–820) (`arXiv:2503.20567v1`).
- **Mathematical discrepancies**: Under the diagonal similarity $C_n = D_n X_n D_n^{-1}$ with positive diagonal entries $\delta_1 = \delta_2 = 1$ and $\delta_{i+1} = \delta_i \sqrt{\frac{i+\alpha}{i}\frac{i+\kappa}{i}}$ for $i \ge 2$ (1-based indexing in the source; 0-based `sobolevDelta` in Lean), three typographical/algebraic discrepancies appear in the printed matrices and formulas:
  1. **Positive sign and omitted $\tilde a_0$**: Eq. (8) (line 797) and the unnumbered display (line 815) write the positive square root $+\sqrt{\hat a_{i-2}\hat c_{i-1}}$ and $+\sqrt{(i+\alpha)(i+\kappa)}$ for $\tilde a_{i-1}$. Since $\hat a_j < 0$ and $\hat c_{j+1} < 0$ for $\alpha, \kappa > -1$, the diagonal similarity with positive $\delta_k$ preserves signs, so the off-diagonal entries of $C_n$ and $T_n$ are negative: $\tilde a_0 = -(\alpha+1)(\kappa+1)$ (which is omitted from lines 797 and 815) and $\tilde a_j = -\sqrt{(j+1+\alpha)(j+1+\kappa)}$ for $j \ge 1$.
  2. **Middle-matrix $(1, 0)$ entry and bottom-row index of $T_n$**: The middle matrix of Eq. (7) (lines 724–733) prints $\tilde a_0$ at position $(1, 0)$ (second row, first column) in place of $\tilde v_1 = \delta_2 \hat v_1 = \alpha \kappa / 2 - 1$, and the bottom subdiagonal entry of $T_n$ (line 760) prints $\tilde a_{n-1}$ in place of $\tilde a_{n-2}$.
  3. **Double-scaled spike $\mathbf{w}_1$**: Lines 763–772 print $\mathbf{w}_1 = [0, \delta_2 \tilde v_1 - \tilde a_0, \delta_3 \tilde v_2, \dots, \delta_n \tilde v_{n-1}]^T$. When $\tilde v_i = (C_n)_{i,0} = \delta_{i+1} \hat v_i$ already denotes the scaled first column of $C_n$ (as in Eq. (7)), multiplying again by $\delta_{i+1}$ double-scales entries $i \ge 2$ (whereas the intended vector uses $\delta_{i+1} \hat v_i = \tilde v_i$).
- **Lean counterexamples** (`Papers/arxiv_2503_20567/ComradeSymmetrization.lean`, all at $n = 3, \alpha = 1, \kappa = 1$, where $\delta_3 = 3 / 2$ and $\det(C_3) = \det(X_3) = 96$):
  - `Papers.arxiv_2503_20567.sobolevComrade_positiveSqrt_counterexample`: using $\tilde a_1 = +3$ in $T_3 + \mathbf{w}_1 \mathbf{e}_0^T$ gives determinant $84 \neq 96$ and $(1, 2)$ entry $3 \neq -3$.
  - `Papers.arxiv_2503_20567.sobolevComrade_middleMatrix_counterexample`: $\tilde a_0 = -4 \neq -1 / 2 = (C_3)_{1, 0}$.
  - `Papers.arxiv_2503_20567.sobolevComrade_doubleScaledW_counterexample`: with $\tilde v_2 = (C_3)_{2, 0} = 1 / 2$, the literal third spike entry $\delta_3 \tilde v_2$ equals $3 / 4 \neq 1 / 2$.
- **Amended statement** (`Papers/arxiv_2503_20567/ComradeSymmetrization.lean`):
  `Papers.arxiv_2503_20567.sobolevComradeC_eq_symTridiagT_add_rankOne` (with `Papers.arxiv_2503_20567.sobolevSymTridiagT` and `Papers.arxiv_2503_20567.sobolevSpikeW`) proves $C_n = T_n + \mathbf{w}_1 \mathbf{e}_0^T$ for all $\alpha, \kappa \ge -1$ and $n \in \mathbb{N}$.

### Minor Typographical and Generalization Notes

- In `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`), line 254 prints $z^n / n!$ inside the summation over $i$ in the definition of ${}_2F_2$, instead of $z^i / i!$. Over arbitrary characteristic-zero fields $K$, the real standing assumption $\alpha, \kappa > -1$ is generalized to explicit denominator non-vanishing conditions $\alpha + 1 + k \neq 0$ and $\kappa + 1 + k \neq 0$.
- In the proof of Section 2, Theorem 1 (`Sobolev_hypergeometric_A.tex`, `arXiv:2503.20567v1`, lines 679 and 689), the expression for $\hat v_i$ mixes 1-based row indexing $B_n^{-1}(i, :)$ with $i + 1$ in $\alpha \kappa / (i + 1)$, and the upper bound $j + 2 \le i \le 4$ stands for $j + 2 \le i \le n$. In addition, the general lower-bidiagonal inverse formula (`Papers.arxiv_2503_20567.lowerBidiag_inv_eq`) requires only $\tau_i \neq 0$ (arbitrary subdiagonal entries $\upsilon_i$).
- In Section 3 (`Sobolev_hypergeometric_A.tex`, `arXiv:2503.20567v1`, lines 848–860 and Footnote 2), preserving lower Hessenberg form under QR requires factoring the transpose $C_n^T = Q R$ rather than $C_n = Q R$ directly before forming $C_n^{(1)} = Q^T C_n Q$; `Papers.arxiv_2503_20567.not_isLowerHessenberg_untransposed_qr_sobolevComradeC_three` (`Papers/arxiv_2503_20567/ComradeQR.lean`) verifies that any untransposed QR step on $C_3$ produces a nonzero $(0, 2)$ entry, whereas `Papers.arxiv_2503_20567.lowerHessenbergQRStep` factors $C_n^T$ and preserves lower Hessenberg form across all iterates.

## Source & Attribution

- **Title**: On computing the zeros of a class of Sobolev orthogonal polynomials
- **Authors**: Nicola Mastronardi, Marc Van Barel, Raf Vandebril, Paul Van Dooren
- **Copyright**: Copyright © 2025 Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren (retained under the source license below).
- **Source**: <https://arxiv.org/abs/2503.20567v1> (`arXiv:2503.20567v1`, submitted 2025-03-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2503_20567.lean`, the modules in `Papers/arxiv_2503_20567/`, and `README.md`) is an AI-generated mathematical adaptation and translation into Lean 4 from `arXiv:2503.20567v1`, incorporating documented mathematical repairs described in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All formalized theorems compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms.

- **Formalized mathematical content** (compiled pre-`\end{document}` source `Sobolev_hypergeometric_A.tex`, lines 1–1066, and active `\input` experiment descriptions):
  - Definition of $\mathfrak{L}_n(x) = {}_2F_2(-n, 1; \alpha + 1, \kappa + 1; x)$ over characteristic-zero fields, ${}_2F_2$ evaluations, generalized Laguerre specializations at $\kappa = 0$ and $\alpha = 0$ (real splitting, simplicity, strict positivity, and root count), and the four-term recurrence relation with scaling uniqueness (Section 1).
  - The Leibniz–Laguerre differential operator $P \mapsto (\mathrm{d}/\mathrm{d}x)^\kappa(x^\kappa P)$, $(\kappa + 2)$-th order differential equation, repaired rank-one Sobolev orthogonality on $(0, \infty)$ against $e^{-x} x^\alpha$, and counterexamples to the diagonalized integrand printed in the source (Section 1).
  - Matrix pencil formulation $(A_n, B_n)$ and augmented rectangular pencil $(A_{n,n+1}, B_{n,n+1})$, generalized eigenvalue characterization of roots of $\mathfrak{L}_n$, explicit inverse of a general lower-bidiagonal matrix, $B_n^{-1} = D_n^{-1} M_n$, Hessenberg-plus-spike reduction $X_n = B_n^{-1} A_n$, and characteristic polynomial proportionality (Section 2).
  - Diagonal similarity $C_n = D_n X_n D_n^{-1}$, repaired rank-one decomposition $C_n = T_n + \mathbf{w}_1 \mathbf{e}_0^T$ into a real symmetric tridiagonal matrix plus a column-zero spike, determinant and spectral preservation, and counterexamples to the three printed sign/indexing/scaling discrepancies (Section 2).
  - Lower Hessenberg matrices and transpose duality, complex Schur triangularization of $C_n$, equivalence between real orthogonal Schur form and real splitting (with a non-real $n = 2$ obstruction), constructive $(n - 1)$-step Givens QR factorization of upper Hessenberg matrices, transposed structure-preserving QR iterates preserving lower Hessenberg form, symmetric-plus-rank-one structure, and characteristic polynomial across all iterations, plus an untransposed QR counterexample (Section 3).
  - Parameter symmetry ($\alpha \leftrightarrow \kappa$), real simple positive spectra at $\alpha = 0$ and $\kappa = 0$, proof that $0$ is an eigenvalue and the trailing $m \times m$ symmetric block is positive definite at $\alpha = -1, \kappa \ge -1$ and $\kappa = -1, \alpha \ge -1$ (so $0$ is the least eigenvalue and all spectra split over $\mathbb{R}$), a non-real spectrum witness at $(n, \alpha, \kappa) = (2, 2, 2)$, and eigenvalue condition number $\lvert \langle w, v \rangle \rvert^{-1}$ invariance under orthogonal similarity and first-order perturbation sensitivity (Section 4).
- **Outside formalized scope**:
  - Empirical MATLAB runtime measurements, IEEE-754 double-precision versus multiple-precision floating-point experiments, plotted numerical data tables, and the asymptotic $\mathcal{O}(n^2)$ arithmetic complexity and backward-stability proofs of the external Casulli–Robol structured QR solver cited from the literature (`[CaRo21]`).
  - Characterization of the full real-versus-complex spectral separation curve in the $(\alpha, \kappa)$-plane beyond the proven boundary regimes ($\alpha \in \{-1, 0\}$ or $\kappa \in \{-1, 0\}$) and the concrete non-real witness.
  - Statement repairs noted in `## Formalization Notes` adjust two formulas (rank-one vs. diagonal Sobolev integrand, and off-diagonal signs/indexing/spike scaling in the comrade decomposition) where the literal expressions in `arXiv:2503.20567v1` fail as written.

## Module Structure & Source Correspondence

| Module | Compiled source (`arXiv:2503.20567v1`) | Main declarations (in `Papers.arxiv_2503_20567`) |
|:--- |:--- |:--- |
| `HypergeometricPoly.lean` | `Sobolev_hypergeometric_A.tex` lines 246–314 (Eq. (1), Eq. (2), Section 1, Remark 1) | `sobolevHypergeometricPoly`, `sobolevHypergeometricPoly_zero_right`, `sobolevHypergeometricPoly_zero_left`, `sobolevHypergeometricPoly_fourTerm`, `eq_of_fourTerm_recurrence`, `roots_sobolevRecSeq_eq` |
| `SobolevOrthogonality.lean` | `Sobolev_hypergeometric_A.tex` lines 212–237, 264–280 | `leibnizPowerDerivOp`, `leibnizPowerDerivOp_eq_iterate_derivative`, `sobolevHypergeometricPoly_higher_ode`, `sobolevWeightDerivEval`, `integral_sobolevWeightDerivEval_mul`, `sobolevLiteralIntegrand_offDiag_counterexample`, `sobolevLiteralIntegrand_diag_counterexample` |
| `GeneralizedEigenvalue.lean` | `Sobolev_hypergeometric_A.tex` lines 364–715 (Eq. (3)–Eq. (6), Section 2, Theorem 1) | `sobolevA`, `sobolevB`, `sobolevRectA`, `sobolevRectB`, `eval_sobolevHypergeometricPoly_eq_zero_iff_exists_isPencilEigenpair`, `lowerBidiagInv`, `lowerBidiag_inv_eq`, `sobolevB_inv_eq`, `sobolevX`, `sobolevB_inv_mul_sobolevA_eq_sobolevX`, `charpoly_sobolevX_eq` |
| `ComradeSymmetrization.lean` | `Sobolev_hypergeometric_A.tex` lines 716–825 (Eq. (7), Eq. (8)) | `sobolevDelta`, `sobolevDiagScaling`, `sobolevComradeC`, `sobolevSymTridiagT`, `sobolevSpikeW`, `sobolevComradeC_eq_symTridiagT_add_rankOne`, `charpoly_sobolevComradeC_eq`, `det_sobolevComradeC_pos`, `sobolevComrade_positiveSqrt_counterexample`, `sobolevComrade_middleMatrix_counterexample`, `sobolevComrade_doubleScaledW_counterexample` |
| `ComradeQR.lean` | `Sobolev_hypergeometric_A.tex` lines 827–873 (Section 3, Footnotes 1–2) | `IsLowerHessenberg`, `exists_complex_schur_sobolevComradeC`, `exists_orthogonal_conj_isUpperTriangular_iff_splits`, `not_exists_real_schur_sobolevComradeC_two`, `hessenbergGivensQ`, `hessenbergGivensR`, `lowerHessenbergQRStep`, `comradeQRSeq_invariant`, `not_isLowerHessenberg_untransposed_qr_sobolevComradeC_three` |
| `SpectralRegimes.lean` | `Sobolev_hypergeometric_A.tex` lines 822–825, 882–977; `experiment1.tex:5`; `experiment4.tex:1–6` | `sobolevX_swap`, `splits_charpoly_sobolevX_zero_left`, `pos_of_mem_spectrum_sobolevX_zero_left`, `posDef_sobolevTrailingSym_neg_one_left`, `splits_charpoly_sobolevX_neg_one_left`, `isLeast_spectrum_sobolevX_neg_one_left`, `sobolevX_nonreal_spectrum_fin_two`, `eigCondNumber`, `one_le_eigCondNumber`, `eigCondNumber_orthogonal_conj`, `abs_sub_eigenvalue_le_eigCondNumber_mul` |

## Statement Repairs

Two compiled mathematical displays in `arXiv:2503.20567v1` fail verbatim under the source assumptions ($\alpha, \kappa > -1$, $\kappa \in \mathbb{N}$): the diagonalized Sobolev orthogonality integrand (lines 277–280) and the off-diagonal sign/indexing/spike-scaling expressions in the rank-one comrade matrix decomposition (Eq. (7), Eq. (8), lines 721–820). Both are formally disproved by Lean counterexamples and replaced by their sharp amended statements; see `## Formalization Notes`.
