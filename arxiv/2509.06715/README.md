# Formalization of `arXiv:2509.06715`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debraj Banerjee and Kunal Narayan Chaudhury, *"On the Schur Stability of Some Image Reconstruction Operators"* (`arXiv:2509.06715`).

## Scope

- **Conjecture 1.1**: Conjecture 1.1 (`SchurStabilityConjecture`) is formalized as a universe-polymorphic `Prop` definition in `Papers/arxiv-2509.06715/Defs.lean`; Remark 2.4 (`pnpIter_tendsto_of_deblurring_of_conjecture`) is proved conditionally on `SchurStabilityConjecture`.
- **Figures & Numerical Plots**: Figures 1.1 and 1.2 (`plots/B_blur_*.pdf`, `plots/B_{1,2}_admm.pdf`) visualize spectral radius curves for the concrete $2 \times 2$ matrices in Remark 1.5 and Example 1.2; the exact analytical Schur-stability thresholds for all of these examples are proved in `Papers/arxiv-2509.06715/NumericalExamples.lean`.

## Module Map

| Module | Paper Coverage |
| --- | --- |
| [`Papers/arxiv-2509.06715.lean`](Papers/arxiv_2509_06715/) | Top-level umbrella re-exporting all formalization modules |
| [`Papers/arxiv-2509.06715/Defs.lean`](Papers/arxiv_2509_06715/Defs.lean) | Spectral radius bridges (`spectralRadiusC`, `Matrix.realSpectralRadius`, `Matrix.perronRoot`), `Matrix.IsSchurStable`, operators `P(t)`, `R(t)` and complex extensions `P(z)`, `R(z)`, normalized left Perron eigenvector `leftPerronVec`, Remarks 1.1–1.3 (including `t → ∞` instability of `P(t)`), and `SchurStabilityConjecture` (Conjecture 1.1) |
| [`Papers/arxiv-2509.06715/AnalyticPerturbation.lean`](Papers/arxiv_2509_06715/AnalyticPerturbation.lean) | Matrix calculus (`hasDerivAt_det_of_hasDerivAt`), Proposition 3.1 (`analyticOnNhd_opPC`, `hasDerivAt_opPC`, `exists_ball_opRC_analyticOnNhd_and_hasDerivAt`), adjugate rank-one identity, and dominant-root persistence |
| [`Papers/arxiv-2509.06715/EigenvaluePerturbation.lean`](Papers/arxiv_2509_06715/EigenvaluePerturbation.lean) | Lemma 3.1 (`exists_analytic_eigenvalue_and_spectralRadiusC`, `exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR` under entrywise `AnalyticAt ℂ`), Theorem 1.1 (`exists_isSchurStable_opP_opR_of_pos_dotProduct`), Corollary 1.1, and Corollary 1.2 |
| [`Papers/arxiv-2509.06715/DoublyStochastic.lean`](Papers/arxiv_2509_06715/DoublyStochastic.lean) | Lemma 3.2 (`isUnit_cMatrix`, `l2_opNorm_cMatrix_inv_le`), Lemma 3.3 (`l2_opNorm_le_one_of_mem_doublyStochastic`, `exists_eq_smul_one_of_norm_toEuclideanCLM_eq`) on `EuclideanSpace ℂ ι` and `Matrix.Norms.L2Operator`, Theorem 1.3 (`schurStable_opP_and_opR_of_doublyStochastic`), and Theorem 1.2 (`schurStable_opP_and_opR_of_isSymm_isPrimitive`) |
| [`Papers/arxiv-2509.06715/Inpainting.lean`](Papers/arxiv_2509_06715/Inpainting.lean) | Lemma 3.4 (`superstochastic_eq`, `superstochastic_eq_and_pos`), Lemma 3.5 (`norm_diagonal_eq_one_of_mulVec_eq`, `entrywiseAbsMat_eq_one_of_mulVec_eq` on `Matrix.IsDiag`), Remark 1.6 (`remark_inpainting_spectralRadius_bounds`), and Proposition 1.1 (`inpainting_schurStable`) |
| [`Papers/arxiv-2509.06715/NonDiagRankOne.lean`](Papers/arxiv_2509_06715/NonDiagRankOne.lean) | Proposition 1.2 (`nondiagRankOne_schurStable`) for `B = α I + β E` |
| [`Papers/arxiv-2509.06715/Counterexamples.lean`](Papers/arxiv_2509_06715/Counterexamples.lean) | Explicit counterexamples: Remark 1.3 (`swapMat2` full matrix identities and spectra for `P(t)` and `R(t)`), Remark 1.4 (`wCounter1`, `bCounter1`), Example 1.1 (`wCounter2`, `bCounter2`), and counterexamples for Lemma 3.1 (`erratumMat1`), Lemma 3.2 (`cMatrix_inv_not_isHermitian`), and Lemma 3.4 (`superstochastic_zero_counterexample`) |
| [`Papers/arxiv-2509.06715/NumericalExamples.lean`](Papers/arxiv_2509_06715/NumericalExamples.lean) | Exact Schur-stability thresholds for Remark 1.5 (`wBlur`, `bBlur`: `t < 2` for `P(t)` and `t < 3250000 / 511707` for `R(t)`) and Example 1.2 (`bAdmm1`: `t < 43 / 9`; `bAdmm2`: `t < 250 / 21`) |
| [`Papers/arxiv-2509.06715/Applications.lean`](Papers/arxiv_2509_06715/Applications.lean) | Section 2 applications: `quadraticLoss` gradient proofs (`hasGradientAt_quadraticLoss`, `hasFDerivAt_quadraticLoss`), `pnpIter` convergence (`affineIter_tendsto_of_isSchurStable`), `rowNormalize_mem_rowStochastic_and_isPrimitive`, circulant deblurring operators (`circulant_rowStochastic_mem_doublyStochastic`), `subsamplingMatrix`, Corollaries 2.1–2.2, and Remark 2.4 |

## Source & Attribution

- **Title**: *On the Schur Stability of Some Image Reconstruction Operators*
- **Author(s)**: Debraj Banerjee, Kunal Narayan Chaudhury
- **Copyright**: Copyright © 2025 Debraj Banerjee, Kunal Narayan Chaudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06715v1 (`arXiv:2509.06715v1`); arXiv math.SP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Mathematical Errata for `arXiv:2509.06715`

1. **Lemma 3.1 (`manuscript.tex`, lines 524–543)**:
   - **Original statement**: For a $\mathbb{C}^{n \times n}$-valued map $M(z)$ analytic in a neighborhood of $0 \in \mathbb{C}$ such that $M(0)$ has a simple, dominant eigenvalue $\lambda_0$ with normalized left and right eigenvectors $v^* u = 1$, Lemma 3.1 states that *"there exists a neighborhood of the origin on which the function $\varrho(z) = \varrho(M(z))$ is analytic, and $\varrho'(0) = v^* M'(0) u$"*, writing $\varrho(z) = \lambda(z)$ in the proof (line 542).
   - **Counterexample**: For $n = 1$ and $M(z) = (1 + z)$, $M(0) = (1)$ has simple dominant eigenvalue $\lambda_0 = 1$ with $v = u = (1)$ and $M'(0) = (1)$, but the spectral radius $\varrho(M(z)) = |1 + z|$ is real-valued and non-constant on every neighborhood of $0 \in \mathbb{C}$, so it is not complex-differentiable at $0$ (its directional slope is $1$ along $\mathbb{R}$ and $0$ along $i\mathbb{R}$). Formalized in `Papers/arxiv-2509.06715/Counterexamples.lean` (`not_differentiableAt_spectralRadiusC_one_add`).
   - **Sharp repair**: On a complex neighborhood $D_r(0)$, there is a complex-analytic eigenvalue branch $\lambda : D_r(0) \to \mathbb{C}$ satisfying $\lambda(0) = \lambda_0$, $\lambda'(0) = v^* M'(0) u$, and $\varrho(M(z)) = |\lambda(z)|$ (`exists_analytic_eigenvalue_and_spectralRadiusC` in `Papers/arxiv-2509.06715/EigenvaluePerturbation.lean`). Moreover, when $M(t)$ has real entries for $t \in \mathbb{R}$ and $\lambda_0 > 0$ (as in the proof of Theorem 1.1), the real restriction $t \mapsto \varrho(M(t)) = \lambda(t)$ is real-differentiable on $(-T, T)$ with derivative $(v^* M'(0) u).\mathrm{re}$ at $0$ (`exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR`).

2. **Lemma 3.2 proof step (`manuscript.tex`, line 573)**:
   - **Original statement**: For $C = \lambda I + t(\lambda - 1)B$ with $B \succeq 0$, $|\lambda| \geqslant 1$, and $t > 0$, the proof writes *"Since $C^{-1}$ is Hermitian, we have $\|C^{-1}\|_2 = \varrho(C^{-1})$."*
   - **Counterexample**: For $n = 1$, $B = (1) \succeq 0$, $\lambda = i$ ($|\lambda| = 1$), and $t = 1$, one has $C = (-1 + 2i)$ and $C^{-1} = ((-1 - 2i)/5)$, which is not Hermitian (`cMatrix_inv_not_isHermitian` in `Papers/arxiv-2509.06715/Counterexamples.lean`).
   - **Sharp repair**: Since $B$ is real symmetric, $C$ and $C^{-1}$ are normal (unitarily diagonalized by the real orthogonal eigenbasis of $B$), so $\|C^{-1}\|_2 = \varrho(C^{-1}) \leqslant 1$ still holds (`l2_opNorm_cMatrix_inv_le` in `Papers/arxiv-2509.06715/DoublyStochastic.lean`).

3. **Lemma 3.4 (`manuscript.tex`, lines 655–659)**:
   - **Original statement**: *"Let $W \geqslant 0$ be irreducible with $\varrho(W) = 1$. Suppose $p \geqslant 0$ satisfies $p \leqslant Wp$. Then $p = Wp$ and $p > 0$."*
   - **Counterexample**: The zero vector $p = 0$ satisfies $p \geqslant 0$ and $p \leqslant Wp$ for any irreducible matrix $W$ with $\varrho(W) = 1$ (e.g., $W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$), yet $p > 0$ fails (`superstochastic_zero_counterexample` in `Papers/arxiv-2509.06715/Counterexamples.lean`).
   - **Sharp repair**: Assuming $p \neq 0$ (which holds in Lemma 3.5 where $p = |v|$ with $v \neq 0$), both $p = Wp$ and $p > 0$ follow (`superstochastic_eq_and_pos` in `Papers/arxiv-2509.06715/Inpainting.lean`).
